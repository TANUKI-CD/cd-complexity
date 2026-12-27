-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalRemainingRequest
import OAI.Computability.VPVNP.RAMTapeSuccessorCap
import OAI.Computability.VPVNP.RAMValidatorSuccessor
import Mathlib.Tactic.FinCases
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
import OAI.Computability.BorderVNP.TeamLocalClockPC

-- OAI/Computability/BorderVNP/TeamTapeHandoffCapacity.lean
section

/-!
# Physical charge tests and clock updates before a team instruction

An ordinary instruction has burst length zero. A subroutine with burst length
`q` costs `q+1`. Comparing `q` against the two *remaining* capacities avoids
overflow in the guard itself. A local refusal performs neither the subroutine
nor any clock updates. Otherwise exceeding the global cap rejects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM TapeWord

/-- Local refusal hands off the unchanged state. Global overrun rejects. -/
inductive Decision where
  | handoff | reject | execute
  deriving DecidableEq

instance : Fintype Decision := derive_fintype% _

/-- Classification with the paper's strict post-instruction overflow rule. -/
def decision (remaining global burst : ℕ) : Decision :=
  if remaining ≤ burst then .handoff else if global ≤ burst then .reject else .execute

/-- A greedy handoff occurs exactly when the next instruction would exceed this processor's block. -/
theorem decision_handoff_iff (remaining global burst : ℕ) :
    decision remaining global burst = .handoff ↔ remaining < 1 + burst := by
  unfold decision
  split_ifs <;> simp_all <;> omega

/-- Both remaining budgets suffice on the execution branch. -/
theorem decision_execute_iff (remaining global burst : ℕ) :
    decision remaining global burst = .execute ↔ 1+burst ≤ remaining ∧ 1+burst ≤ global := by
  unfold decision
  split_ifs <;> simp_all <;> omega

/-- Scratch and read-only operands for the two fixed binary comparison scans. -/
inductive GuardPort where
  | remaining | global | burst | tmp | out
  deriving DecidableEq

instance : Fintype GuardPort := derive_fintype% _

/-- Switch to the global comparison only when the instruction fits locally. -/
inductive GuardState where
  | scan (global : Bool) (q : SuccessorCap.State)
  | done (d : Decision)
  deriving Fintype

private def guardPorts (global : Bool) : ScanPort → GuardPort
  | .left => if global then .global else .remaining
  | .right => .burst
  | .tmp => .tmp
  | .out => .out

private theorem guardPorts_injective (global : Bool) : Function.Injective (guardPorts global) := by
  intro x y h
  cases global <;> cases x <;> cases y <;> simp_all [guardPorts]

private def guardLabel (global : Bool) : SuccessorCap.State → GuardState
  | .done noSpace => if global then .done (if noSpace then .reject else .execute)
    else if noSpace then .done .handoff else .scan true (.left true)
  | q => .scan global q

/-- A single finite table, independent of word width. The comparison loops restore every operand. -/
def guardCode : StackCode GuardPort GuardState
  | .scan b q => (SuccessorCap.code q).rename (guardPorts b) (guardLabel b)
  | .done d => .halt (d != .reject)

/-- Layout of the charged counts on the three read-only input ports. -/
def guardBank {w : ℕ} (remaining global burst : Word w) : Stacks GuardPort
  | .remaining => wordBits remaining
  | .global => wordBits global
  | .burst => wordBits burst
  | .tmp | .out => []

private theorem guardScan {w : ℕ} (b : Bool) (l g q : Word w) :
    StackRuns guardCode (8*w+2) (.scan b (.left true)) (guardBank l g q)
      (guardLabel b (.done (decide ((if b then g.val else l.val) ≤ q.val)))) (guardBank l g q) := by
  have h := SuccessorCap.run_lift (guardPorts b) (guardPorts_injective b) (guardLabel b)
    (target := guardCode) (by intro u hu; cases u <;> first | rfl | simp [SuccessorCap.code] at hu)
    (guardBank l g q) (by cases b <;> simp [guardBank, guardPorts])
    (by rfl) (by rfl)
  cases b <;> simpa [guardLabel, guardBank, guardPorts, value_wordBits] using h

/-- The actual bit scans compute the pre-burst branch. Both scans leave the complete
bank unchanged, so a refused instruction hands off its original state. -/
theorem guard_run {w : ℕ} (l g q : Word w) :
    StackRuns guardCode (if l.val ≤ q.val then 8*w+2 else 2*(8*w+2)) (.scan false (.left true))
      (guardBank l g q) (.done (decision l.val g.val q.val)) (guardBank l g q) := by
  have h := guardScan false l g q
  by_cases hl : l.val ≤ q.val
  · simpa [guardLabel, hl, decision] using h
  · have h' : StackRuns guardCode (8*w+2) (.scan false (.left true)) (guardBank l g q)
        (.scan true (.left true)) (guardBank l g q) := by simpa [guardLabel, hl] using h
    simpa [guardLabel, decision, hl, two_mul] using h'.trans (guardScan true l g q)

open RAMTape.PublicExprMachine

/-- Physical register file for a clock update. Slots zero and one hold remaining local and
global ticks, slot two holds elapsed global ticks, slots three and four are the burst length
and one, and slot five receives the charge. -/
def chargeRegisters {w : ℕ} (l g elapsed q : Word w) : Fin 6 → Word w := ![l,g,elapsed,q,1,0]

/-- Four physical word operations, with an exact unit increment even when the burst is empty. -/
def chargeCode : FiniteRoutine (ISA.Port 6 0) :=
  (((Arithmetic.add.code 5 3 4).followedBy (Arithmetic.sub.code 0 0 5)).followedBy
    (Arithmetic.sub.code 1 1 5)).followedBy (Arithmetic.add.code 2 2 5)

/-- The word updates after a passing guard are mathematical (unwrapped) additions and
subtractions. The outer clock plus remaining global capacity is represented by a word. -/
theorem charge_run {w : ℕ} (l g elapsed q : Word w)
    (pass : decision l.val g.val q.val = .execute)
    (persist : Word w) (log : BurstRAM.PrivateRAM.WriteLog w) :
    ∃ T ≤ 600*(w+1)^2, chargeCode.Runs T
      (ISA.bank Fin.elim0 persist (chargeRegisters l g elapsed q) log)
      (ISA.bank Fin.elim0 persist
        ![packed w (l.val-(1+q.val)), packed w (g.val-(1+q.val)), packed w (elapsed.val+(1+q.val)),
          q, (1 : Word w), packed w (1+q.val)] log) := by
  obtain ⟨hl, hg⟩ := (decision_execute_iff ..).mp pass
  have hcharge : 1+q.val < 2^w := hl.trans_lt l.isLt
  have hunit : (1 : Word w).val = 1 := by
    change 1 % (2^w) = 1
    exact Nat.mod_eq_of_lt (by omega)
  let reg := chargeRegisters l g elapsed q
  let c := packed w (1+q.val)
  have hc : c.val = 1+q.val := packed_val hcharge
  let r₁ := Function.update reg 5 c
  let r₂ := Function.update r₁ 0 (packed w (l.val-(1+q.val)))
  let r₃ := Function.update r₂ 1 (packed w (g.val-(1+q.val)))
  let r₄ := Function.update r₃ 2 (packed w (elapsed.val+(1+q.val)))
  obtain ⟨t₁, h₁, s₁⟩ := Arithmetic.runs Arithmetic.add 5 3 4 Fin.elim0 persist reg log
  have ha : (Arithmetic.add.eval (reg 3).val (reg 4).val) = 1+q.val := by
    change q.val + (1 : Word w).val = _; rw [hunit, Nat.add_comm]
  rw [ha] at s₁
  obtain ⟨t₂, h₂, s₂⟩ := Arithmetic.runs Arithmetic.sub 0 0 5 Fin.elim0 persist r₁ log
  have hb : Arithmetic.sub.eval (r₁ 0).val (r₁ 5).val = l.val - (1+q.val) := by
    simp [r₁, Arithmetic.eval, hc, reg, chargeRegisters]
  rw [hb] at s₂
  obtain ⟨t₃, h₃, s₃⟩ := Arithmetic.runs Arithmetic.sub 1 1 5 Fin.elim0 persist r₂ log
  have hd : Arithmetic.sub.eval (r₂ 1).val (r₂ 5).val = g.val - (1+q.val) := by
    simp [r₂, r₁, Arithmetic.eval, hc, reg, chargeRegisters]
  rw [hd] at s₃
  obtain ⟨t₄, h₄, s₄⟩ := Arithmetic.runs Arithmetic.add 2 2 5 Fin.elim0 persist r₃ log
  have he : Arithmetic.add.eval (r₃ 2).val (r₃ 5).val = elapsed.val + (1+q.val) := by
    simp [r₃, r₂, r₁, Arithmetic.eval, hc, reg, chargeRegisters]
  rw [he] at s₄
  have hfinal : r₄ = ![packed w (l.val-(1+q.val)), packed w (g.val-(1+q.val)),
        packed w (elapsed.val+(1+q.val)), q, (1 : Word w), c] := by
    funext j; fin_cases j <;> rfl
  refine ⟨t₁+t₂+t₃+t₄, by omega, ?_⟩
  rw [← hfinal]
  exact ((s₁.followedBy s₂).followedBy s₃).followedBy s₄

/-- No information is lost in the three updated counter words. -/
theorem charge_values {w : ℕ} (l g elapsed q : Word w)
    (pass : decision l.val g.val q.val = .execute) (safe : elapsed.val+g.val < 2^w) :
    (packed w (l.val-(1+q.val))).val = l.val-(1+q.val) ∧
      (packed w (g.val-(1+q.val))).val = g.val-(1+q.val) ∧
      (packed w (elapsed.val+(1+q.val))).val = elapsed.val+(1+q.val) := by
  obtain ⟨_, hg⟩ := (decision_execute_iff ..).mp pass
  exact ⟨packed_val ((Nat.sub_le ..).trans_lt l.isLt), packed_val ((Nat.sub_le ..).trans_lt g.isLt),
    packed_val (by omega)⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamTapeHandoffStep.lean
section

/-!
# Executable admission of a single team RAM instruction

Before entering an ordinary or private instruction, this control reads the
remaining local and global capacities. On a successful test it performs the
four word-kernel updates in the same register bank. Handoffs and rejections
exit directly from the comparison code with the entire bank untouched.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine

/-- The pre-instruction code has separate guard, clock-update and terminal phases. -/
inductive StepState where
  | guard (q : GuardState)
  | charge (q : chargeCode.State)
  | done (d : Decision)
  deriving Fintype

private def stepPorts : GuardPort → ISA.Port 6 0
  | .remaining => .reg 0
  | .global => .reg 1
  | .burst => .reg 3
  | .tmp => .work 0
  | .out => .work 1

private theorem stepPorts_injective : Function.Injective stepPorts := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

private def dispatch : GuardState → StepState
  | .done .execute => .charge chargeCode.body.entry
  | .done d => .done d
  | q => .guard q

/-- Branch to the charged instruction, unchanged handoff, or rejected clock overrun.
The row table depends only on the fixed layout and is independent of word width. -/
def stepCode : StackCode (ISA.Port 6 0) StepState
  | .guard q => (guardCode q).rename stepPorts dispatch
  | .charge q => (chargeCode.body.code q).rename id (fun next => next.elim (.done .execute) StepState.charge)
  | .done d => .halt (d != .reject)

/-- The six physical counter words on returning from a successful charge. -/
def chargedRegisters {w : ℕ} (l g elapsed q : Word w) : Fin 6 → Word w :=
  ![packed w (l.val-(1+q.val)), packed w (g.val-(1+q.val)), packed w (elapsed.val+(1+q.val)),
    q, (1 : Word w), packed w (1+q.val)]

/-- Local capacity is tested first. Exactly the execute branch commits new counters,
and the saved data outside these six clock registers are preserved in every case. -/
theorem step_run {w : ℕ} (l g elapsed q : Word w) (persist : Word w) (log : PrivateRAM.WriteLog w) :
    ∃ T ≤ 2*(8*w+2) + 600*(w+1)^2, StackRuns stepCode T (.guard (.scan false (.left true)))
      (ISA.bank Fin.elim0 persist (chargeRegisters l g elapsed q) log) (.done (decision l.val g.val q.val))
      (ISA.bank Fin.elim0 persist (if decision l.val g.val q.val = .execute then chargedRegisters l g elapsed q
        else chargeRegisters l g elapsed q) log) := by
  let s := ISA.bank Fin.elim0 persist (chargeRegisters l g elapsed q) log
  let cost := if l.val ≤ q.val then 8*w+2 else 2*(8*w+2)
  have hb : cost ≤ 2*(8*w+2) := by dsimp [cost]; split <;> omega
  have hguard := (guard_run l g q).lift stepPorts stepPorts_injective dispatch s (target := stepCode) (by
    intro u h
    cases u with
    | scan => rfl
    | done d => simp [guardCode] at h)
  have hi : installStacks stepPorts s (guardBank l g q) = s :=
    installStacks_eq stepPorts_injective _ _ (by intro p; cases p <;> rfl)
  rw [hi] at hguard
  cases hdec : decision l.val g.val q.val with
  | handoff =>
    exact ⟨cost, hb.trans (Nat.le_add_right ..), by simpa only [hdec, dispatch, reduceCtorEq,
      ↓reduceIte] using hguard⟩
  | reject =>
    exact ⟨cost, hb.trans (Nat.le_add_right ..), by simpa only [hdec, dispatch, reduceCtorEq,
      ↓reduceIte] using hguard⟩
  | execute =>
    obtain ⟨t, ht, hcharge⟩ := charge_run l g elapsed q hdec persist log
    let label (u : Option chargeCode.State) : StepState := u.elim (.done .execute) StepState.charge
    have hc := hcharge.lift id Function.injective_id label s (target := stepCode) (by
      intro u hu; cases u with | none => contradiction | some _ => rfl)
    have hid (b : Stacks (ISA.Port 6 0)) : installStacks id s b = b :=
      funext fun p => installStacks_at Function.injective_id s b p
    rw [hid, hid] at hc
    rw [hdec] at hguard
    exact ⟨cost+t, Nat.add_le_add hb ht, by simpa only [label, dispatch, Option.elim_none,
      Option.elim_some, ↓reduceIte, cost, s, chargedRegisters] using hguard.trans hc⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamTapeHandoffStartup.lean
section

/-!
# Starting a time block from the predecessor's elapsed-tick word

The cumulative clock is checked against the team's public limit before the
global countdown is initialized. The local countdown is the new processor's
full block. A halted predecessor is propagated without executing an instruction,
and the last processor requires the canonical accepting status.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM TapeWord RAMTape.PublicExprMachine

/-- Terminal status bit test on the final processor. It reads the first physical
bit of the canonical outgoing register frame. -/
inductive EndState where
  | read | done (accept : Bool)
  deriving Fintype

/-- Inspect the final status tag, rejecting a missing bit or a live register state. -/
def endCode : StackCode Unit EndState
  | .read => .pop () fun b => .done (b.getD false)
  | .done accept => .halt accept

/-- Last-processor acceptance reads the halt bit and leaves the payload unmodified. -/
theorem end_run {w k : ℕ} (f : Frame w k) (suffix : List Bool) :
    StackRuns endCode 1 .read (fun _ => f.bits ++ suffix) (.done f.halted)
      (fun _ => f.words.flatMap wordBits ++ suffix) := by
  refine .cons (.pop (k := ()) (f := fun b => .done (b.getD false)) rfl) ?_
  have he : Function.update (fun _ : Unit => f.bits ++ suffix) () (f.bits ++ suffix).tail =
      fun _ => f.words.flatMap wordBits ++ suffix := by funext u; cases u; rfl
  rw [he]
  exact .nil ..

/-- Startup register bank. The limit in slot one will be replaced by the available
global countdown; slots zero and two already hold the new full block and incoming time. -/
def startupRegisters {w : ℕ} (H limit elapsed q : Word w) : Fin 6 → Word w :=
  chargeRegisters H limit elapsed q

private def startupPorts : ScanPort → ISA.Port 6 0
  | .left => .reg 2
  | .right => .reg 1
  | .tmp => .work 0
  | .out => .work 1

private theorem startupPorts_injective : Function.Injective startupPorts := by
  intro i j h
  cases i <;> cases j <;> first | rfl | contradiction

private abbrev subtractElapsed : FiniteRoutine (ISA.Port 6 0) := Arithmetic.sub.code 1 1 2

/-- Read the clock comparison and prepare the global countdown only on a valid incoming time. -/
inductive StartupState where
  | scan (q : SuccessorCap.State)
  | subtract (q : subtractElapsed.State)
  | done (ok : Bool)
  deriving Fintype

private def startupDispatch : SuccessorCap.State → StartupState
  | .done valid => if valid then .subtract subtractElapsed.body.entry else .done false
  | q => .scan q

/-- Finite startup controller shared by all word widths and all processor numbers. -/
def startupCode : StackCode (ISA.Port 6 0) StartupState
  | .scan q => (SuccessorCap.code q).rename startupPorts startupDispatch
  | .subtract q => (subtractElapsed.body.code q).rename id
      (fun next => next.elim (.done true) StartupState.subtract)
  | .done ok => .halt ok

/-- An over-budget predecessor is rejected with all its register words intact. Otherwise
the genuine word subtractor replaces the cap with `limit-elapsed`, preserving the incoming
clock and the new full local block. -/
theorem startup_run {w : ℕ} (H limit elapsed q persist : Word w) (log : PrivateRAM.WriteLog w) :
    ∃ T ≤ 8*w+2 + 150*(w+1)^2, StackRuns startupCode T (.scan (.left true))
      (ISA.bank Fin.elim0 persist (startupRegisters H limit elapsed q) log)
      (.done (decide (elapsed ≤ limit)))
      (ISA.bank Fin.elim0 persist (if elapsed ≤ limit
        then chargeRegisters H (packed w (limit.val-elapsed.val)) elapsed q
        else startupRegisters H limit elapsed q) log) := by
  let reg := startupRegisters H limit elapsed q
  let s := ISA.bank Fin.elim0 persist reg log
  have scan := SuccessorCap.run_lift startupPorts startupPorts_injective startupDispatch
    (target := startupCode) (by intro u hu; cases u <;> first | rfl | simp [SuccessorCap.code] at hu)
    s (by change (wordBits elapsed).length = (wordBits limit).length; simp) rfl rfl
  change StackRuns startupCode (8 * (wordBits elapsed).length + 2) (.scan (.left true)) s
    (startupDispatch (.done (decide (value (wordBits elapsed) ≤ value (wordBits limit))))) s at scan
  simp only [length_wordBits, value_wordBits] at scan
  by_cases hv : elapsed ≤ limit
  · obtain ⟨t, ht, r⟩ := Arithmetic.runs Arithmetic.sub (1 : Fin 6) 1 2 Fin.elim0 persist reg log
    let label (u : Option subtractElapsed.State) : StartupState := u.elim (.done true) StartupState.subtract
    have hc := r.lift id Function.injective_id label s (target := startupCode) (by
      intro u hu; cases u with | none => contradiction | some _ => rfl)
    have hid (b : Stacks (ISA.Port 6 0)) : installStacks id s b = b :=
      funext fun p => installStacks_at Function.injective_id s b p
    rw [hid, hid] at hc
    have he : Function.update reg 1 (packed w (Arithmetic.sub.eval (reg 1).val (reg 2).val)) =
        chargeRegisters H (packed w (limit.val-elapsed.val)) elapsed q := by
      funext i; fin_cases i <;> rfl
    have hv' : elapsed.val ≤ limit.val := hv
    simp only [hv', decide_true, startupDispatch, ↓reduceIte] at scan
    exact ⟨8*w+2+t, Nat.add_le_add_left ht _, by
      simpa only [he, hv, decide_true, ↓reduceIte, label, Option.elim_none, Option.elim_some,
        s, reg] using scan.trans hc⟩
  · have hv' : ¬elapsed.val ≤ limit.val := hv
    exact ⟨8*w+2, Nat.le_add_right .., by simpa [startupDispatch, hv, hv', s, reg] using scan⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamTapeHandoff.lean
section

/-!
# Register, program-counter, and tick handoffs between processors

Fix a locally replayed accepting path of the adaptive team RAM. At each block
boundary the next processor receives exactly the state obtained by running the
preceding chunk, together with its cumulative logical time. A halt clears its
instruction fields and is propagated through all remaining processors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP BurstRAM Filter

/-- Register state kept across RAM instructions. Private subroutine tapes and signs
belong to the computation inside a block. -/
structure Control (w k : ℕ) where
  /-- Program counter word. -/
  pc : Word w
  /-- The fixed number of live register words. -/
  regs : Fin k → Word w

variable {w k : ℕ}

/-- Close the live instruction fields as soon as the program accepts. -/
def capture (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k) (tick : Word w) :
    Frame w k :=
  match P s with
  | .accept => .accepted tick
  | _ => .live s.pc s.regs tick

/-- Deterministic register replay on the proposed instruction choices and retrieved old words. -/
def advance (P : Control w k → TeamRAM.Instr w (Control w k)) :
    Control w k → List (TeamRAM.Event w) → Option (Control w k)
  | s, [] => some s
  | s, e :: es => match (P s).advance e.choices e.old with
    | none => none
    | some (next, _) => advance P next es

private theorem advance_prefix (P : Control w k → TeamRAM.Instr w (Control w k))
    (s : Control w k) (front tail : List (TeamRAM.Event w)) (hl : TeamRAM.Local P s (front ++ tail)) :
    ∃ s', advance P s front = some s' ∧ TeamRAM.Local P s' tail := by
  induction front generalizing s with
  | nil => exact ⟨s, rfl, hl⟩
  | cons e es ih =>
    obtain ⟨_, next, hnext, hlocal⟩ := hl
    obtain ⟨s', hs, hl'⟩ := ih next hlocal
    exact ⟨s', by simpa [advance, hnext] using hs, hl'⟩

/-- Charge of a chunk of actual adaptive RAM events. -/
abbrev cost (es : List (TeamRAM.Event w)) : ℕ := RAMBuckets.cost (fun e => e.action.extra) es

/-- Local register replay from an incoming shared frame. A halted frame propagates only
across an empty chunk. A live frame accumulates the entire chunk's charge, checking the
global cap before storing the resulting tick word. -/
def nextFrame (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w) :
    Frame w k → List (TeamRAM.Event w) → Option (Frame w k)
  | .accepted t, es => if es.isEmpty && decide (t ≤ limit) then some (.accepted t) else none
  | .live pc regs t, es =>
    if t.val + cost es ≤ limit.val then (advance P ⟨pc, regs⟩ es).map
      (fun s' => capture P s' (RAMTape.PublicExprMachine.packed w (t.val + cost es))) else none

/-- A legal incoming state is either the native live register state or its canonical
accepted encoding when the native control is already at its terminal. -/
def Incoming (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k) (tick : Word w)
    (f : Frame w k) : Prop :=
  f = .live s.pc s.regs tick ∨ (P s = .accept ∧ f = .accepted tick)

private theorem incoming_capture (P : Control w k → TeamRAM.Instr w (Control w k))
    (s : Control w k) (t : Word w) : Incoming P s t (capture P s t) := by
  cases h : P s <;> simp [Incoming, capture, h]

/-- Validating a chunk recovers the native successor state, its cumulative tick and
a locally valid residual path. In the halted case the residual path must already be empty. -/
theorem nextFrame_spec (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k)
    (t limit : Word w) (f : Frame w k) (hf : Incoming P s t f)
    (front tail : List (TeamRAM.Event w)) (hl : TeamRAM.Local P s (front ++ tail))
    (hc : t.val + cost front ≤ limit.val) :
    ∃ s', TeamRAM.Local P s' tail ∧ nextFrame P limit f front =
      some (capture P s' (RAMTape.PublicExprMachine.packed w (t.val + cost front))) := by
  rcases hf with rfl | ⟨ha, rfl⟩
  · obtain ⟨s', he, hl'⟩ := advance_prefix P s front tail hl
    exact ⟨s', hl', by simp [nextFrame, hc, he]⟩
  · cases front with
    | nil =>
      have htime : t ≤ limit := by simpa [cost, RAMBuckets.cost] using hc
      exact ⟨s, hl, by simp [nextFrame, htime, capture, ha, cost, RAMBuckets.cost]⟩
    | cons e rest =>
      have hx := hl.1
      simp [ha, TeamRAM.Instr.action] at hx

/-- The physical guard's refusal at the next fetched instruction is exactly the local
maximality test for a proposed block, including a call whose read burst would straddle
the boundary. -/
theorem maximalBlock_iff_handoff (H global : ℕ) (front tail : List (TeamRAM.Event w)) :
    Team.MaximalBlock (fun e => e.action.extra) H front tail ↔
      cost front ≤ H ∧ ∀ e rest, tail = e :: rest →
        decision (H-cost front) global e.action.extra = .handoff := by
  change (_ ∧ _) ↔ (_ ∧ _)
  refine ⟨fun ⟨hc, hs⟩ => ⟨hc, fun e rest h => ?_⟩, fun ⟨hc, hs⟩ => ⟨hc, fun e rest h => ?_⟩⟩
  · have he := hs e rest h
    change H < cost front + (1+e.action.extra) at he
    rw [decision_handoff_iff]
    omega
  · have he := (decision_handoff_iff ..).mp (hs e rest h)
    change H < cost front + (1+e.action.extra)
    omega

/-- Inside a scheduled block the next instruction passes both guards at its exact
starting tick. The argument uses the entire burst charge before any private choices. -/
theorem interior_executes (localCap globalCap elapsed : ℕ) (front tail : List (TeamRAM.Event w))
    (e : TeamRAM.Event w) (hl : cost (front ++ e :: tail) ≤ localCap)
    (hg : elapsed + cost (front ++ e :: tail) ≤ globalCap) :
    decision (localCap-cost front) (globalCap-(elapsed+cost front)) e.action.extra = .execute := by
  rw [decision_execute_iff]
  simp only [cost, RAMBuckets.cost_append, RAMBuckets.cost] at hl hg ⊢
  omega

/-- The full list of outgoing processor frames, including the last processor's terminal.
At an internal boundary the compared outgoing raw bits are exactly the successor's inputs. -/
def Chain (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w) :
    Frame w k → List (List (TeamRAM.Event w)) → List (Frame w k) → Prop
  | _, [], fs => fs = []
  | _, _ :: _, [] => False
  | f, block :: blocks, f' :: fs => nextFrame P limit f block = some f' ∧ Chain P limit f' blocks fs

/-- The local boundary tests force every handoff frame, including in singleton teams. -/
theorem chain_unique (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    {f : Frame w k} {blocks : List (List (TeamRAM.Event w))} {fs gs : List (Frame w k)}
    (hf : Chain P limit f blocks fs) (hg : Chain P limit f blocks gs) : fs = gs := by
  induction blocks generalizing f fs gs with
  | nil => exact hf.trans hg.symm
  | cons b bs ih =>
    cases fs with
    | nil => exact hf.elim
    | cons x xs =>
      cases gs with
      | nil => exact hg.elim
      | cons y ys =>
        obtain rfl := Option.some.inj (hf.1.symm.trans hg.1)
        exact congrArg (_ :: ·) (ih hf.2 hg.2)

/-- All processor boundaries can be filled, and the last processor finishes with a
canonical accepted halt at the cumulative charge of the full path. -/
theorem exists_chain (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k)
    (t limit : Word w) (f : Frame w k) (hf : Incoming P s t f)
    (bs : List (List (TeamRAM.Event w))) (hl : TeamRAM.Local P s bs.flatten)
    (hc : t.val + cost bs.flatten ≤ limit.val) :
    ∃ fs : List (Frame w k), Chain P limit f bs fs ∧ fs.length = bs.length ∧
      (bs ≠ [] → fs.getLast? = some (.accepted (RAMTape.PublicExprMachine.packed w (t.val+cost bs.flatten)))) := by
  induction bs generalizing s t f with
  | nil => exact ⟨[], rfl, rfl, fun h => (h rfl).elim⟩
  | cons x xs ih =>
    have hfull : cost (x :: xs).flatten = cost x + cost xs.flatten := RAMBuckets.cost_append _ _ _
    have hx : t.val + cost x ≤ limit.val := by rw [hfull] at hc; omega
    obtain ⟨s', hrest, hnext⟩ := nextFrame_spec P s t limit f hf x xs.flatten hl hx
    let t' := RAMTape.PublicExprMachine.packed w (t.val + cost x)
    let next := capture P s' t'
    have ht' : t'.val = t.val+cost x := RAMTape.PublicExprMachine.packed_val (hx.trans_lt limit.isLt)
    have htail : t'.val+cost xs.flatten ≤ limit.val := by rw [hfull] at hc; omega
    obtain ⟨fs, hv, hlen, hend⟩ := ih s' t' next (incoming_capture ..) hrest htail
    refine ⟨next :: fs, ⟨hnext, hv⟩, by simp [hlen], fun _ => ?_⟩
    rw [hfull, ← Nat.add_assoc, ← ht']
    cases xs with
    | nil =>
      have hf' : fs = [] := hv
      subst fs
      have hstop : P s' = .accept := hrest
      simp [cost, RAMBuckets.cost, next, capture, hstop]
    | cons y ys =>
      have he := hend (by simp)
      simp [List.getLast?_cons, he]

/-- For each positive team size, an accepting adaptive execution under the global clock
has one greedy block partition and one list of handoffs from the prescribed initial PC
and registers to the propagated accepted halt. The only transmitted path-dependent data
are the register state and logical time. -/
theorem eventually_unique_handoffs {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2)
    :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ {w k : ℕ} (P : Control w k → TeamRAM.Instr w (Control w k))
      (start : Control w k) (limit : Word w), limit.val = TeamScales.ticks ξ r n →
      ∀ (es : List (TeamRAM.Event w)), TeamRAM.Local P start es →
      (∀ e ∈ es, e.action.extra ≤ TeamScales.width n (1/2)) → cost es ≤ limit.val →
      ∃! joint : List (List (TeamRAM.Event w)) × List (Frame w k),
        joint.1.length = r ∧ joint.1.flatten = es ∧ Team.ValidBlocks (fun e => e.action.extra)
          (TeamScales.block ξ n) joint.1 ∧
        Chain P limit (initial start.pc start.regs) joint.1 joint.2 ∧ joint.2.length = r ∧
        joint.2.getLast? = some (.accepted (RAMTape.PublicExprMachine.packed w (cost es))) := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n ht
  intro r hr w k P start limit hlim es hl hburst hcost
  obtain ⟨blocks, ⟨hrb, hflat, hv⟩, hu⟩ := Team.existsUnique_teamBlocks _ (TeamScales.block ξ n)
    (TeamScales.width n (1/2)) r es hburst (hcost.trans (hlim ▸ (ht r hr).le))
  have hpath : TeamRAM.Local P start blocks.flatten := hflat ▸ hl
  have hcap : (0 : Word w).val + cost blocks.flatten ≤ limit.val := by simpa [hflat] using hcost
  obtain ⟨frames, hchain, hlen, hlast⟩ := exists_chain P start 0 limit _ (Or.inl rfl) blocks hpath hcap
  have hne : blocks ≠ [] := by rintro rfl; simp at hrb; omega
  have hend := hlast hne
  refine ⟨(blocks,frames), ⟨hrb, hflat, hv, hchain, hlen.trans hrb, by simpa [hflat] using hend⟩, ?_⟩
  rintro ⟨bs, fs⟩ ⟨hb', hf', hv', hc', _, _⟩
  obtain rfl := hu bs ⟨hb', hf', hv'⟩
  exact congrArg (Prod.mk bs) (chain_unique P limit hc' hchain)

/-- The rounded binary logarithm of `2nr` suffices for the actual cumulative tick bound. -/
theorem ticks_fit_word {ξ : ℝ} (hξ : 0 ≤ ξ) {n r : ℕ} (hn : 1 ≤ n) (hr : 0 < r) :
    TeamScales.ticks ξ r n < 2 ^ TeamScales.logWidth r n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have htime : (n : ℝ) ^ (1 - ξ / 2) ≤ n := by
    calc
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
      _ = _ := Real.rpow_one _
  have hcap : TeamScales.ticks ξ r n ≤ r*n := by
    have h := (Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (r : ℝ))
      (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - ξ / 2)))).trans
      (mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ (r : ℝ)))
    exact_mod_cast h
  have hw : TeamScales.logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold TeamScales.logWidth
    rw [← Real.natCeil_logb_natCast]; push_cast; rfl
  rw [hw]
  apply hcap.trans_lt (lt_of_lt_of_le _ (Nat.le_pow_clog (by decide) (2*n*r)))
  have hnpos : 0 < n*r := Nat.mul_pos (by omega) hr
  rw [Nat.mul_comm r n, Nat.mul_assoc]
  omega

/-- The `r-1` physical link strings are the encodings of all but the final outgoing frame. -/
def sharedBits (fs : List (Frame w k)) : List (List Bool) := fs.dropLast.map Frame.bits

/-- Every actual typed processor trace determines the correct number of successor links. -/
theorem sharedBits_length (fs : List (Frame w k)) : (sharedBits fs).length = fs.length-1 := by
  simp [sharedBits]

/-- A complete processor assignment, including the register handoffs and the sorted
memory checks and predecessor records within the team. -/
structure Joint (w k r h : ℕ) where
  /-- Per-processor instruction blocks, records, and cross-block sorting checks. -/
  history : TeamTranscript.History (TeamRAM.Event w) (Word w) r h
  /-- The successive outgoing register frames, with a final local verdict. -/
  frames : List (Frame w k)

/-- The accepted local data agree with all globally shared fields, preserving the native
program counter, registers, clock and per-instruction sign contributions. -/
def Joint.Valid {r h : ℕ} (t : Joint w k r h) (hr : 0 < r) (H : ℕ)
    (P : Control w k → TeamRAM.Instr w (Control w k)) (start : Control w k)
    (limit : Word w) (I : ℕ) (header : ℕ → Word w) (es : List (TeamRAM.Event w))
    (bits : List (List Bool)) (place : Equiv.Perm (Fin (2 ^ (h+Nat.clog 2 r)))) : Prop :=
  t.history.Valid hr H TeamRAM.Event.action I header place es ∧ TeamRAM.Local P start es ∧
    TeamRAM.Claims 1 es (t.history.records.drop I) ∧ es.map TeamRAM.Event.choices = bits ∧
    Chain P limit (initial start.pc start.regs) t.history.chunks t.frames ∧ t.frames.length = r ∧
    t.frames.getLast? = some (.accepted (RAMTape.PublicExprMachine.packed w (cost es))) ∧
    t.history.weight (TeamRAM.Sign.value ∘ TeamRAM.Event.sign) =
      (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod

/-- At the exact team clock, a genuine accepting adaptive RAM path has a unique joint
assignment of scheduled events, checked memory, physical Batcher data, and successor
register frames. Conversely a passing joint assignment recovers the native accepting path.
The choice of a sufficiently wide word, the global cap and the initial state precede all
path data. -/
theorem eventually_execute_iff_joint {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ hr : 0 < r, ∀ {w k : ℕ}
      (P : Control w k → TeamRAM.Instr w (Control w k)) (start : Control w k) (limit : Word w),
      limit.val = TeamScales.ticks ξ r n → ∀ I : ℕ, I ≤ r*(3*TeamScales.block ξ n) →
      ∀ (header : ℕ → Word w) (es : List (TeamRAM.Event w)) (bits : List (List Bool)),
      (∀ e ∈ es, e.action.extra ≤ TeamScales.width n (1/2)) → cost es ≤ limit.val →
      let h := Nat.clog 2 (4 * TeamScales.block ξ n)
      ∀ place : Equiv.Perm (Fin (2 ^ (h+Nat.clog 2 r))),
        TeamRAM.execute P start (RAMMemory.initialMemory I header) bits = some es ↔
        ∃! t : Joint w k r h, t.Valid hr (TeamScales.block ξ n) P start limit I header es bits place := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ', eventually_unique_handoffs hξ hξ'] with n ht hj
  intro r hr w k P start limit he I hi header es bits hburst hcost h place
  have hc := hcost.trans (he ▸ (ht r hr).le)
  have fit := TeamTranscript.accesses_length_le TeamRAM.Event.action header es hi
    (hc.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  obtain ⟨hist, hv, uh⟩ := TeamTranscript.existsUnique_history hr h _ _ TeamRAM.Event.action I header
    place es hburst hc fit
  constructor
  · intro actual
    obtain ⟨hl, hm, hb⟩ := TeamRAM.execute_spec actual
    obtain ⟨⟨bs, fs⟩, ⟨hlen, hf, hs, chain, hfs, hend⟩, _⟩ := hj r hr P start limit he es hl hburst hcost
    have hchunks : hist.chunks = bs := by
      have h₁ := hv.2.2.1.eq_teamBlocks
      have h₂ := hs.eq_teamBlocks
      rw [hv.1, hv.2.1] at h₁
      rw [hlen, hf] at h₂
      exact h₁.symm.trans h₂
    rw [← hchunks] at chain
    refine ⟨⟨hist,fs⟩, ⟨hv, hl, (TeamRAM.claims_of_history_iff hv fit).mpr hm, hb,
      chain, hfs, hend, hv.weight_eq _⟩, ?_⟩
    rintro ⟨hist',fs'⟩ ⟨hv', _, _, _, hc', _, _, _⟩
    obtain rfl := uh hist' hv'
    obtain rfl := chain_unique P limit hc' chain
    rfl
  · rintro ⟨t, ⟨hv', hl, old, hb, _, _, _, _⟩, _⟩
    exact TeamRAM.execute_iff.mpr ⟨hl, (TeamRAM.claims_of_history_iff hv' fit).mp old, hb⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamLocalClock.lean
section

/-!
# Processor clock and architecture on a common stack bank

The word dispatcher uses the persistent architectural register bank. Its clock
guard has six separate registers. A private call copies its length from the
architectural bank, and a successful instruction records its first probe tick
on a separate stack. No architectural register is changed by this clock code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k m : ℕ}

/-- Work port layout of the callback loop. The private burst cap is a read-only parameter. -/
inductive Port (r k : ℕ) where
  | isa (port : ISA.Port r k)
  | meter (port : ISA.Port 6 0)
  | stamp | copyScratch | maxBurst
  deriving DecidableEq, Fintype

/-- Put the logged architectural bank and the six-word clock bank at disjoint physical ports. -/
def banks (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r) (reg : Fin 6 → Word w)
    (maxBurst : Word w) (stamp : List Bool) : Stacks (Port r k)
  | .isa u => ISA.configBank pub s u
  | .meter u => ISA.bank Fin.elim0 0 reg [] u
  | .stamp => stamp
  | .copyScratch => []
  | .maxBurst => wordBits maxBurst

/-- Canonical instruction entry; no previous probe data or transient burst word is available. -/
def bank (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (H left elapsed maxBurst : Word w) :
    Stacks (Port r k) := banks pub s.logged (chargeRegisters H left elapsed 0) maxBurst []

/-- Replace a word stack from a disjoint read-only source, preserving its bit order. -/
def assign (src dst : Port r k) : FiniteRoutine (Port r k) :=
  (SliceArithmetic.CallClear.clear dst).followedBy
    (SuccessorFields.prependCopy src dst Port.copyScratch)

/-- Copying the length register into the meter takes a linear number of bit instructions
and preserves the actual program state at a handoff. -/
theorem assign_runs (src dst : Port r k) (hd : src ≠ dst) (hs : src ≠ .copyScratch)
    (ht : dst ≠ .copyScratch) (s : Stacks (Port r k)) (hc : s .copyScratch = []) :
    (assign src dst).Runs ((s dst).length+1+(5*(s src).length+2)) s (Function.update s dst (s src)) := by
  have clear := SliceArithmetic.CallClear.clear_runs dst s
  have copy := SuccessorFields.prependCopy_runs src dst Port.copyScratch hd hs ht
    (Function.update s dst []) (by simp [Function.update_of_ne ht.symm, hc])
  simp only [Function.update_of_ne hd, Function.update_self, List.append_nil, Function.update_idem] at copy
  exact clear.followedBy copy

/-- The chosen private-call length is the current word in the named register. -/
def stageLength (length : Fin r) : FiniteRoutine (Port r k) := assign (.isa (.reg length)) (.meter (.reg 3))

private theorem banks_update (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (reg : Fin 6 → Word w) (max : Word w) (stamp : List Bool) (dst : Fin 6) (x : Word w) :
    Function.update (banks pub s reg max stamp) (.meter (.reg dst)) (wordBits x) =
      banks pub s (Function.update reg dst x) max stamp := by
  funext u
  cases u with
  | meter v =>
    cases v with
    | reg j => by_cases h : j = dst <;> simp [banks, ISA.bank, h]
    | pub j => exact Fin.elim0 j
    | persistent | work | logPort => simp [banks, ISA.bank]
  | isa | stamp | copyScratch | maxBurst => simp [banks]

/-- Physical staging from an existing RAM register, including when its word is zero. -/
theorem stageLength_runs (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (j : Fin r) :
    (stageLength (k := k) j).Runs (6*w+3) (bank pub s H left elapsed max)
      (banks pub s.logged (chargeRegisters H left elapsed (s.reg j)) max []) := by
  have h := assign_runs (Port.isa (.reg j)) (.meter (.reg 3)) (by simp) (by simp) (by simp)
    (bank pub s H left elapsed max) rfl
  have he : Function.update (chargeRegisters H left elapsed 0) 3 (s.reg j) =
      chargeRegisters H left elapsed (s.reg j) := by funext a; fin_cases a <;> rfl
  change (stageLength j).Runs ((wordBits (0 : Word w)).length+1+(5*(wordBits (s.reg j)).length+2))
    _ (Function.update (banks pub s.logged (chargeRegisters H left elapsed 0) max [])
      (.meter (.reg 3)) (wordBits (s.reg j))) at h
  rwa [length_wordBits, length_wordBits, show w+1+(5*w+2)=6*w+3 by omega, banks_update, he] at h

/-- Replace only the meter bank after a word-kernel operation. -/
theorem install_meter (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r) (reg reg' : Fin 6 → Word w)
    (max : Word w) (stamp : List Bool) :
    installStacks Port.meter (banks pub s reg max stamp) (ISA.bank Fin.elim0 0 reg' []) =
      banks pub s reg' max stamp := by
  funext u
  cases u with
  | meter v => exact installStacks_at (fun _ _ h => Port.meter.inj h) _ _ _
  | isa | stamp | copyScratch | maxBurst => rw [installStacks_outside (hl := fun _ => by simp)]; rfl

/-- Replace only the architecture bank after dispatching an opcode. -/
theorem install_isa (pub : Fin k → Word w) (s s' : PrivateRAM.LogConfig w p r)
    (reg : Fin 6 → Word w) (max : Word w) (stamp : List Bool) :
    installStacks Port.isa (banks pub s reg max stamp) (ISA.configBank pub s') =
      banks pub s' reg max stamp := by
  funext u
  cases u with
  | isa v => exact installStacks_at (fun _ _ h => Port.isa.inj h) _ _ _
  | meter | stamp | copyScratch | maxBurst => rw [installStacks_outside (hl := fun _ => by simp)]; rfl

/-- Install a meter operation without disturbing any saved probe or architectural operand. -/
theorem meter_runs {a : FiniteRoutine (ISA.Port 6 0)} {t : ℕ} (pub : Fin k → Word w)
    (s : PrivateRAM.LogConfig w p r) (reg reg' : Fin 6 → Word w) (max : Word w) (stamp : List Bool)
    (h : a.Runs t (ISA.bank Fin.elim0 0 reg []) (ISA.bank Fin.elim0 0 reg' [])) :
    (a.onPorts Port.meter).Runs t (banks pub s reg max stamp) (banks pub s reg' max stamp) := by
  simpa only [install_meter] using a.runs_onPorts (fun _ _ h => Port.meter.inj h) (banks pub s reg max stamp) h

/-- Clear the staged burst and arithmetic result words to the canonical zero word. -/
def clearMeter : FiniteRoutine (Port r k) :=
  ((ISA.loadLiteral 0 (3 : Fin 6)).followedBy (ISA.loadLiteral 0 (5 : Fin 6))).onPorts Port.meter

/-- Clearing the staging registers restores the entry invariant while preserving the stamp. -/
theorem clearMeter_runs (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (H left elapsed q scratch max : Word w) (stamp : List Bool) :
    clearMeter.Runs (2*(8*w+3)) (banks pub s ![H,left,elapsed,q,1,scratch] max stamp)
      (banks pub s (chargeRegisters H left elapsed 0) max stamp) := by
  let reg := ![H,left,elapsed,q,(1 : Word w),scratch]
  let r' := Function.update reg (3 : Fin 6) (0 : Word w)
  have first := ISA.loadLiteral_run 0 3 Fin.elim0 (0 : Word w) reg []
  have second := ISA.loadLiteral_run 0 5 Fin.elim0 (0 : Word w) r' []
  have he : Function.update r' 5 (Fin.ofNat (2^w) 0) = chargeRegisters H left elapsed 0 := by
    funext j; fin_cases j <;> rfl
  rw [he] at second
  exact meter_runs pub s reg _ max stamp (by simpa only [two_mul] using first.followedBy second)

/-- After a successful charge, subtract the private burst length from the new elapsed
tick. This recovers the first probe time, one past the previous logical tick. -/
def finishCharge : FiniteRoutine (Port r k) :=
  (((Arithmetic.sub.code 5 2 3).onPorts Port.meter).followedBy
    (SuccessorFields.prependCopy (.meter (.reg 5)) Port.stamp Port.copyScratch)).followedBy clearMeter

/-- The first probe timestamp is saved separately, even when the private call reads zero
words. Transient meter words are cleared before the callback takes control. -/
theorem finishCharge_runs (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (H left elapsed q max : Word w) (pass : decision H.val left.val q.val = .execute)
    (safe : elapsed.val+left.val < 2^w) :
    ∃ T ≤ 150*(w+1)^2 + 5*w+2 + 2*(8*w+3), finishCharge.Runs T
      (banks pub s (chargedRegisters H left elapsed q) max [])
      (banks pub s (chargeRegisters (packed w (H.val-(1+q.val))) (packed w (left.val-(1+q.val)))
        (packed w (elapsed.val+(1+q.val))) 0) max (wordBits (packed w (elapsed.val+1)))) := by
  let reg := chargedRegisters H left elapsed q
  let firstTick := packed w (elapsed.val+1)
  let r' := Function.update reg (5 : Fin 6) firstTick
  obtain ⟨t, ht, hr⟩ := Arithmetic.runs Arithmetic.sub (5 : Fin 6) 2 3 Fin.elim0 (0 : Word w) reg []
  obtain ⟨_, _, htime⟩ := charge_values H left elapsed q pass safe
  have hv : Arithmetic.sub.eval (reg 2).val (reg 3).val = elapsed.val+1 := by
    change (packed w (elapsed.val+(1+q.val))).val - q.val = elapsed.val+1
    rw [htime]; omega
  rw [hv] at hr
  have first := meter_runs pub s reg r' max [] hr
  let b := banks pub s r' max []
  have second := SuccessorFields.prependCopy_runs (Port.meter (.reg 5)) Port.stamp Port.copyScratch
    (by simp) (by simp) (by simp) b rfl
  have hst : Function.update b Port.stamp (wordBits firstTick ++ []) =
      banks pub s r' max (wordBits firstTick) := by
    funext u; cases u <;> simp [banks, b]
  change (SuccessorFields.prependCopy (.meter (.reg 5)) Port.stamp Port.copyScratch).Runs
    (5*(wordBits firstTick).length+2) b (Function.update b Port.stamp (wordBits firstTick ++ [])) at second
  rw [hst, length_wordBits] at second
  let h' := packed w (H.val-(1+q.val))
  let g' := packed w (left.val-(1+q.val))
  let e' := packed w (elapsed.val+(1+q.val))
  have he : r' = ![h',g',e',q,(1 : Word w),firstTick] := by funext j; fin_cases j <;> rfl
  have last := clearMeter_runs pub s h' g' e' q firstTick max (wordBits firstTick)
  rw [← he] at last
  exact ⟨t+(5*w+2)+2*(8*w+3), by omega, (first.followedBy second).followedBy last⟩

end TeamLocalClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamLocalClockLoop.lean
section

/-! # Clocked physical opcode dispatch at a processor boundary

The opcode and its source registers determine the burst length before any
arithmetic updates, probes, private calls or path choices. The live PC label
is retained on a refusal. A successful charge stores the first probe time and
then enters the project's physical opcode implementation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Loop

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k m : ℕ}

/-- Static kind of an instruction at the point where its tick guard runs. -/
inductive Kind (r : ℕ) where
  | accept | reject | ordinary | burst (length : Fin r)
  deriving Fintype

/-- Native halts and forbidden opcodes are terminal; private macros take their burst
length from the named live register. -/
def kind (P : TeamOpcode.Program p r k m) (pc : Fin p) : Kind r :=
  match P.tag pc with
  | .call _ _ len _ | .callReg _ _ len _ => .burst len
  | .sign .. => .ordinary
  | .native => match P.base.code pc with
    | .accept => .accept
    | .reject | .loadPrivate .. | .storePrivate .. | .returnState .. => .reject
    | _ => .ordinary

/-- A refusal retains the fetched PC for the successor; a checked opcode exit requests
the actual callback with its freshly prepared architectural state. -/
inductive Exit (p r m : ℕ) where
  | accepted | reject | handoff (pc : Fin p) | callback (out : TeamOpcode.Exit p r m)
  deriving Fintype

/-- All labels of the fixed pre-callback code. -/
inductive Label (P : TeamOpcode.Program p r k m) where
  | enter (pc : Fin p)
  | size (pc : Fin p) (len : Fin r) (q : SuccessorCap.State)
  | stage (pc : Fin p) (len : Fin r) (q : (stageLength (k := k) len).State)
  | check (pc : Fin p) (q : StepState)
  | clear (out : Exit p r m) (q : (clearMeter (r := r) (k := k)).State)
  | finish (pc : Fin p) (q : (finishCharge (r := r) (k := k)).State)
  | opcode (q : TeamOpcode.Dispatch.Label P)
  | exit (out : Exit p r m)
  deriving Fintype

private def sizePorts (len : Fin r) : TapeWord.ScanPort → Port r k
  | .left => .isa (.reg len)
  | .right => .maxBurst
  | .tmp => .meter (.work 0)
  | .out => .meter (.work 1)

private theorem sizePorts_inj (len : Fin r) : Function.Injective (sizePorts (k := k) len) := by
  intro u v he
  cases u <;> cases v <;> simp_all [sizePorts]

private def sizeLabel {P : TeamOpcode.Program p r k m} (pc : Fin p) (len : Fin r) :
    SuccessorCap.State → Label P
  | .done ok => if ok then .stage pc len (stageLength len).body.entry else .exit .reject
  | q => .size pc len q

private def checkLabel {P : TeamOpcode.Program p r k m} (pc : Fin p) : StepState → Label P
  | .done .handoff => .clear (.handoff pc) clearMeter.body.entry
  | .done .reject => .clear .reject clearMeter.body.entry
  | .done .execute => .finish pc finishCharge.body.entry
  | q => .check pc q

private def opcodeLabel {P : TeamOpcode.Program p r k m} : TeamOpcode.Dispatch.Label P → Label P
  | .exit out => .exit (.callback out)
  | q => .opcode q

/-- The physical guard, charge, timestamp preparation and opcode dispatch share one table.
Its labels depend on the fixed program, not on the word width or processor length. -/
def rows (P : TeamOpcode.Program p r k m) : StackCode (Port r k) (Label P)
  | .enter pc => .goto (match kind P pc with
    | .accept => .exit .accepted
    | .reject => .exit .reject
    | .ordinary => .check pc (.guard (.scan false (.left true)))
    | .burst len => .size pc len (.left true))
  | .size pc len q => (SuccessorCap.code q).rename (sizePorts len) (sizeLabel pc len)
  | .stage pc len q => ((stageLength len).body.code q).rename id
      (fun u => u.elim (.check pc (.guard (.scan false (.left true)))) (.stage pc len))
  | .check pc q => (stepCode q).rename Port.meter (checkLabel pc)
  | .clear out q => (clearMeter.body.code q).rename id (fun u => u.elim (.exit out) (.clear out))
  | .finish pc q => (finishCharge.body.code q).rename id
      (fun u => u.elim (.opcode (.enter pc)) (.finish pc))
  | .opcode q => (TeamOpcode.Dispatch.rows P q).rename Port.isa opcodeLabel
  | .exit _ => .halt false

private theorem installRoutine {K Z : Type} [DecidableEq K] (routine : FiniteRoutine K) (C : StackCode K Z)
    (label : routine.State → Z) (exit : Z) (hc : ∀ q, C (label q) = (routine.body.code q).rename id
      (fun u => u.elim exit label)) {t : ℕ} {s b : Stacks K} (run : routine.Runs t s b) :
    StackRuns C t (label routine.body.entry) s exit b := by
  have h := run.lift id Function.injective_id (fun u => u.elim exit label) s (target := C) (by
    rintro (_ | q) hr
    · contradiction
    · exact hc q)
  have hi (v : Stacks K) : installStacks id s v = v := funext fun j => installStacks_at Function.injective_id s v j
  simpa only [hi, Option.elim_some, Option.elim_none] using h

/-- The literal word limit on a private read is checked against the actual live register
before entering the staging or metering code. -/
theorem size_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (len : Fin r) :
    StackRuns (rows P) (8*w+2) (.size s.pc len (.left true)) (bank pub s H left elapsed max)
      (if s.reg len ≤ max then .stage s.pc len (stageLength len).body.entry else .exit .reject)
      (bank pub s H left elapsed max) := by
  have h := SuccessorCap.run_lift (sizePorts len) (sizePorts_inj len) (sizeLabel s.pc len)
    (target := rows P) (by intro u hu; cases u <;> first | rfl | simp [SuccessorCap.code] at hu)
    (bank pub s H left elapsed max)
    (show (wordBits (s.reg len)).length = (wordBits max).length by simp) rfl rfl
  change StackRuns (rows P) (8*(wordBits (s.reg len)).length+2) _ _
    (sizeLabel s.pc len (.done (decide (TapeWord.value (wordBits (s.reg len)) ≤ TapeWord.value (wordBits max))))) _ at h
  simpa only [length_wordBits, TapeWord.value_wordBits, sizeLabel, decide_eq_true_eq, Fin.le_def] using h

private theorem stage_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (len : Fin r) :
    StackRuns (rows P) (6*w+3) (.stage s.pc len (stageLength len).body.entry) (bank pub s H left elapsed max)
      (.check s.pc (.guard (.scan false (.left true))))
      (banks pub s.logged (chargeRegisters H left elapsed (s.reg len)) max []) :=
  installRoutine (stageLength (k := k) len) (rows P) (Label.stage s.pc len) _ (fun _ => rfl) (stageLength_runs ..)

private theorem check_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed q max : Word w) :
    ∃ t ≤ 2*(8*w+2)+600*(w+1)^2, StackRuns (rows P) t (.check s.pc (.guard (.scan false (.left true))))
      (banks pub s.logged (chargeRegisters H left elapsed q) max [])
      (checkLabel s.pc (.done (decision H.val left.val q.val)))
      (banks pub s.logged (if decision H.val left.val q.val = .execute then chargedRegisters H left elapsed q
        else chargeRegisters H left elapsed q) max []) := by
  obtain ⟨t, ht, hr⟩ := step_run H left elapsed q 0 []
  have h := hr.lift Port.meter (fun _ _ he => Port.meter.inj he) (checkLabel s.pc)
    (banks pub s.logged (chargeRegisters H left elapsed q) max []) (target := rows P) (by
      intro z hz; cases z with
      | guard | charge => rfl
      | done d => simp [stepCode] at hz)
  exact ⟨t, ht, by simpa only [install_meter, checkLabel] using h⟩

private theorem opcode_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (reg : Fin 6 → Word w) (max : Word w) (stamp : List Bool) :
    ∃ t ≤ 110*(w+1)^2, StackRuns (rows P) t (.opcode (.enter s.pc)) (banks pub s.logged reg max stamp)
      (.exit (.callback (TeamOpcode.prepare P pub s).1)) (banks pub (TeamOpcode.prepare P pub s).2 reg max stamp) := by
  obtain ⟨t, ht, run⟩ := TeamOpcode.Dispatch.step P pub s
  have h := run.lift Port.isa (fun _ _ he => Port.isa.inj he) opcodeLabel (banks pub s.logged reg max stamp)
    (target := rows P) (by intro q hq; cases q <;> first | rfl | simp [TeamOpcode.Dispatch.rows] at hq)
  exact ⟨t, ht, by simpa only [install_isa, opcodeLabel] using h⟩

/-- Exact callback and physical bank produced after guard/charge for one staged opcode.
A refused handoff restores the entire entry bank. -/
def afterGuard (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed q max : Word w) : Exit p r m × Stacks (Port r k) :=
  match decision H.val left.val q.val with
  | .handoff => (.handoff s.pc, bank pub s H left elapsed max)
  | .reject => (.reject, bank pub s H left elapsed max)
  | .execute => let prep := TeamOpcode.prepare P pub s
                (.callback prep.1, banks pub prep.2 (chargeRegisters (packed w (H.val-(1+q.val)))
                  (packed w (left.val-(1+q.val))) (packed w (elapsed.val+(1+q.val))) 0)
                  max (wordBits (packed w (elapsed.val+1))))

private theorem after_guard_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (H left elapsed q max : Word w) (safe : elapsed.val+left.val < 2^w) :
    ∃ t ≤ 1000*(w+1)^2, StackRuns (rows P) t (.check s.pc (.guard (.scan false (.left true))))
      (banks pub s.logged (chargeRegisters H left elapsed q) max []) (.exit (afterGuard P pub s H left elapsed q max).1)
      (afterGuard P pub s H left elapsed q max).2 := by
  obtain ⟨t, ht, hcheck⟩ := check_run P pub s H left elapsed q max
  cases hd : decision H.val left.val q.val with
  | handoff =>
    have hc := installRoutine clearMeter (rows P) (.clear (.handoff s.pc)) _ (fun _ => rfl)
      (clearMeter_runs pub s.logged H left elapsed q 0 max [])
    simp only [hd, checkLabel, reduceCtorEq, ↓reduceIte] at hcheck
    exact ⟨t+2*(8*w+3), by nlinarith [Nat.zero_le (w*w)], by simpa only [afterGuard, hd, bank] using hcheck.trans hc⟩
  | reject =>
    have hc := installRoutine clearMeter (rows P) (.clear .reject) _ (fun _ => rfl)
      (clearMeter_runs pub s.logged H left elapsed q 0 max [])
    simp only [hd, checkLabel, reduceCtorEq, ↓reduceIte] at hcheck
    exact ⟨t+2*(8*w+3), by nlinarith [Nat.zero_le (w*w)], by simpa only [afterGuard, hd, bank] using hcheck.trans hc⟩
  | execute =>
    obtain ⟨tf, hf, finish⟩ := finishCharge_runs pub s.logged H left elapsed q max hd safe
    have hfinish := installRoutine finishCharge (rows P) (.finish s.pc) _ (fun _ => rfl) finish
    obtain ⟨top, ho, hop⟩ := opcode_run P pub s _ max (wordBits (packed w (elapsed.val+1)))
    simp only [hd, checkLabel, ↓reduceIte] at hcheck
    exact ⟨t+tf+top, by nlinarith [Nat.zero_le (w*w)], by simpa only [afterGuard, hd] using (hcheck.trans hfinish).trans hop⟩

/-- Native terminal instructions bypass charging; all other instructions use the pre-fetched
length, and a private call above the read cap is rejected before entering the guard. -/
def result (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) : Exit p r m × Stacks (Port r k) :=
  match kind P s.pc with
  | .accept => (.accepted, bank pub s H left elapsed max)
  | .reject => (.reject, bank pub s H left elapsed max)
  | .ordinary => afterGuard P pub s H left elapsed 0 max
  | .burst len => if s.reg len ≤ max then afterGuard P pub s H left elapsed (s.reg len) max
    else (.reject, bank pub s H left elapsed max)

/-- One concrete fixed table guards the whole instruction, stamps its first probe tick
and dispatches it on the actual `ISA.configBank`. Local refusal, over-budget rejection,
and native halt all return their prescribed architecture without executing the opcode. -/
theorem step (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (safe : elapsed.val + left.val < 2^w) :
    ∃ t ≤ 1050*(w+1)^2, StackRuns (rows P) t (.enter s.pc) (bank pub s H left elapsed max)
      (.exit (result P pub s H left elapsed max).1) (result P pub s H left elapsed max).2 := by
  cases hk : kind P s.pc with
  | accept | reject =>
    exact ⟨1, by nlinarith [Nat.zero_le (w*w)], by simp only [result, hk]; exact .cons (.goto (by simp [rows, hk])) (.nil ..)⟩
  | ordinary =>
    obtain ⟨t, ht, hrun⟩ := after_guard_run P pub s H left elapsed 0 max safe
    simp only [result, hk]
    exact ⟨t+1, by nlinarith [Nat.zero_le (w*w)], .cons (.goto (by simp [rows, hk])) hrun⟩
  | burst len =>
    have hs := size_run P pub s H left elapsed max len
    by_cases hb : s.reg len ≤ max
    · rw [ite_eq_left hb] at hs
      obtain ⟨t, ht, run⟩ := after_guard_run P pub s H left elapsed (s.reg len) max safe
      have all := (hs.trans (stage_run P pub s H left elapsed max len)).trans run
      simp only [result, hk, hb, ↓reduceIte]
      exact ⟨8*w+2+(6*w+3)+t+1, by nlinarith [Nat.zero_le (w*w)], .cons (.goto (by simp [rows, hk])) all⟩
    · rw [ite_eq_right hb] at hs
      simp only [result, hk, hb, ↓reduceIte]
      exact ⟨8*w+2+1, by nlinarith [Nat.zero_le (w*w)], .cons (.goto (by simp [rows, hk])) hs⟩

end TeamLocalClock.Loop

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamLocalClockModel.lean
section

/-!
# Finite program-counter labels and full-word successor frames

A decoded register message has a word-sized PC. The physical dispatcher names
only the valid labels of its fixed table. Encoding a valid finite PC commutes
with every adaptive RAM instruction, including the sign and private choice
tape of a subroutine. An out-of-range PC rejects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Model

open VPVNP BurstRAM RAMTape.PublicExprMachine Filter

variable {w p r k m : ℕ} {S R : Type*}

/-- Relabel only the continuing register state. Read addresses, intervals, private
choice identities, terminal signs and branch slots are preserved literally. -/
def mapControl (f : S → R) : TeamRAM.Instr w S → TeamRAM.Instr w R
  | .accept => .accept
  | .reject => .reject
  | .localStep next sign => .localStep (f next) sign
  | .choose next => .choose (f ∘ next)
  | .load a next => .load a (f ∘ next)
  | .store a v next => .store a v (f next)
  | .call a n run next => .call a n run (f next)

/-- The local memory actions are invariant under control relabeling. -/
theorem action_mapControl (f : S → R) (i : TeamRAM.Instr w S) :
    (mapControl f i).action = i.action := by cases i <;> rfl

/-- Successful private or ordinary continuations retain the same output sign. -/
theorem advance_mapControl (f : S → R) (i : TeamRAM.Instr w S) (bs : List Bool) (vs : List (Word w)) :
    (mapControl f i).advance bs vs = (i.advance bs vs).map (fun z => (f z.1,z.2)) := by
  cases i with
  | accept | reject => rfl
  | localStep next sign => cases bs <;> cases vs <;> rfl
  | choose next =>
    cases bs with
    | nil => rfl
    | cons b tail => cases tail <;> cases vs <;> rfl
  | load a next | store a _ next =>
    cases bs <;> cases vs with
    | nil => rfl
    | cons v tail => cases tail <;> rfl
  | call a n run next =>
    simp only [mapControl, TeamRAM.Instr.advance]
    split <;> simp [Option.map_map, Function.comp_def]

/-- Commuting with fetch suffices for equality of complete native signed event histories
on every initial memory and every proposed choice tape. -/
theorem execute_commutes (f : S → R) (P : S → TeamRAM.Instr w S) (T : R → TeamRAM.Instr w R)
    (h : ∀ s, T (f s) = mapControl f (P s)) (s : S) (mem : Memory w) (bs : List (List Bool)) :
    TeamRAM.execute T (f s) mem bs = TeamRAM.execute P s mem bs := by
  induction bs generalizing s mem with
  | nil => cases e : P s <;> simp [TeamRAM.execute, h, e, mapControl]
  | cons bits tail ih =>
    rw [TeamRAM.execute, TeamRAM.execute, h, action_mapControl]
    cases he : (P s).action with
    | none => rfl
    | some act =>
      simp only [advance_mapControl]
      cases ha : (P s).advance bits (TeamRAM.previous mem act) with
      | none => rfl
      | some result =>
        obtain ⟨next, sign⟩ := result
        simp only [Option.map_some, ih]

/-- Encode the fixed PC label and retain all architectural register words. -/
def encode (s : TeamOpcode.State w p r) : TeamTapeHandoff.Control w r := ⟨packed w s.pc.val, s.reg⟩

/-- The actual full-word fetch, using the physical finite-PC decoder before accessing the table. -/
def wordFetch (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (s : TeamTapeHandoff.Control w r) : TeamRAM.Instr w (TeamTapeHandoff.Control w r) :=
  match TeamLocalClockPC.lookup p s.pc.val with
  | .live pc => mapControl encode (P.fetch pub macros ⟨pc, s.regs⟩)
  | .accepted | .reject => .reject

/-- Every fixed table label has the same fetched instruction in the word-sized model. -/
theorem fetch_encode (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (fits : p ≤ 2^w) (s : TeamOpcode.State w p r) :
    wordFetch P pub macros (encode s) = mapControl encode (P.fetch pub macros s) := by
  rw [wordFetch, encode, TeamLocalClockPC.lookup_packed _ fits]

/-- An invalid full-word PC is rejected before indexing the finite program. -/
theorem fetch_badPC (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (s : TeamTapeHandoff.Control w r) (bad : p ≤ s.pc.val) :
    wordFetch P pub macros s = .reject := by
  rw [wordFetch, (TeamLocalClockPC.lookup_reject_iff ..).mpr bad]

/-- Full-word and finite-PC runs are identical on the exact choice blocks, at all memories. -/
theorem execute_encode (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (fits : p ≤ 2^w) (start : TeamOpcode.State w p r) (mem : Memory w) (bits : List (List Bool)) :
    TeamRAM.execute (wordFetch P pub macros) (encode start) mem bits =
      TeamRAM.execute (P.fetch pub macros) start mem bits :=
  execute_commutes encode _ _ (fetch_encode P pub macros fits) start mem bits

/-- The quantitative typed handoff and sorted-record theorem for the actual finite
instruction-table program. One word-sized PC frame at each boundary represents precisely
the native finite-PC run, including the private word interval and all signed callbacks. -/
theorem eventually_execute_iff_joint {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, ∀ hr : 0 < teams, ∀ {w p r k m : ℕ}
      (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m),
      p ≤ 2^w → ∀ (start : TeamOpcode.State w p r) (limit : Word w),
      limit.val = TeamScales.ticks ξ teams n → ∀ I : ℕ, I ≤ teams*(3*TeamScales.block ξ n) →
      ∀ (header : ℕ → Word w) (es : List (TeamRAM.Event w)) (bits : List (List Bool)),
      (∀ e ∈ es, e.action.extra ≤ TeamScales.width n (1/2)) → TeamTapeHandoff.cost es ≤ limit.val →
      let h := Nat.clog 2 (4*TeamScales.block ξ n)
      ∀ place : Equiv.Perm (Fin (2^(h+Nat.clog 2 teams))),
        TeamRAM.execute (P.fetch pub macros) start (RAMMemory.initialMemory I header) bits = some es ↔
        ∃! t : TeamTapeHandoff.Joint w r teams h,
          t.Valid hr (TeamScales.block ξ n) (wordFetch P pub macros) (encode start) limit I header es bits place := by
  filter_upwards [TeamTapeHandoff.eventually_execute_iff_joint hξ hξ'] with n h
  intro teams hr w p r k m P pub macros fits start limit he I hi header es bits hb ht width place
  rw [← execute_encode P pub macros fits]
  exact h teams hr _ _ limit he I hi header es bits hb ht place

end TeamLocalClock.Model

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamLocalClockStartupLayout.lean
section

/-!
# Wiring the successor decoder directly into the local processor

Register words land on the architectural ISA register stacks and the last
word lands on clock register two. Status, PC, scratch and unread incident
data have their own ports beside the existing local clock bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff

variable {p r k w : ℕ}

/-- Physical startup stacks beside the architecture and meter. -/
inductive Port (r k : ℕ) where
  | wire | width | tmp | tag | pc | clock (u : TeamLocalClock.Port r k)
  deriving DecidableEq, Fintype

/-- The first word is the PC, the middle words are ISA registers and the last is elapsed time. -/
def fieldPort : Fin (r + 2) → Port r k :=
  Fin.cons .pc (Fin.snoc (fun i => .clock (.isa (.reg i))) (.clock (.meter (.reg 2))))

/-- Installation of the canonical frame decoder at the startup bank. -/
def codecPorts : Codec.Port r → Port r k
  | .field i => fieldPort i
  | .wire => .wire
  | .width => .width
  | .tmp => .tmp
  | .tag => .tag

private def sourcePort : Port r k → Codec.Port r
  | .clock (.isa (.reg i)) => .field i.castSucc.succ
  | .clock (.meter (.reg _)) => .field (Fin.last r).succ
  | .pc => .field 0
  | .wire => .wire
  | .width => .width
  | .tmp => .tmp
  | .tag => .tag
  | .clock _ => .tmp

theorem codecPorts_injective : Function.Injective (@codecPorts r k) := by
  apply Function.LeftInverse.injective (g := sourcePort)
  intro a
  cases a with
  | field i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.lastCases ?_ (fun x => ?_) j <;>
        simp only [codecPorts, fieldPort, Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc,
          sourcePort]
  | _ => rfl

/-- Architectural register values recovered from a canonical incoming frame. -/
def registers : Frame w r → Fin r → Word w
  | .live _ regs _ => regs
  | .accepted _ => fun _ => 0

private def pcWord : Frame w r → Word w
  | .live pc _ _ => pc
  | .accepted _ => 0

private theorem words_eq (f : Frame w r) :
    f.words = List.ofFn (Fin.cons (pcWord f) (Fin.snoc (registers f) f.elapsed)) := by
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [List.ofFn_succ']
  cases f <;> simp [Frame.words, Frame.elapsed, registers, pcWord, List.concat_eq_append,
    List.ofFn_const]

private theorem field_word (f : Frame w r) (i : Fin (r + 2)) :
    Codec.fields f i =
      wordBits ((Fin.cons (pcWord f) (Fin.snoc (registers f) f.elapsed) :
        Fin (r + 2) → Word w) i) := by
  unfold Codec.fields
  congr 1
  simp only [List.get_eq_getElem, Fin.val_cast, words_eq f, List.getElem_ofFn]

/-- Bank after a decoded frame has been installed, with the public local block and global count. -/
def decoded (pub : Fin k → Word w) (f : Frame w r) (H global max : Word w)
    (suffix : List Bool) : Stacks (Port r k)
  | .wire => suffix
  | .width => List.replicate w true
  | .tag => [f.halted]
  | .pc => wordBits (pcWord f)
  | .tmp => []
  | .clock (.isa u) => ISA.bank pub 0 (registers f) [] u
  | .clock (.meter u) => ISA.bank Fin.elim0 0 (chargeRegisters H global f.elapsed 0) [] u
  | .clock .stamp | .clock .copyScratch => []
  | .clock .maxBurst => wordBits max

/-- The entry stack bank contains raw incident bits, public initialization words and
empty decoder destinations. It depends only on the raw message and public parameters. -/
noncomputable def input (pub : Fin k → Word w) (H limit max : Word w) (raw : List Bool) :
    Stacks (Port r k) :=
  installStacks codecPorts (decoded pub (.accepted 0) H limit max []) (Codec.incoming r w raw)

theorem decoded_codec (pub : Fin k → Word w) (f : Frame w r) (H g max : Word w)
    (suffix : List Bool) (u : Codec.Port r) :
    decoded pub f H g max suffix (codecPorts u) = Codec.bank f suffix u := by
  cases u with
  | field i =>
    change decoded pub f H g max suffix (fieldPort i) = Codec.fields f i
    rw [field_word]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.lastCases ?_ (fun x => ?_) j <;>
        simp [fieldPort, decoded, ISA.bank, chargeRegisters]
  | _ => rfl

private theorem decoded_outside (pub : Fin k → Word w) (f : Frame w r) (H g max : Word w)
    (suffix : List Bool) (u : Port r k) (outside : ∀ v, codecPorts v ≠ u) :
    decoded pub f H g max suffix u = decoded pub (.accepted 0) H g max [] u := by
  cases u with
  | wire => exact (outside .wire rfl).elim
  | width => exact (outside .width rfl).elim
  | tmp => exact (outside .tmp rfl).elim
  | tag => exact (outside .tag rfl).elim
  | pc => exact (outside (.field 0) rfl).elim
  | clock u =>
    cases u with
    | isa u =>
      cases u with
      | reg i =>
        apply False.elim (outside (.field i.castSucc.succ) ?_)
        simp [codecPorts, fieldPort]
      | _ => rfl
    | meter u =>
      cases u with
      | reg i =>
        have h : i ≠ 2 := by
          rintro rfl
          apply outside (.field (Fin.last r).succ)
          simp [codecPorts, fieldPort]
        fin_cases i <;> first | rfl | contradiction
      | _ => rfl
    | _ => rfl

/-- Frame decoding installs real register and clock words into their final physical ports. -/
theorem decoded_install (pub : Fin k → Word w) (f : Frame w r) (H g max : Word w)
    (suffix : List Bool) :
    installStacks codecPorts (input pub H g max (f.bits ++ suffix)) (Codec.bank f suffix) =
      decoded pub f H g max suffix := by
  apply installStacks_frame codecPorts_injective (decoded_codec pub f H g max suffix)
  intro u hu
  exact (decoded_outside pub f H g max suffix u hu).trans (installStacks_outside _ _ hu).symm

/-- A live frame gives exactly the bank expected by the local clock dispatcher. -/
theorem decoded_clock (pub : Fin k → Word w) (pc : Fin p) (z elapsed : Word w)
    (regs : Fin r → Word w) (H g max : Word w) (suffix : List Bool) (u : TeamLocalClock.Port r k) :
    decoded pub (.live z regs elapsed) H g max suffix (.clock u) =
      TeamLocalClock.bank pub ⟨pc, regs⟩ H g elapsed max u := by
  cases u <;> rfl

/-- Updating the clock bank leaves the instruction fields and unread link suffix in place. -/
theorem meter_install (pub : Fin k → Word w) (f : Frame w r) (H g g' max : Word w)
    (suffix : List Bool) :
    installStacks (Port.clock ∘ TeamLocalClock.Port.meter) (decoded pub f H g max suffix)
      (ISA.bank Fin.elim0 0 (chargeRegisters H g' f.elapsed 0) []) =
      decoded pub f H g' max suffix := by
  apply installStacks_frame (fun _ _ h => TeamLocalClock.Port.meter.inj (Port.clock.inj h))
  · intro u; rfl
  · intro u hu
    cases u with
    | clock u =>
      cases u with
      | meter v => exact (hu v rfl).elim
      | _ => rfl
    | _ => rfl

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI

end

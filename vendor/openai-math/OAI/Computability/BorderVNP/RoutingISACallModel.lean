-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.RoutingISAAddress
import OAI.Computability.VPVNP.RAMTapeSuccessorEnds
import OAI.Computability.BorderVNP.PackedScanSpec
import OAI.Computability.BorderVNP.BranchCurveDimension

-- OAI/Computability/BorderVNP/TeamOpcodeDispatch.lean
section

/-! # Physical word instructions in a signed RAM block

The fixed control dispatches each native arithmetic instruction on bit stacks. Division and
remainder first scan and restore the *original* divisor, including when it is also the output
register. Binary guesses, shared-memory loads/stores and private calls reach distinct typed
exits. No instruction consults shared memory during this preparation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcode.Dispatch

open VPVNP.RAMTape VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {p r k m w : ℕ}

/-- Control states for the ordinary dispatcher, the divisor check and its typed exits. -/
inductive Label (P : Program p r k m) where
  | enter (pc : Fin p)
  | preflight (pc : Fin p) (operand : Fin r) (q : SuccessorEnds.State)
  | select (idReg address length : Fin r) (next : Fin p) (q : TeamOpcodeSelect.State m)
  | isa (q : ISA.State P.base)
  | exit (out : Exit p r m)
  deriving Fintype

/-- The arithmetic preparation table, independent of the runtime word width. -/
def rows (P : Program p r k m) : StackCode (ISA.Port r k) (Label P)
  | .enter pc => match P.tag pc with
    | .sign b next => .goto (.exit (.sign b next))
    | .call j a l next => .goto (.exit (.call j a l next))
    | .callReg idReg a l next => .goto (.select idReg a l next .enter)
    | .native => let i := P.base.code pc
                 if permitted i then match divisor i with
                   | some y => .goto (.preflight pc y (.read false false))
                   | none => .goto (.isa (ISA.entry P.base pc))
                 else .goto (.exit (.native .reject))
  | .preflight pc _ (.done _ nz) =>
    .goto (if nz then .isa (ISA.entry P.base pc) else .exit (.native .reject))
  | .preflight pc operand q =>
    (SuccessorEnds.code (.reg operand) (.work 15) q).rename id (Label.preflight pc operand)
  | .select _ a l next (.done j) => .goto (.exit (selectedExit j a l next))
  | .select idReg a l next q => (TeamOpcodeSelect.code m idReg q).rename id (Label.select idReg a l next)
  | .isa q => match ISA.resume? P.base q with
    | none => (ISA.code P.base q).rename id Label.isa
    | some cb => .goto (.exit (.native cb))
  | .exit _ => .halt true

private theorem install_id {K : Type*} (base small : Stacks K) : installStacks id base small = small := by
  funext i; exact installStacks_at Function.injective_id ..

private theorem native_run (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) :
    let i := P.base.code s.pc
    let cb := ISA.exitFor i ((ISA.jumpTest i s.logged).getD false)
    ∃ t ≤ 100*(w+1)^2 + 3, StackRuns (rows P) t (.isa (ISA.entry P.base s.pc))
      (ISA.configBank pub s.logged) (.exit (.native cb)) (ISA.configBank pub (ISA.post i pub s.logged)) := by
  intro i cb
  obtain ⟨t, ht, run⟩ := ISA.dispatch_step P.base pub s.logged
  have hc (q) (h : (ISA.code P.base q).returns = false) :
      rows P (.isa q) = (ISA.code P.base q).rename id Label.isa := by
    simp only [rows, ISA.resume_none_of_continuing _ _ h]
  have lifted := run.lift id Function.injective_id Label.isa (ISA.configBank pub s.logged) hc
  simp only [install_id] at lifted
  let b := ISA.configBank pub (ISA.post i pub s.logged)
  have last : StackRuns (rows P) 1 (.isa (ISA.callback P.base cb)) b (.exit (.native cb)) b :=
    .cons (.goto (by simp [rows])) (.nil ..)
  change t ≤ 100*(w+1)^2*(0+1)+2 at ht
  exact ⟨t+1, by omega, lifted.trans last⟩

private theorem preflight_run (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) (y : Fin r) :
    let z := s.reg y
    let endLabel : Label P := if z ≠ 0 then .isa (ISA.entry P.base s.pc) else .exit (.native .reject)
    StackRuns (rows P) (4*w+3) (.preflight s.pc y (.read false false)) (ISA.configBank pub s.logged)
      endLabel (ISA.configBank pub s.logged) := by
  intro z endLabel
  let bank := ISA.configBank pub s.logged
  let scanner := SuccessorEnds.code (ISA.Port.reg y : ISA.Port r k) (.work 15)
  have hc (q) (h : (scanner q).returns = false) :
      rows P (.preflight s.pc y q) = (scanner q).rename id (Label.preflight s.pc y) := by
    cases q <;> first | rfl | contradiction
  have hr := SuccessorEnds.word_run (ISA.Port.reg y) (.work 15) (by intro h; cases h) bank z rfl rfl
  have lift := hr.lift id Function.injective_id (Label.preflight s.pc y) bank hc
  simp only [install_id] at lift
  have hz : decide (0 < z.val) = decide (z ≠ 0) := by simp [Fin.pos_iff_ne_zero]
  have tail : StackRuns (rows P) 1 (.preflight s.pc y (.done (decide (z.val+1 < 2^w)) (decide (0<z.val))))
      bank endLabel bank := by
    refine .cons (.goto ?_) (.nil ..)
    simp only [rows, hz, decide_eq_true_eq, endLabel]
  exact lift.trans tail

/-- The actual named-stack table produces the native instruction's signed/probe/call exit
and the correct post-instruction register bank in a quadratic number of elementary steps. -/
theorem step (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) :
    let prepared := prepare P pub s
    ∃ t ≤ 110*(w+1)^2, StackRuns (rows P) t (.enter s.pc) (ISA.configBank pub s.logged)
      (.exit prepared.1) (ISA.configBank pub prepared.2) := by
  intro result
  have spare : 4*w + 7 ≤ 10*(w+1)^2 := by nlinarith [Nat.zero_le (w*w)]
  have cap : 1 ≤ 110*(w+1)^2 := by nlinarith
  cases tag : P.tag s.pc with
  | sign b pc =>
    simp only [result, prepare, tag]
    exact ⟨1, cap, .cons (.goto (by simp [rows, tag])) (.nil ..)⟩
  | call j a l pc =>
    simp only [result, prepare, tag]
    exact ⟨1, cap, .cons (.goto (by simp [rows, tag])) (.nil ..)⟩
  | callReg idReg addr len pc =>
    let bank := ISA.configBank pub s.logged
    let j := TeamOpcodeSelect.select m (s.reg idReg).val
    have run := TeamOpcodeSelect.run_linked m idReg bank (s.reg idReg) rfl rfl
      (rows P) (Label.select idReg addr len pc) (by
        intro q hc; cases q <;> first | rfl | simp [TeamOpcodeSelect.code] at hc)
    have first : StackRuns (rows P) 1 (.enter s.pc) bank (.select idReg addr len pc .enter) bank :=
      .cons (.goto (by simp [rows,tag])) (.nil ..)
    have last : StackRuns (rows P) 1 (.select idReg addr len pc (.done j)) bank (.exit (selectedExit j addr len pc)) bank :=
      .cons (.goto rfl) (.nil ..)
    exact ⟨1+(4*w+6)+1,by nlinarith [Nat.zero_le (w*w)],by simpa only [result,prepare,tag] using (first.trans run).trans last⟩
  | native =>
    let i := P.base.code s.pc
    by_cases allow : permitted i = true
    · cases hd : divisor i with
      | none =>
        have hg : enabled i s = true := by simp [enabled, allow, hd]
        obtain ⟨t, ht, run⟩ := native_run P pub s
        refine ⟨t+1, by nlinarith, .cons (.goto (q' := .isa (ISA.entry P.base s.pc)) ?_) ?_⟩
        · simp only [rows, tag, ← show i = P.base.code s.pc from rfl, allow, ↓reduceIte, hd]
        · simpa only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, hg, ↓reduceIte] using run
      | some y =>
        have pre := preflight_run P pub s y
        dsimp only at pre
        have hg : enabled i s = decide (s.reg y ≠ 0) := by simp [enabled, allow, hd]
        by_cases nz : s.reg y ≠ 0
        · obtain ⟨t, ht, run⟩ := native_run P pub s
          refine ⟨(4*w+3+t)+1, by nlinarith, .cons (.goto (q' := .preflight s.pc y (.read false false)) ?_) ?_⟩
          · simp only [rows, tag, ← show i = P.base.code s.pc from rfl, allow, ↓reduceIte, hd]
          · rw [ite_eq_left nz] at pre
            have valid : enabled i s = true := hg.trans (decide_eq_true nz)
            simpa only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, valid, ↓reduceIte] using pre.trans run
        · refine ⟨4*w+3+1, by nlinarith, .cons (.goto (q' := .preflight s.pc y (.read false false)) ?_) ?_⟩
          · simp only [rows, tag, ← show i = P.base.code s.pc from rfl, allow, ↓reduceIte, hd]
          · simpa only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, hg, nz, decide_false,
              Bool.false_eq_true, ↓reduceIte] using pre
    · have dis : permitted i = false := Bool.eq_false_iff.mpr allow
      have hg : enabled i s = false := by simp [enabled, dis]
      refine ⟨1, cap, .cons (.goto (q' := .exit (.native .reject)) ?_) ?_⟩
      · simp only [rows, tag]; change (if permitted i then _ else _) = _; simp [dis]
      · simp only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, hg, Bool.false_eq_true, ↓reduceIte]
        exact .nil ..

end TeamOpcode.Dispatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamMemoryCallback.lean
section

/-! # Physical preparation and completion of an ordinary RAM probe

The processor stages the address before changing a load destination, including when the two
registers coincide. It guesses one full previous word, writes the previous and resulting
words to the shared sort buffer, and installs the result of a load. A store's previous word
is guessed and checked exactly like that of a load.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamMemoryCallback

open VPVNP RAMTape BurstRAM RAMSerialization TeamPrivateFragment TeamProbeEmit

variable {r k w H : ℕ}

/-- Register operands of an ordinary shared-memory instruction. -/
inductive Op (r : ℕ) where
  | load (dst address : Fin r)
  | store (address src : Fin r)
  deriving DecidableEq, Fintype

/-- Register whose original word addresses the external probe. -/
def Op.addr : Op r → Fin r | .load _ a | .store a _ => a

/-- The register file, physical paired-probe buffer, probe tick, and reusable copy scratch. -/
abbrev Port (r k : ℕ) := ISA.Port r k ⊕ TeamProbeEmit.Port ⊕ Bool

private abbrev isa (p : ISA.Port r k) : Port r k := .inl p
private abbrev emit (p : TeamProbeEmit.Port) : Port r k := .inr (.inl p)
private abbrev word (p : Operand) : Port r k := emit (.operand p)
private abbrev tick : Port r k := .inr (.inr false)
private abbrev temp : Port r k := .inr (.inr true)

private def src (op : Op r) : Port r k :=
  match op with | .load .. => word .before | .store _ reg => isa (.reg reg)

/-- Original register and tick values and a possibly reused probe buffer. -/
structure Ready (hw : 2 ≤ w+1) (H : ℕ) (pub : Fin k → Word w) (reg : Fin r → Word w)
    (t : Word w) (rs : List (WordRecord (w+1))) (s : Stacks (Port r k)) : Prop where
  /-- Register, public, and arithmetic work ports form a clean instruction boundary. -/
  registers : s ∘ isa = ISA.bank pub 0 reg []
  /-- Tick of the probe, starting at one in the global run. -/
  time : s tick = BurstRAM.wordBits t
  /-- Scratch used by copies and the binary guess is blank. -/
  tmp : s temp = []
  /-- Reused operand ports hold at most one logical word apiece. -/
  short : ∀ i, (s (word i)).length ≤ w
  /-- The scratch of the widening routine is blank. -/
  scratch : s (emit .temp) = []
  /-- All reused widened words fit the sorting width. -/
  lifted : ∀ i, (s (emit (.lifted i))).length ≤ w+1
  /-- Existing record prefix and remaining physical capacity. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ emit ∘ TeamProbeEmit.Port.buffer)
  /-- The five reusable serialization words fit the physical width. -/
  fields : ∀ j, (s (emit (.buffer (.field j)))).length ≤ w+1

private def pre (op : Op r) : FiniteRoutine (Port r k) :=
  ((TeamWords.assign (isa (.reg op.addr)) (word .address) temp).followedBy
    (TeamWords.assign tick (word .tick) temp)).followedBy (SliceArithmetic.CallClear.clear (word .before))

private def begun (s : Stacks (Port r k)) (op : Op r) : Stacks (Port r k) :=
  Function.update (Function.update (Function.update s (word .address) (s (isa (.reg op.addr)))) (word .tick)
    (s tick)) (word .before) []

private theorem pre_runs {hw : 2 ≤ w+1} {pub : Fin k → Word w} {reg : Fin r → Word w} {t : Word w}
    {rs : List (WordRecord (w+1))} {s : Stacks (Port r k)} (op : Op r) (ready : Ready hw H pub reg t rs s) :
    ∃ n ≤ 13*w+7, (pre op).Runs n s (begun s op) := by
  let mid := Function.update s (word .address) (s (isa (.reg op.addr)))
  let next := Function.update mid (word .tick) (s tick)
  have h1 := TeamWords.assign_runs (isa (.reg op.addr)) (word .address) temp (by simp) (by simp)
    (by simp) s ready.tmp
  have h2 := TeamWords.assign_runs tick (word .tick) temp (by simp) (by simp) (by simp) mid
    (by simpa [mid] using ready.tmp)
  have h3 := SliceArithmetic.CallClear.clear_runs (word .before) next
  have hreg : s (isa (.reg op.addr)) = BurstRAM.wordBits (reg op.addr) := congrFun ready.registers _
  simp only [mid, Function.update_of_ne (show tick ≠ (word .address : Port r k) by simp)] at h2
  refine ⟨_, ?_, (h1.followedBy h2).followedBy h3⟩
  have ha := ready.short .address; have ht := ready.short .tick; have hb := ready.short .before
  simp [mid, next, hreg, ready.time]; omega

/-- Words in the RAM probe, including the previous word on a store. -/
def operands (op : Op r) (reg : Fin r → Word w) (t old : Word w) : Operand → Word w
  | .address => reg op.addr | .tick => t | .before => old
  | .after => match op with | .load .. => old | .store _ i => reg i

/-- Architectural register update after the memory probe. -/
def registers (op : Op r) (reg : Fin r → Word w) (old : Word w) : Fin r → Word w :=
  match op with | .load dst _ => Function.update reg dst old | .store .. => reg

/-- The two physical slots to append, on the widened sorter wires. -/
def pair (op : Op r) (reg : Fin r → Word w) (t old : Word w) : List (WordRecord (w+1)) :=
  let z := operands op reg t old
  TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z)

private def setResult (op : Op r) : FiniteRoutine (Port r k) :=
  match op with | .load dst _ => TeamWords.assign (word .before) (isa (.reg dst)) temp | .store .. => .ret

private def post (op : Op r) : FiniteRoutine (Port r k) :=
  ((TeamWords.assign (src op) (word .after) temp).followedBy (TeamProbeEmit.program.onPorts emit)).followedBy
    (setResult op)

private abbrev guessed (s : Stacks (Port r k)) (op : Op r) (old : Word w) :=
  Function.update (begun s op) (word .before) (BurstRAM.wordBits old)

private theorem emit_inj : Function.Injective (emit : TeamProbeEmit.Port → Port r k) :=
  Sum.inr_injective.comp Sum.inl_injective

private theorem post_runs {hw : 2 ≤ w+1} {pub : Fin k → Word w} {reg : Fin r → Word w} {t : Word w}
    {rs : List (WordRecord (w+1))} {s : Stacks (Port r k)} (op : Op r) (old : Word w)
    (ready : Ready hw H pub reg t rs s) (free : rs.length+2 ≤ 4*H) :
    ∃ n out, n ≤ 167*w+215 ∧ (post op).Runs n (guessed s op old) out ∧
      Ready hw H pub (registers op reg old) t (rs++pair op reg t old) out := by
  let g := guessed s op old
  let z := operands op reg t old
  let staged := Function.update g (word .after) (g (src op))
  have hgReg (i) : g (isa (.reg i)) = BurstRAM.wordBits (reg i) := by
    exact congrFun ready.registers _
  have hsrc : g (src op) = BurstRAM.wordBits (z .after) := by
    cases op with
    | load d a => simp [g, guessed, src, z, operands]
    | store a i => exact hgReg i
  have tmpG : g temp = [] := ready.tmp
  have prepare := TeamWords.assign_runs (src op) (word .after) temp (by cases op <;> simp [src])
    (by cases op <;> simp [src]) (by simp) g tmpG
  have regStage : staged ∘ isa = ISA.bank pub 0 reg [] := ready.registers
  have hs : Staged hw H z rs (staged ∘ emit) := by
    refine ⟨?_,ready.scratch,ready.lifted,ready.buffer,ready.fields⟩
    intro i
    cases i with
    | address => exact congrFun ready.registers _
    | tick => exact ready.time
    | before => simp [staged, g, guessed, operands, z, emit, word]
    | after => simpa [staged, emit, word] using hsrc
  obtain ⟨em, small, he, emitRun, hend⟩ := TeamProbeEmit.runs hs free
  let v := installStacks emit staged small
  have hv : v ∘ emit = small := funext fun p => installStacks_at emit_inj staged small p
  have outside (p : ISA.Port r k) : v (isa p) = staged (isa p) := installStacks_outside _ _ (by simp [emit, isa])
  have outsideAux (p : Bool) : v (.inr (.inr p)) = staged (.inr (.inr p)) := installStacks_outside _ _ (by simp [emit])
  have rt := TeamProbeEmit.program.runs_onPorts emit_inj staged emitRun
  rw [installStacks_eq emit_inj staged (staged ∘ emit) (fun _ => rfl)] at rt
  have vregs : v ∘ isa = ISA.bank pub 0 reg [] := (funext outside).trans regStage
  have postV : Ready hw H pub reg t (rs++pair op reg t old) v := by
    rw [← hv] at hend
    exact ⟨vregs,(outsideAux false).trans ready.time,(outsideAux true).trans ready.tmp,
      fun i => by rw [show v (word i) = BurstRAM.wordBits (z i) from hend.operands i, length_wordBits],
      hend.scratch,hend.work,hend.buffer,hend.fields⟩
  have hl := ready.short .after
  have hlen : (g (word .after)).length ≤ w := hl
  have before : v (word .before) = BurstRAM.wordBits old := (congrFun hv _).trans (hend.operands .before)
  cases op with
  | store a i =>
    refine ⟨_,v,?_,(prepare.followedBy rt).followedBy (Routine.runs_ret v),postV⟩
    rw [hsrc, length_wordBits]; omega
  | load dst a =>
    let final := Function.update v (isa (.reg dst)) (BurstRAM.wordBits old)
    have update := TeamWords.assign_runs (word .before) (isa (.reg dst)) temp (by simp) (by simp) (by simp) v postV.tmp
    rw [before] at update
    have dval : v (isa (.reg dst)) = BurstRAM.wordBits (reg dst) := congrFun vregs _
    refine ⟨_,final,?_,(prepare.followedBy rt).followedBy update,?_,postV.time,postV.tmp,postV.short,
      postV.scratch,postV.lifted,postV.buffer,postV.fields⟩
    · rw [dval, hsrc, length_wordBits, length_wordBits, length_wordBits]; omega
    · rw [registers, ← ISA.bank_updateReg]
      funext p; by_cases eq : p = .reg dst <;> simp [final, eq, isa, ← vregs]

/-- Embedded stack labels of one complete ordinary load or store. -/
inductive Label (k : ℕ) (op : Op r) where
  | setup (q : (pre (k := k) op).State)
  | guess (q : TeamGuessWord.State)
  | finish (q : (post (k := k) op).State)
  | done
  deriving Fintype

private def guessPort : TeamGuessWord.Port → Port r k
  | .width => word .address | .saved => temp | .out => word .before

private theorem guess_inj : Function.Injective (guessPort (r := r) (k := k)) := by
  intro p q eq; cases p <;> cases q <;> simp_all [guessPort]

/-- Physical stack machine for one adaptive shared-memory load or store. -/
def code (op : Op r) : StackCode (Port r k) (Label k op)
  | .setup q => ((pre op).body.code q).rename id (fun z => z.elim (.guess .scan) Label.setup)
  | .guess .done => .goto (.finish (post op).body.entry)
  | .guess q => (TeamGuessWord.code q).rename guessPort Label.guess
  | .finish q => ((post op).body.code q).rename id (fun z => z.elim .done Label.finish)
  | .done => .halt true

/-- Entry point for the opcode controller before consuming any guessed old-word bits. -/
def entry (op : Op r) : Label k op := .setup (pre op).body.entry

/-- The real stack machine takes exactly one spelling of the previous word, appends both
physical records, preserves the continuation bits and commits the advertised registers.
The bound includes every instruction of staging, guessing, emission and register writeback. -/
theorem run {hw : 2 ≤ w+1} {pub : Fin k → Word w} {reg : Fin r → Word w} {t : Word w}
    {rs : List (WordRecord (w+1))} {s : Stacks (Port r k)} (op : Op r) (old : Word w) (suffix : List Bool)
    (ready : Ready hw H pub reg t rs s) (free : rs.length+2 ≤ 4*H) :
    ∃ n out, n ≤ 186*w+225 ∧ StackRuns (replay (code op)) n (entry op, (BurstRAM.wordBits old).reverse ++ suffix) s
      (.done,suffix) out ∧ Ready hw H pub (registers op reg old) t (rs++pair op reg t old) out := by
  obtain ⟨a, ha, preRun⟩ := pre_runs op ready
  have hpre := TeamLink.routine_id preRun (code op) Label.setup (.guess .scan) (fun _ => rfl)
  let mid := begun s op
  let bits := BurstRAM.wordBits (reg op.addr)
  have hreg : s (isa (.reg op.addr)) = bits := congrFun ready.registers _
  have hinit : installStacks guessPort mid (TeamGuessWord.bank bits [] []) = mid := by
    apply installStacks_eq guess_inj
    intro p
    cases p <;> simp [mid, begun, guessPort, TeamGuessWord.bank, ready.tmp, hreg]
  have hout : installStacks guessPort mid (TeamGuessWord.bank bits [] (BurstRAM.wordBits old)) = guessed s op old := by
    apply installStacks_frame guess_inj
    · intro p; cases p <;> simp [guessed, begun, guessPort, TeamGuessWord.bank, ready.tmp, hreg]
    · intro p hp
      have ho := Ne.symm (hp .out)
      change p ≠ word .before at ho
      simp [guessed, ho, mid]
  have hguess := TeamGuessWord.replay_runs (code op) guessPort guess_inj Label.guess mid
    (fun q h => by cases q <;> first | rfl | contradiction) bits (BurstRAM.wordBits old) suffix
    (by simp [bits])
  rw [hinit, hout, show bits.length = w from length_wordBits _] at hguess
  have hg : StackRuns (replay (code op)) 1 (.guess .done, suffix) (guessed s op old)
      (.finish (post op).body.entry, suffix) (guessed s op old) := .cons (.goto rfl) (.nil ..)
  obtain ⟨b,out,hb,postRun,houtReady⟩ := post_runs op old ready free
  have hpost := TeamLink.routine_id postRun (code op) Label.finish .done (fun _ => rfl)
  refine ⟨_,out,?_,(((replay_segment hpre _).trans hguess).trans hg).trans (replay_segment hpost suffix),houtReady⟩
  omega

end TeamMemoryCallback

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISABoot.lean
section

/-!
# Initializing the evaluator's shared-memory frame

Initially only the prescribed literal, exterior and pin words occupy RAM.
Public operand zero names the scratch frame. The remaining 31 public words
are read from the pinned processor parameters and stored by actual RAM
instructions. Fields counting dynamic records can initially be zero and are
written by the descriptor stages after reconstruction from the common header.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Install one public operand at the corresponding scratch-frame index. -/
def bootStep (i : Fin 31) : Code := .block [
  .publicWord 59 ⟨i.val + 1, by omega⟩, .constant 63 (Fin.ofNat _ i.val),
  .binary .add 62 60 63, .store 62 59]

/-- The initializer is a statically unrolled sequence of genuine stores. -/
def bootRows : (n : ℕ) → n ≤ 31 → Code
  | 0, _ => .nop
  | n+1, h => .seq (bootRows n (by omega)) (bootStep ⟨n, by omega⟩)

/-- Copy the finite parameter tuple into previously uninitialized shared RAM. -/
def bootFrame : Code := .seq (.publicWord 60 0) (bootRows 31 le_rfl)

/-- The initialization image at an intermediate program boundary. -/
def bootMemory {w : ℕ} (pub : Arg → Word w) (initial : Memory w) (count addr : ℕ) : Word w :=
  if h : (pub 0).val ≤ addr ∧ addr - (pub 0).val < count ∧ addr - (pub 0).val < 31 then
    pub ⟨addr - (pub 0).val + 1, by omega⟩
  else initial addr

private theorem bootMemory_zero {w : ℕ} (pub : Arg → Word w) (initial : Memory w) :
    bootMemory pub initial 0 = initial := by funext a; simp [bootMemory]

private theorem bootMemory_succ {w : ℕ} (pub : Arg → Word w) (initial : Memory w) (i : Fin 31) :
    Function.update (bootMemory pub initial i.val) ((pub 0).val + i.val)
      (pub ⟨i.val + 1, by omega⟩) = bootMemory pub initial (i.val+1) := by
  funext a
  by_cases ha : a = (pub 0).val+i.val
  · subst a
    simp [bootMemory, i.isLt]
  · rw [Function.update_of_ne ha]
    unfold bootMemory
    split_ifs with h₁ h₂ <;> first | rfl | omega

private theorem bootStep_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (i : Fin 31) (hs : s 60 = pub 0)
    (fits : (pub 0).val+31 ≤ 2^w) :
    ∃ es t, Runs pub macros (bootStep i) s m es t
      (Function.update m ((pub 0).val+i.val) (pub ⟨i.val+1, by omega⟩)) ∧
      t 60 = pub 0 ∧ traceCost es = 4 := by
  let r₁ : Bank w := Function.update s 59 (pub ⟨i.val+1, by omega⟩)
  let imm : Word 8 := Fin.ofNat _ i.val
  let v : Word w := Fin.ofNat _ imm.val
  let r₂ : Bank w := Function.update r₁ 63 v
  let r₃ : Bank w := Function.update r₂ 62 (BinaryOp.add.eval (r₂ 60) (r₂ 63))
  have a : Runs pub macros (.publicWord 59 ⟨i.val+1,by omega⟩) s m [tick w] r₁ m :=
    Runs.localStep m rfl rfl
  have b : Runs pub macros (.constant 63 imm) r₁ m [tick w] r₂ m := Runs.localStep m rfl rfl
  have c : Runs pub macros (.binary .add 62 60 63) r₂ m [tick w] r₃ m := Runs.localStep m rfl rfl
  have d := Runs.store pub macros 62 59 r₃ m
  have addr : (r₃ 62).val = (pub 0).val + i.val := by
    have hi := i.isLt
    simp only [r₃, Function.update_self, BinaryOp.eval, r₂, Function.update_of_ne (by decide : (60:Reg) ≠ 63),
      r₁, Function.update_of_ne (by decide : (60:Reg) ≠ 59), hs, Fin.val_add,
      v, imm, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2^8),
      Nat.mod_eq_of_lt (by omega : i.val < 2^w), Nat.mod_eq_of_lt (by omega : (pub 0).val+i.val < 2^w)]
  have val : r₃ 59 = pub ⟨i.val+1,by omega⟩ := by simp [r₃,r₂,r₁,Function.update]
  have final := a.seq (b.seq (c.seq d))
  rw [addr, val] at final
  refine ⟨_,r₃,final,?_,?_⟩
  · simp [r₃,r₂,r₁,Function.update,hs]
  · rfl

private theorem bootRows_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hs : s 60 = pub 0) (fits : (pub 0).val+31 ≤ 2^w)
    (n : ℕ) (hn : n ≤ 31) :
    ∃ es t, Runs pub macros (bootRows n hn) s m es t (bootMemory pub m n) ∧
      t 60 = pub 0 ∧ traceCost es = 1+4*n := by
  induction n with
  | zero =>
    rw [bootMemory_zero]
    exact ⟨_,s,Runs.localStep m rfl rfl,hs,rfl⟩
  | succ j ih =>
    obtain ⟨es,t,r,ht,he⟩ := ih (by omega)
    let i : Fin 31 := ⟨j,by omega⟩
    obtain ⟨fs,z,r',hz,hf⟩ := bootStep_run pub macros t (bootMemory pub m j) i ht fits
    rw [bootMemory_succ pub m i] at r'
    refine ⟨_,z,r.seq r',hz,?_⟩
    change VPVNP.RAMBuckets.cost _ (es++fs) = _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost es + traceCost fs = _
    omega

/-- On true shared memory the fixed initializer writes exactly the declared
31 words, preserves every outside address, and uses 126 logical ticks. -/
theorem bootFrame_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fits : (pub 0).val+31 ≤ 2^w) :
    ∃ es t, Runs pub macros bootFrame s m es t (bootMemory pub m 31) ∧ traceCost es = 126 := by
  let t := Function.update s 60 (pub 0)
  have first : Runs pub macros (.publicWord 60 0) s m [tick w] t m := Runs.localStep m rfl rfl
  obtain ⟨es,z,next,_,hcost⟩ := bootRows_run pub macros t m (Function.update_self ..) fits 31 le_rfl
  refine ⟨_,z,first.seq next,?_⟩
  change 1 + traceCost es = 126
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAAddressProof.lean
section

/-! # The addressed word returned by each routing fragment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Natural value stored at a field of the physically addressed input frame. -/
def frameField (pub : Arg → ℕ) (mem : ℕ → ℕ) (i : ℕ) : ℕ := mem (pub 0 + i)

private theorem readFrameNat {d a b : Reg} (ha : a ≠ b) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d a b f).evalNat pub mem s =
      Function.update (Function.update (Function.update s b f.val) a (pub 0 + f.val)) d
        (frameField pub mem f.val) := by
  simp [readFrame, Code.block, Code.evalNat, addressOp, frameField, Function.update_comm ha,
    ha]

/-- The evaluator scratch registers 62 and 63 hold the frame address and field offset. -/
theorem readFrameFixed (d : Reg) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d 62 63 f).evalNat pub mem s =
      Function.update (Function.update (Function.update s 63 f.val) 62 (pub 0 + f.val)) d
        (frameField pub mem f.val) :=
  readFrameNat (by decide) f pub mem s

/-- Symbolic calculation at the output of the physical-address fragment. -/
theorem physicalAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    physicalAddress.evalNat pub mem s 48 =
      physicalBitAddress (frameField pub mem 0) (frameField pub mem 1)
        (frameField pub mem 3) (frameField pub mem 4) (s 30) (s 31) := by
  by_cases side : s 30 < frameField pub mem 0 <;>
    simp (config := { decide := true }) [physicalAddress, Code.block, readFrameFixed, Code.evalNat,
      addressOp, physicalBitAddress, side, Nat.mul_comm, Nat.add_comm]

/-- Address of the beginning of the interval in the row-major triple table. -/
def tripleIndex (base teams a b c : ℕ) : ℕ := ((a*teams+b)*teams+c)+base

/-- Address of an ordered block total in the row-major pair table. -/
def pairIndex (base teams a b : ℕ) : ℕ := (a*teams+b)+base

/-- Position within the concatenated partner block of a bit with local quotient
`q`. The first positions are the common broadcast. The reverse-oriented data
follow the whole forward-oriented leg. -/
def legPosition (pub : Arg → ℕ) (mem : ℕ → ℕ) (endpoint relay other q : ℕ) : ℕ :=
  let R := frameField pub mem 1
  let front := mem (tripleIndex (frameField pub mem 17) R endpoint relay other)
  let total := mem (pairIndex (frameField pub mem 18) R relay endpoint)
  (front + q + frameField pub mem 5) + (if relay < endpoint then total else 0)

/-- Address calculated at either end of an oriented physical leg. -/
def routedAddress (pub : Arg → ℕ) (mem : ℕ → ℕ) (endpoint relay other q : ℕ) : ℕ :=
  let team := frameField pub mem 0
  physicalBitAddress team (frameField pub mem 1) (frameField pub mem 3) (frameField pub mem 4)
    (if team = endpoint then relay else endpoint) (legPosition pub mem endpoint relay other q)

/-- The table address uses the true triple-prefix and oriented total read from
memory and then the physical layout at the calling end of the link. -/
theorem legAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    legAddress.evalNat pub mem s 48 = routedAddress pub mem (s 32) (s 33) (s 34) (s 35) := by
  by_cases reverse : s 33 < s 32 <;> by_cases localEnd : frameField pub mem 0 = s 32 <;>
    simp (config := { decide := true }) [legAddress, Code.block, readFrameFixed, Code.evalNat,
      physicalAddress_evalNat, pairAddress, tripleAddress, addressOp, routedAddress, legPosition,
      pairIndex, tripleIndex, reverse, localEnd]

/-- The ordinal is assigned cyclically among the `R-2` relays after skipping the
two ends, in increasing order. -/
def endpointRelay (R first other j : ℕ) : ℕ :=
  Routing.skip (max first other) (Routing.skip (min first other) (j % (R-2)))

/-- The endpoint code chooses the scheduled relay and passes the quotient, with
both skipped endpoint numbers interpreted in increasing order. -/
theorem endpointAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    endpointAddress.evalNat pub mem s 48 =
      routedAddress pub mem (frameField pub mem 0)
        (endpointRelay (frameField pub mem 1) (frameField pub mem 0) (s 30) (s 31))
        (s 30) (s 31 / (frameField pub mem 1 - 2)) := by
  by_cases side : frameField pub mem 0 < s 30
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < frameField pub mem 0 <;>
      by_cases second : Routing.skip (frameField pub mem 0) (s 31 % (frameField pub mem 1 - 2)) < s 30 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameFixed, Code.evalNat,
        legAddress_evalNat, skipRegister, addressOp, endpointRelay, min_eq_left side.le, max_eq_right side.le,
        Routing.skip, side, first, second]
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < s 30 <;>
      by_cases second : Routing.skip (s 30) (s 31 % (frameField pub mem 1 - 2)) < frameField pub mem 0 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameFixed, Code.evalNat,
        legAddress_evalNat, skipRegister, addressOp, endpointRelay, min_eq_right (le_of_not_gt side),
        max_eq_left (le_of_not_gt side), Routing.skip, side, first, second]

/-- The numeric endpoint calculation agrees with the order embedding of the
entire allowed relay pool. -/
theorem endpointRelay_eq {R : ℕ} (hR : 2 < R) {u other : Fin R} (h : u ≠ other) (j : ℕ) :
    endpointRelay R u other j = (Routing.relay hR h j).val := (Routing.relay_formula hR h j).symm

/-- The shared offset tables occupy the frame-designated regions and contain the
natural prefix and total of every list. -/
structure AddressTables {R : ℕ} (hR : 2 < R) (width : Fin R → Fin R → ℕ)
    (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Team count as read from frame field one. -/
  teams : frameField pub mem 1 = R
  /-- Row-major triple entries contain the prefix of the opposite endpoint. -/
  front (u v y : Fin R) :
    mem (tripleIndex (frameField pub mem 17) R u v y) = Routing.baseOffset width u v y
  /-- Row-major ordered-pair entries contain the complete oriented leg length. -/
  total (u v : Fin R) : mem (pairIndex (frameField pub mem 18) R u v) = Routing.legLoad hR width u v

/-- The physical position of a scheduled bit is its ordinal in the leg bijection,
following the header and the earlier orientation of the same block. -/
theorem AddressTables.legPosition_eq {R : ℕ} {hR : 2 < R} {width : Fin R → Fin R → ℕ}
    {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : AddressTables hR width pub mem) {u v : Fin R}
    (bit : Routing.Hop hR width u v) :
    legPosition pub mem u v bit.1 (bit.2.val / (R-2)) =
      (Routing.legEquiv hR width u v bit).val + frameField pub mem 5 +
      (if v < u then Routing.legLoad hR width v u else 0) := by
  simp only [legPosition, h.teams, h.front, h.total, Routing.lookup_address]
  rfl

variable {w : ℕ}

/-- A genuine read-only returned path, including the charged ticks, protected
registers and the native accepting execution of the assembled word table. -/
def AddressRun (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (c : Code) (result : ℕ) : Prop :=
  ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ c.slots ∧ (t 48).val = result ∧
    (∀ i : Reg, i.val < 30 → t i = s i) ∧
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es

private theorem addressRun_of_eval {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {c : Code} {result : ℕ}
    (safe : c.safeReadOnly w (readings pub) (readings m) (readings s)) (hc : c.protects 30 = true)
    (value : c.evalNat (readings pub) (readings m) (readings s) 48 = result) :
    AddressRun pub macros m s c result := by
  obtain ⟨es,t,run,cost,agree⟩ := c.runReadOnly pub macros m s safe
  exact ⟨es,t,run,cost,(congrFun agree 48).trans value,
    fun i hi => Fin.ext ((congrFun agree i).trans (c.evalNat_protected _ _ _ hc i hi)),run.execute⟩

/-- Native physical address computation returns the literal–exterior–pin layout address. -/
theorem physicalAddress_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (safe : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let field := frameField (readings pub) (readings m)
    AddressRun pub macros m s physicalAddress
      (physicalBitAddress (field 0) (field 1) (field 3) (field 4) (s 30).val (s 31).val) :=
  addressRun_of_eval safe (by decide) (physicalAddress_evalNat ..)

/-- Native leg address computation uses the two physical schedule tables. -/
theorem legAddress_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (safe : legAddress.safeReadOnly w (readings pub) (readings m) (readings s)) :
    AddressRun pub macros m s legAddress
      (routedAddress (readings pub) (readings m) (s 32).val (s 33).val (s 34).val (s 35).val) :=
  addressRun_of_eval safe (by decide) (legAddress_evalNat ..)

/-- Native endpoint address computation places the demand bit on its round-robin leg. -/
theorem endpointAddress_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (safe : endpointAddress.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let field := frameField (readings pub) (readings m)
    AddressRun pub macros m s endpointAddress
      (routedAddress (readings pub) (readings m) (field 0)
        (endpointRelay (field 1) (field 0) (s 30).val (s 31).val) (s 30).val ((s 31).val / (field 1 - 2))) :=
  addressRun_of_eval safe (by decide) (endpointAddress_evalNat ..)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAAddressFit.lean
section

/-! # Arithmetic fit at the physical routing addresses

These tests refer to the sizes of the public tables and the physical memory
positions, and do not quantify over machine traces.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem readFrameSafe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- Fitting the stride, the frame, and the final physical address suffices for
every intermediate arithmetic operation and the positive link divisor. -/
theorem physicalAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (frameRoom : pub 0 + 4 < 2^w) (teamsPos : 0 < frameField pub mem 1)
    (linkPos : 0 < frameField pub mem 4) (distinct : s 30 ≠ frameField pub mem 0)
    (strideRoom : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2^w)
    (addrRoom : physicalBitAddress (frameField pub mem 0) (frameField pub mem 1) (frameField pub mem 3)
      (frameField pub mem 4) (s 30) (s 31) < 2^w) :
    physicalAddress.safeReadOnly w pub mem s := by
  have nonzero : w ≠ 0 := by rintro rfl; simp at frameRoom
  by_cases side : s 30 < frameField pub mem 0 <;>
    simp (config := { decide := true }) [physicalAddress, Code.block, Code.safeReadOnly, readFrameSafe,
      readFrameFixed, Code.evalNat, addressOp, addressOpFits, side] <;>
    simp only [physicalBitAddress, side, ite_true, ite_false] at addrRoom <;>
    rw [Nat.mul_comm 2, Nat.add_comm (frameField pub mem 3 * 2)] at strideRoom addrRoom <;>
    omega

/-- Physical word-space assumptions for a single two-hop table lookup. -/
structure LegRoom (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (u v y q : ℕ) : Prop where
  /-- The frame contains the ordered-leg total directory field. -/
  frame : pub 0 + 18 < 2^w
  /-- At least one team. -/
  teamsPos : 0 < frameField pub mem 1
  /-- Positive processor exterior width. -/
  linkPos : 0 < frameField pub mem 4
  /-- The partner computed for this call differs from the local team. -/
  distinct : (if frameField pub mem 0 = u then v else u) ≠ frameField pub mem 0
  /-- The two literal-width fields and all exterior fields fit in one word. -/
  stride : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2^w
  /-- Address of the accessed prefix table entry. -/
  triple : tripleIndex (frameField pub mem 17) (frameField pub mem 1) u v y < 2^w
  /-- Address of the accessed reverse total if this is the reverse orientation. -/
  pair : v < u → pairIndex (frameField pub mem 18) (frameField pub mem 1) v u < 2^w
  /-- The bit offset including broadcast, direction and preceding partners. -/
  position : legPosition pub mem u v y q < 2^w
  /-- The final word address in actual processor initialization memory. -/
  address : routedAddress pub mem u v y q < 2^w

/-- Physical array space, the fitted block position and fitted final address give
all no-wrap and division checks in the compiled leg address program. -/
theorem legAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (room : LegRoom w pub mem (s 32) (s 33) (s 34) (s 35)) :
    legAddress.safeReadOnly w pub mem s := by
  obtain ⟨frame,teamsPos,linkPos,distinct,stride,triple,pair,position,address⟩ := room
  have mulBound : s 32 * frameField pub mem 1 + s 33 ≤
      (s 32 * frameField pub mem 1 + s 33) * frameField pub mem 1 :=
    Nat.le_mul_of_pos_right _ teamsPos
  by_cases reverse : s 33 < s 32 <;> by_cases localEnd : frameField pub mem 0 = s 32 <;>
    simp (config := { decide := true }) [legAddress, Code.block, readFrameSafe, readFrameFixed,
      Code.safeReadOnly, Code.evalNat, pairAddress, tripleAddress, addressOpFits, addressOp, reverse, localEnd] <;>
    simp only [tripleIndex, pairIndex, legPosition, routedAddress, reverse, localEnd, ite_true, ite_false,
      add_zero, true_implies, false_implies] at distinct triple pair position address
  all_goals repeat' first | apply physicalAddress_safe | apply And.intro
  all_goals first | assumption | omega | (simp (config := { decide := true }); first | assumption | rwa [localEnd])

/-- The positive relay period and fitted team count keep the quotient and both
ordinal skips in range. The selected leg then satisfies its own space checks. -/
theorem endpointAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (teams : 2 < frameField pub mem 1) (fits : frameField pub mem 1 < 2^w)
    (room : LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) (s 30) (s 31)) (s 30)
      (s 31 / (frameField pub mem 1 - 2))) :
    endpointAddress.safeReadOnly w pub mem s := by
  have frame := room.frame
  have nonzero : w ≠ 0 := by rintro rfl; simp at frame
  have modBound := Nat.mod_lt (s 31) (by omega : 0 < frameField pub mem 1 - 2)
  by_cases side : frameField pub mem 0 < s 30
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < frameField pub mem 0 <;>
      by_cases second : Routing.skip (frameField pub mem 0) (s 31 % (frameField pub mem 1 - 2)) < s 30 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameSafe, readFrameFixed,
        Code.evalNat, Code.safeReadOnly, skipRegister, addressOp, addressOpFits, side, first, second] <;>
      simp only [endpointRelay, min_eq_left side.le, max_eq_right side.le, Routing.skip, first, second,
        ite_true, ite_false] at room
    all_goals repeat' first | apply legAddress_safe | apply And.intro
    all_goals first | omega | simpa (config := { decide := true }) using room
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < s 30 <;>
      by_cases second : Routing.skip (s 30) (s 31 % (frameField pub mem 1 - 2)) < frameField pub mem 0 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameSafe, readFrameFixed,
        Code.evalNat, Code.safeReadOnly, skipRegister, addressOp, addressOpFits, side, first, second] <;>
      simp only [endpointRelay, min_eq_right (le_of_not_gt side), max_eq_left (le_of_not_gt side), Routing.skip,
        first, second, ite_true, ite_false] at room
    all_goals repeat' first | apply legAddress_safe | apply And.intro
    all_goals first | omega | simpa (config := { decide := true }) using room

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATable.lean
section

/-!
# The sparse physical scheduling program

Each transmission record is a seven-word interval. A first pass stores its
starting ordinal and accumulates a width for its unordered endpoint pair.
Three nested team loops tabulate all prefix offsets from lengths alone. The
code never visits individual wire bits while constructing the schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Reject when an unsigned loop counter is outside its declared interval. -/
def requireLt (x bound : Reg) : Code := .ifLt x bound .nop .reject

/-- Reject when the two unsigned operands differ. -/
def requireEq (x y : Reg) : Code := .ifEq x y .nop .reject

/-- Set register `out` to the lower of two team numbers, and `high` to the higher. -/
def orderPair (x y out high : Reg) : Code :=
  .ifLt x y (.block [.copy out x, .copy high y]) (.block [.copy out y, .copy high x])

/-- Common constants, sizes and the four writable tables for public scheduling. -/
def tableSetup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2, .constant 12 7,
  readFrame 3 62 63 1, requireLt 2 3, .binary .mul 4 3 3, .binary .sub 5 3 2,
  readFrame 6 62 63 12, readFrame 7 62 63 13, readFrame 8 62 63 16,
  readFrame 9 62 63 17, readFrame 10 62 63 18, readFrame 11 62 63 20]

/-- Clear one word per unordered-pair table address, including the unused
lower triangle. -/
def clearPairWidths : Code := .block [
  .copy 13 0, .whileLt 13 4 (.block [.binary .add 14 8 13, .store 14 0, .binary .add 13 13 1])]

/-- Process one public interval, saving the prior pair width as its first
ordinal. A co-located interval needs no paired transmission positions. -/
def tabulateInterval : Code := .block [
  .binary .mul 14 13 12, .binary .add 14 14 6, .load 15 14, requireLt 15 2,
  .binary .add 14 14 1, .load 16 14, requireLt 16 3,
  .binary .add 14 14 1, .load 17 14, requireLt 17 3,
  .binary .add 14 14 1, .load 18 14, .binary .add 29 11 13,
  .ifEq 16 17 (.store 29 0) (.block [
    orderPair 16 17 26 27, pairAddress 19 26 27 3 8, .load 20 19, .store 29 20,
    .binary .add 28 20 18, .ifLt 28 20 .reject .nop, .store 19 28]),
  .binary .add 13 13 1]

/-- Prefix the lists in record order, retaining their whole widths as word
descriptors instead of expanding their contents. -/
def intervalPass : Code := .block [.copy 13 0, .whileLt 13 7 tabulateInterval]

/-- Evaluate the arithmetic length formula for one partner. Registers 21,
22, 23 name the endpoint, relay and partner; register 28 receives the length.
Register 5 stores the strictly positive period `R−2`. -/
def scheduledLengthWord : Code := .block [
  .copy 28 0, .ifEq 21 22 .nop (.ifEq 21 23 .nop (.ifEq 22 23 .nop (.block [
    orderPair 21 23 26 27, pairAddress 19 26 27 3 8, .load 18 19,
    .copy 29 22, .ifLt 26 22 (.binary .sub 29 29 1) .nop,
    .ifLt 27 22 (.binary .sub 29 29 1) .nop,
    .ifLt 29 18 (.block [.binary .sub 28 18 1, .binary .sub 28 28 29,
      .binary .div 28 28 5, .binary .add 28 28 1]) .nop])))]

/-- Store one prefix and update the running count by quotient arithmetic. -/
def tabulatePartner : Code := .block [
  tripleAddress 24 21 22 23 3 9, .store 24 20, scheduledLengthWord,
  .binary .add 29 20 28, .ifLt 29 20 .reject .nop, .copy 20 29, .binary .add 23 23 1]

/-- Tabulate all prefix offsets for one oriented physical block, then store
its total width so that the reverse use can be placed after it. -/
def tabulateLeg : Code := .block [
  .copy 20 0, .copy 23 0, .whileLt 23 3 tabulatePartner,
  pairAddress 25 21 22 3 10, .store 25 20, .binary .add 22 22 1]

/-- The whole public cubic table; all traversal counters are held in the
fixed register bank and the only large objects are addressable arrays. -/
def offsetPass : Code := .block [
  .copy 21 0, .whileLt 21 3 (.block [
    .copy 22 0, .whileLt 22 3 tabulateLeg, .binary .add 21 21 1])]

/-- Compute the actual public schedule from interval descriptors, using the
two possible orientations of each physical block. -/
def scheduleTable : Code := .block [tableSetup, clearPairWidths, intervalPass, offsetPass]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAHeader.lean
section

/-!
# Reading the common branch and checking physical relay bits

Each team checks its incident prefix words, each occupied relay position,
and every padding bit directly in its own input segment. The reference
partner is team zero except at team zero, which uses team one. The canonical
unit branch is encoded by zero and the evaluation branch by one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Load the common physical sizes and verify the positive divisor, available
reference partner, and nonempty prefix. -/
def headerSetup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 14 2,
  readFrame 2 62 63 0, readFrame 3 62 63 1, readFrame 4 62 63 4,
  readFrame 5 62 63 2, readFrame 6 62 63 5, readFrame 9 62 63 25,
  requireLt 14 3, requireLt 2 3, requireLt 0 4, requireLt 0 5, requireLt 0 6,
  .binary .mul 7 4 5, .ifLt 7 6 .reject .nop,
  .ifEq 2 0 (.copy 8 1) (.copy 8 0)]

/-- Read one physical block word using the partner and flat position registers. -/
def readPhysical (partner position dst : Reg) : Code :=
  .block [.copy 30 partner, .copy 31 position, physicalAddress, .load dst 48]

/-- Range-check and save a reference bit, then increment the bit cursor. -/
def saveHeaderBit : Code := .block [
  requireLt 12 14, .binary .add 13 9 10, .store 13 12, .binary .add 10 10 1]

/-- One iteration copying the common header, including its bit-range check. -/
def copyHeaderBit : Code := .seq (readPhysical 8 10 12) saveHeaderBit
/-- Copy the reference block's common header bit by bit into contiguous memory.
The live word is checked to encode a bit at every position. -/
def copyHeader : Code := .block [
  .copy 10 0, .whileLt 10 6 copyHeaderBit]

/-- Load the reference copy, compare the two bits, and advance the cursor. -/
def compareSavedBit : Code := .block [
  .binary .add 13 9 10, .load 15 13, requireEq 12 15, .binary .add 10 10 1]

/-- One equality test against a previously stored reference bit. -/
def compareHeaderBit : Code := .seq (readPhysical 11 10 12) compareSavedBit
/-- Process a complete incident prefix, skipping the absent self block. -/
def compareHeaderPartner : Code := .block [
  .ifEq 11 2 .nop (.block [.copy 10 0, .whileLt 10 6 compareHeaderBit]),
  .binary .add 11 11 1]

/-- Compare every other incident prefix against the reference copy. A
disagreement rejects before any evaluation instruction runs. -/
def compareHeaders : Code := .block [
  .copy 11 0, .whileLt 11 3 compareHeaderPartner]

/-- Obtain one common header before branching. -/
def readBroadcast : Code := .block [headerSetup, copyHeader, compareHeaders]

/-- Check all positions of the team's physical input blocks against zero on
the unit branch. There are no branch guesses or private macro calls. -/
def unitLinks : Code := .block [
  headerSetup, .copy 11 0, .whileLt 11 3 (.block [
    .ifEq 11 2 .nop (.block [.copy 10 0, .whileLt 10 7 (.block [
      .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0, .binary .add 10 10 1])]),
    .binary .add 11 11 1])]

/-- At a relay, compare the endpoint legs using their two actual addresses,
one check per occupied local quotient. Registers 21 and 23 are the endpoints,
22 is the current team (relay), and 28 is the count for this ordered list. -/
def compareRelayPositions : Code := .block [
  .copy 16 0, .whileLt 16 28 (.block [
    .copy 32 21, .copy 33 22, .copy 34 23, .copy 35 16, legAddress, .load 17 48,
    .copy 32 23, .copy 33 22, .copy 34 21, .copy 35 16, legAddress, .load 14 48,
    requireEq 17 14, requireLt 17 2, .binary .add 16 16 1])]

/-- Scan the sparse endpoint-pair table and expand only local relay positions.
A pair in which this team is an endpoint has scheduled length zero. -/
def checkRelays : Code := .block [
  tableSetup, readFrame 22 62 63 0, .copy 21 0,
  .whileLt 21 3 (.block [
    .binary .add 23 21 1, .whileLt 23 3 (.block [
      scheduledLengthWord, compareRelayPositions, .binary .add 23 23 1]),
    .binary .add 21 21 1])]

/-- Validate the sum of the header and both direction widths, then check all
unused physical positions to the end of each incident block. -/
def checkPadding : Code := .block [
  headerSetup, readFrame 19 62 63 18, .copy 11 0, .whileLt 11 3 (.block [
    .ifEq 11 2 .nop (.block [
      pairAddress 13 2 11 3 19, .load 16 13, pairAddress 13 11 2 3 19, .load 17 13,
      .binary .add 10 6 16, .ifLt 10 6 .reject .nop,
      .binary .add 18 10 17, .ifLt 18 10 .reject .nop, .copy 10 18, .ifLt 7 10 .reject .nop,
      .whileLt 10 7 (.block [
        .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0,
        .binary .add 10 10 1])]),
    .binary .add 11 11 1])]

namespace CellDispatch

/-- Load the team number and the base and length of the cell directory. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 3, readFrame 3 62 63 0,
  readFrame 4 62 63 14, readFrame 5 62 63 15, .copy 6 0]

/-- Compute the next row address and read its owner. -/
def readOwner : Code := .block [.binary .mul 7 6 2, .binary .add 7 7 4, .load 8 7]

/-- Read the base and the length of the argument interval. -/
def readArgs : Code := .block [.binary .add 7 7 1, .load 9 7, .binary .add 7 7 1, .load 10 7]

/-- Advance one directory row. -/
def increment : Code := .binary .add 6 6 1

/-- Conditional private call for the row followed by the common cursor advance. -/
def body : Code := .seq readOwner (.seq
  (.ifEq 3 8 (.seq readArgs (.call 0 9 10)) .nop) increment)

end CellDispatch

/-- Visit the word-level public cell-call directory. Each row is (owner,
argument address, argument length), and only its assigned owner calls
private routine zero on that contiguous word interval. -/
def callOwnedCells : Code := .seq CellDispatch.setup (.whileLt 6 5 CellDispatch.body)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPins.lean
section

/-!
# Preparing the live and substituted indices in §11

Frame fields 21 and 22 locate the substituted bit array and the live-column copy.
Field 23 gives the index width and field 24 locates the selected nonzero residue
coordinate. The second literal-sized field of each processor follows all its exterior
bits. The program never writes to these physical inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Address of bit `x` in the actual secondary pin fields, flattened in processor order. -/
def livePinAddress (teams literal link x : ℕ) : ℕ :=
  (x/literal)*(2*literal+(teams-1)*link) + (literal+(teams-1)*link) + x%literal

/-- Register initialization shared by the two branches. Registers 3, 4 and 5 contain
the literal width, the processor stride and the extra-field offset. Registers 6, 7
and 8 hold the flat cursor, its full limit, and the real index width. -/
def pinSetup : Code := .block [
  readFrame 0 62 63 0, .constant 1 1, .constant 2 0,
  readFrame 3 62 63 3, readFrame 17 62 63 1, readFrame 18 62 63 4,
  .binary .sub 17 17 1, .binary .mul 17 17 18,
  .binary .add 5 3 17, .binary .add 4 5 3,
  .copy 6 2, readFrame 7 62 63 2, .binary .mul 7 7 3,
  readFrame 8 62 63 23, readFrame 9 62 63 21, readFrame 10 62 63 22, readFrame 11 62 63 24]

/-- Read the live bit from the second field of its processor. -/
def fetchLivePin : Code := .block [
  .binary .div 12 6 3, .binary .mul 12 12 4, .binary .add 12 12 5,
  .binary .mod 13 6 3, .binary .add 12 12 13, .load 14 12]

/-- Copy a real live bit to H, then choose the independently substituted bit for I. -/
def chooseRealPin : Code := .block [
  fetchLivePin, .binary .add 16 10 6, .store 16 14,
  .choose (.copy 15 1) (.copy 15 2)]

/-- The loop writes each substituted position once. Only team zero may choose a bit,
and it does so only before the index width. -/
def preparePinStep : Code := .block [
  .ifEq 0 2 (.ifLt 6 8 chooseRealPin (.copy 15 2)) (.copy 15 2),
  .binary .add 16 9 6, .store 16 15, .binary .add 6 6 1]

/-- The evaluation branch's preparation of the entire substituted pin array. -/
def preparePins : Code := .seq pinSetup (.whileLt 6 7 preparePinStep)

/-- Compare one physical input bit with the corresponding bit of the advised H*. -/
def identityPinStep : Code := .block [
  fetchLivePin, .binary .add 16 11 6, .load 15 16, requireEq 14 15, .binary .add 6 6 1]

/-- Unit-branch check after `unitLinks`. The other teams skip the index comparison.
The team holding the index checks H=H* directly against the true input, without guesses. -/
def checkIdentityPins : Code := .seq pinSetup
  (.ifEq 0 2 (.whileLt 6 8 identityPinStep) .nop)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPinsLayout.lean
section

/-! # The public layout and register invariant for §11's secondary pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Physical dimensions and addresses used in the pin loops. -/
structure Layout where
  /-- Calling team number. -/
  team : ℕ
  /-- Number of teams in the layout. -/
  teams : ℕ
  /-- Number of processors per team. -/
  processors : ℕ
  /-- Bit width of a literal field. -/
  literal : ℕ
  /-- Bit width of a link field. -/
  link : ℕ
  /-- Number of genuine index bits. -/
  width : ℕ
  /-- Base of the substituted array. -/
  ibase : ℕ
  /-- Base of the copied live index. -/
  hbase : ℕ
  /-- Base of the public reference index. -/
  starbase : ℕ

/-- Distance to the second literal field within a processor. -/
def Layout.offset (L : Layout) : ℕ := L.literal + (L.teams - 1) * L.link

/-- Physical distance between successive processors. -/
def Layout.stride (L : Layout) : ℕ := L.offset + L.literal

/-- Total number of flat secondary pin positions. -/
def Layout.count (L : Layout) : ℕ := L.processors * L.literal

/-- Positions at which an independent substitution bit is chosen. -/
def Layout.active (L : Layout) (x : ℕ) : Prop := L.team = 0 ∧ x < L.width

/-- The ordinary public frame fields read by the initialization code. -/
structure Frame (L : Layout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Field zero holds the caller's team number. -/
  team : frameField pub mem 0 = L.team
  /-- Field one holds the number of teams. -/
  teams : frameField pub mem 1 = L.teams
  /-- Field two holds the processor count. -/
  processors : frameField pub mem 2 = L.processors
  /-- Field three holds the literal width. -/
  literal : frameField pub mem 3 = L.literal
  /-- Field four holds the link width. -/
  link : frameField pub mem 4 = L.link
  /-- Field 21 holds the substitution array base. -/
  ibase : frameField pub mem 21 = L.ibase
  /-- Field 22 holds the live-copy base. -/
  hbase : frameField pub mem 22 = L.hbase
  /-- Field 23 holds the true index width. -/
  width : frameField pub mem 23 = L.width
  /-- Field 24 holds the reference index base. -/
  starbase : frameField pub mem 24 = L.starbase

/-- Numeric values of the persistent registers at flat position `x`. -/
structure Ready {w : ℕ} (L : Layout) (x : ℕ) (s : Bank w) : Prop where
  /-- Caller team in register zero. -/
  team : readings s 0 = L.team
  /-- Literal one in register one. -/
  one : readings s 1 = 1
  /-- Literal zero in register two. -/
  zero : readings s 2 = 0
  /-- Literal width in register three. -/
  literal : readings s 3 = L.literal
  /-- Processor stride in register four. -/
  stride : readings s 4 = L.stride
  /-- Second-field offset in register five. -/
  offset : readings s 5 = L.offset
  /-- Current flat cursor in register six. -/
  cursor : readings s 6 = x
  /-- Total flat position count in register seven. -/
  count : readings s 7 = L.count
  /-- Genuine index width in register eight. -/
  width : readings s 8 = L.width
  /-- Substituted-array base in register nine. -/
  ibase : readings s 9 = L.ibase
  /-- Live-copy base in register ten. -/
  hbase : readings s 10 = L.hbase
  /-- Public reference base in register eleven. -/
  starbase : readings s 11 = L.starbase

/-- Preservation of the twelve persistent registers preserves the invariant. -/
theorem Ready.congr {w : ℕ} {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (agree : ∀ i : Reg, i.val < 12 → readings t i = readings s i) : Ready L x t :=
  ⟨(agree 0 (by decide)).trans h.team, (agree 1 (by decide)).trans h.one,
   (agree 2 (by decide)).trans h.zero, (agree 3 (by decide)).trans h.literal,
   (agree 4 (by decide)).trans h.stride, (agree 5 (by decide)).trans h.offset,
   (agree 6 (by decide)).trans h.cursor, (agree 7 (by decide)).trans h.count,
   (agree 8 (by decide)).trans h.width, (agree 9 (by decide)).trans h.ibase,
   (agree 10 (by decide)).trans h.hbase, (agree 11 (by decide)).trans h.starbase⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISABroadcastModel.lean
section

/-!
# Fitted data for the common-prefix reader

All fields below are read from the actual initialized scratch frame. The
processor input comes before that frame; the header copy comes after it.
Consequently copying even the last prefix bit preserves both the frame and
the original physical slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Seven natural parameters consumed by the finite common-prefix reader. -/
structure BroadcastFrame where
  /-- Number of the team running the evaluator. -/
  team : ℕ
  /-- Total number of teams. -/
  teams : ℕ
  /-- Processor count per team. -/
  processors : ℕ
  /-- Length of each literal and each extra pin field. -/
  literal : ℕ
  /-- Exterior field width per processor and other team. -/
  link : ℕ
  /-- Number of common prefix bits per unordered physical block. -/
  header : ℕ
  /-- Address of the private copy of the common header. -/
  dst : ℕ

/-- Number of input words belonging to one processor. -/
def BroadcastFrame.stride (f : BroadcastFrame) : ℕ := 2*f.literal + (f.teams-1)*f.link

/-- Capacity of one whole physical link block. -/
def BroadcastFrame.capacity (f : BroadcastFrame) : ℕ := f.link*f.processors

/-- Public reference partner for this team. -/
def BroadcastFrame.partner (f : BroadcastFrame) : ℕ := if f.team = 0 then 1 else 0

/-- The seven fields have the declared values in the addressed memory image. -/
def BroadcastFrame.At (f : BroadcastFrame) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 0 = f.team ∧ frameField pub mem 1 = f.teams ∧
  frameField pub mem 2 = f.processors ∧ frameField pub mem 3 = f.literal ∧
  frameField pub mem 4 = f.link ∧ frameField pub mem 5 = f.header ∧ frameField pub mem 25 = f.dst

/-- Numeric word, input, and allocation bounds used at startup. -/
structure BroadcastFrame.Fits (f : BroadcastFrame) (w frameBase : ℕ) : Prop where
  /-- The relay pool is nonempty. -/
  three : 2 < f.teams
  /-- The caller is a live team. -/
  own : f.team < f.teams
  /-- At least one physical processor. -/
  procs : 0 < f.processors
  /-- Positive exterior link width. -/
  width : 0 < f.link
  /-- A branch bit occurs in the common prefix. -/
  branch : 0 < f.header
  /-- The entire common prefix occurs in every block. -/
  cap : f.header ≤ f.capacity
  /-- The packed frame follows all processor input words. -/
  input : f.processors*f.stride ≤ frameBase
  /-- The broadcast copy does not overlap the frame. -/
  frame : frameBase+31 ≤ f.dst
  /-- All addresses, including the end sentinel, fit at the physical word width. -/
  out : f.dst+f.header < 2^w

/-- Registers initialized by `headerSetup` and retained throughout the scan. -/
def BroadcastFrame.Stable (f : BroadcastFrame) (s : Reg → ℕ) : Prop :=
  s 0 = 0 ∧ s 1 = 1 ∧ s 2 = f.team ∧ s 3 = f.teams ∧ s 4 = f.link ∧
  s 5 = f.processors ∧ s 6 = f.header ∧ s 7 = f.capacity ∧ s 8 = f.partner ∧
  s 9 = f.dst ∧ s 14 = 2

/-- Flat physical input address in this team's processor segment. -/
def BroadcastFrame.addr (f : BroadcastFrame) (partner bit : ℕ) : ℕ :=
  physicalBitAddress f.team f.teams f.literal f.link partner bit

/-- The reference partner differs from the caller and is a real team. -/
theorem BroadcastFrame.partner_spec (f : BroadcastFrame) (h : 2 < f.teams) :
    f.partner ≠ f.team ∧ f.partner < f.teams := by
  unfold partner
  split <;> omega

/-- Every allocated physical block bit precedes the scratch frame. -/
theorem BroadcastFrame.addr_lt_input (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    {v j : ℕ} (hv : v < f.teams) (hd : v ≠ f.team) (hj : j < f.capacity) :
    f.addr v j < f.processors*f.stride := by
  have hj' : j < f.processors * f.link := by simpa only [capacity, Nat.mul_comm] using hj
  obtain ⟨hdiv,_,hu⟩ := physicalBitAddress_bounds fit.own hv hd fit.width hj'
  have hh := Nat.mul_le_mul_right f.stride (Nat.succ_le_of_lt hdiv)
  rw [Nat.succ_mul] at hh
  change physicalBitAddress f.team f.teams f.literal f.link v j < _
  change _ < j/f.link*f.stride + f.literal + (f.teams-1)*f.link at hu
  have hls : f.literal + (f.teams-1)*f.link ≤ f.stride := by dsimp [stride]; omega
  omega

private theorem readFrameSafeFixed {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0+f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- The fixed header setup computes the capacity and the reference partner on
the true shared memory and satisfies all guards. -/
theorem headerSetup_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    ∃ es t, Runs pub macros headerSetup s m es t m ∧ traceCost es ≤ headerSetup.slots ∧
      f.Stable (readings t) := by
  obtain ⟨h0,h1,h2,_,h4,h5,h25⟩ := image
  have hframe : (pub 0).val+25 < 2^w := by have := fit.frame; have := fit.out; omega
  have hframe' : readings pub 0+25 < 2^w := hframe
  have hpair : f.link ≤ f.stride := by
    have h := Nat.le_mul_of_pos_left f.link (by have := fit.three; omega : 0 < f.teams-1)
    exact h.trans (Nat.le_add_left ..)
  have hcap : f.link*f.processors < 2^w := by
    calc
      _ = f.processors*f.link := Nat.mul_comm ..
      _ ≤ f.processors*f.stride := Nat.mul_le_mul_left _ hpair
      _ ≤ (pub 0).val := fit.input
      _ < 2^w := by omega
  have hraw := fit.cap
  change f.header ≤ f.link*f.processors at hraw
  have hteamPos : 0 < f.teams := by have := fit.three; omega
  have hw : w ≠ 0 := by rintro rfl; simp at hframe
  have hs : headerSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    by_cases ht : f.team = 0 <;>
      simp (config := {decide := true}) [headerSetup, Code.block, Code.safeReadOnly, Code.evalNat,
        readFrameSafeFixed, readFrameFixed, requireLt, addressOpFits, addressOp, h0,h1,h2,h4,h5,h25,
        ht, fit.three, fit.own, hteamPos, fit.procs, fit.width, fit.branch, not_lt.mpr hraw, hcap, hw] <;> omega
  obtain ⟨es,t,run,cost,hr⟩ := headerSetup.runReadOnly pub macros m s hs
  refine ⟨es,t,run,cost,?_⟩
  rw [hr]
  by_cases ht : f.team = 0 <;>
    simp (config := {decide := true}) [headerSetup, Code.block, Code.evalNat, readFrameFixed, requireLt,
      addressOp, BroadcastFrame.Stable, BroadcastFrame.capacity, BroadcastFrame.partner, h0,h1,h2,h4,h5,
      h25, ht, fit.three, fit.own, fit.procs, fit.width, fit.branch, not_lt.mpr hraw]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACallModel.lean
section

/-!
# Cell-call directory and signed call records

Three words describe each cell. Only its owner reads the argument address and length
and supplies the contiguous argument to private routine zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

/-- The team number and bounds of the directory scan. -/
structure Frame where
  /-- Number identifying the current team. -/
  team : ℕ
  /-- First word of the three-word directory. -/
  base : ℕ
  /-- Number of directory rows. -/
  count : ℕ

/-- The three fields come from the live shared memory named by public operand zero. -/
def Frame.ofMemory {w : ℕ} (pub : Arg → Word w) (m : Memory w) : Frame :=
  ⟨(m (pub 0).val).val, (m ((pub 0).val + 14)).val, (m ((pub 0).val + 15)).val⟩

/-- The register invariant at row boundaries. -/
def Frame.Ready {w : ℕ} (f : Frame) (i : ℕ) (s : Bank w) : Prop :=
  (s 0).val = 0 ∧ (s 1).val = 1 ∧ (s 2).val = 3 ∧ (s 3).val = f.team ∧
    (s 4).val = f.base ∧ (s 5).val = f.count ∧ (s 6).val = i

/-- Address of the owner column of the indexed row. -/
def Frame.address (f : Frame) (i : ℕ) := i * 3 + f.base

/-- Chronological record of a genuine read from a directory word. -/
def loadEvent {w : ℕ} (m : Memory w) (a : ℕ) : TeamRAM.Event w :=
  ⟨.ordinary (some (a, none)), [m a], [], .plus⟩

/-- The fixed sixteen-instruction setup visits the three frame words in order. -/
def setupTrace {w : ℕ} (pub : Arg → Word w) (m : Memory w) : List (TeamRAM.Event w) :=
  [tick w, tick w, tick w, tick w, tick w, tick w, loadEvent m (pub 0).val,
   tick w, tick w, tick w, loadEvent m ((pub 0).val + 14),
   tick w, tick w, tick w, loadEvent m ((pub 0).val + 15), tick w]

/-- The two argument columns of row `i` determine the precise burst that is charged. -/
def Frame.burst {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ) : TeamTranscript.Action (Word w) :=
  .burst (m (f.address i + 1)).val (m (f.address i + 2)).val

/-- A private path carries its complete choice string and its integer sign. -/
abbrev Outcome := List Bool × TeamRAM.Sign

/-- The native event carries the actual arguments as well as the choice string and sign. -/
def Frame.callEvent {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ) (o : Outcome) : TeamRAM.Event w :=
  ⟨f.burst m i, TeamRAM.previous m (f.burst m i), o.1, o.2⟩

/-- The row has either its owner's exact private path or the unique skipped outcome. -/
def Frame.Valid {w : ℕ} (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8)
    (i : ℕ) (result : Option Outcome) : Prop :=
  if (m (f.address i)).val = f.team then
    ∃ o, result = some o ∧ (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w ∧
      macros 0 (TeamRAM.previous m (f.burst m i)) o.1 = some o.2
  else result = none

/-- The exact directory history of one loop iteration, including its true guard. -/
def Frame.rowTrace {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ)
    (result : Option Outcome) : List (TeamRAM.Event w) :=
  [tick w, tick w, tick w, loadEvent m (f.address i), tick w] ++
    (match result with
    | none => [tick w]
    | some o => [tick w, loadEvent m (f.address i + 1), tick w, loadEvent m (f.address i + 2),
        f.callEvent m i o]) ++ [tick w]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

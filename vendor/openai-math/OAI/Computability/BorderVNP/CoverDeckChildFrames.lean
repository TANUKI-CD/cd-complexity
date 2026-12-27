-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BinPacking.CookLevin.BoundedExecution
import OAI.Computability.FiniteCompiler.Machines
import OAI.Computability.RationalHitting.Feasibility
import OAI.Computability.BinPacking.CookLevin.MachineCircuit
import OAI.Computability.VPVNP.VerifierMachineSelector
import OAI.Computability.BorderVNP.CoverMotionProgram
import OAI.Computability.BorderVNP.PackedInitialLayout
import OAI.Computability.BorderVNP.PackedHistogramWords

-- OAI/Computability/BorderVNP/StackFrameMachine.lean
section

/-!
# Finite-control execution of a binary stack program

The support computed from the syntax contains every reachable continuation,
including those reached by returning to a loop. Restricting labels to this
support preserves each transition and hence the exact execution time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open Turing RationalHitting.StackLanguage RationalHitting.TMTime
open BinPackingGames.Foundations.Complexity.CookLevin
open FiniteAlgebraicEnvelopes.MachineRealization

variable {K : Type} [DecidableEq K] [Fintype K]

/-- Finite binary-stack machine obtained by restricting the control of a program
to its syntactic support. Input and output registers may coincide. -/
abbrev finiteMachine (p : Program K) (ki ko : K) : FinTM2 where
  K := K
  k₀ := ki
  k₁ := ko
  Γ := fun _ => Bool
  Λ := ↥(support p)
  main := ⟨none, (machine_supported p).1⟩
  σ := Option Bool
  initialState := none
  m := FiniteTM2.machine (machine p) (support p) (machine_supported p)

private theorem absorbing_of_exec {A : Type*} (step : A → Option A)
    (n : ℕ) {a b : A} (he : exec step n a = some b) :
    (BoundedExecution.absorbingNext step)^[n] a = b := by
  induction n generalizing a with
  | zero => exact Option.some.inj he
  | succ n ih =>
    cases hs : step a with
    | none => simp [exec, hs] at he
    | some c =>
      rw [Function.iterate_succ_apply, BoundedExecution.absorbingNext_of_some step hs]
      exact ih (by simpa [exec, hs] using he)

private theorem embed_sticky (p : Program K) (ki ko : K) :
    Function.Semiconj (FiniteTM2.embedCfg (support p))
      (BoundedExecution.stickyNext (finiteMachine p ki ko))
      (BoundedExecution.absorbingNext (TM2.step (machine p))) := by
  intro c
  let f := FiniteTM2.embedCfg (Γ := fun _ : K => Bool) (σ := Option Bool) (support p)
  let step := TM2.step (FiniteTM2.machine (machine p) (support p) (machine_supported p))
  have hs : (step c).map f = TM2.step (machine p) (f c) :=
    FiniteTM2.embed_step (machine p) (support p) (machine_supported p) c
  change f ((step c).getD c) = (TM2.step (machine p) (f c)).getD (f c)
  rw [← hs]
  cases step c <;> rfl

/-- After a successful stack evaluation, the finite machine halts with exactly
the prescribed output and stays there at any later clock horizon. There are two
additional steps, for entry and halt. -/
theorem run_of_eval (p : Program K) (ki ko : K) {w y : List Bool} {t T : ℕ}
    (h : Eval p (single ki w) (single ko y) t) (ht : t ≤ T) :
    BoundedExecution.run (finiteMachine p ki ko) w (T+2) = haltList (finiteMachine p ki ko) y := by
  let tm := finiteMachine p ki ko
  let embed := FiniteTM2.embedCfg (Γ := fun _ : K => Bool) (σ := Option Bool) (support p)
  have hi : embed (initList tm w) = ⟨some none, none, single ki w⟩ := by
    apply congrArg (TM2.Cfg.mk _ _)
    funext k
    by_cases hk : k = ki
    · subst k; simp [initList, tm, finiteMachine, single]
    · simp [initList, tm, finiteMachine, single, hk]
  have ho : embed (haltList tm y) = ⟨none, none, single ko y⟩ := by
    apply congrArg (TM2.Cfg.mk _ _)
    funext k
    by_cases hk : k = ko
    · subst k; simp [haltList, tm, finiteMachine, single]
    · simp [haltList, tm, finiteMachine, single, hk]
  apply FiniteTM2.embedCfg_injective (support p)
  let raw := BoundedExecution.absorbingNext (TM2.step (machine p))
  change embed ((BoundedExecution.stickyNext tm)^[T+2] (initList tm w)) = embed (haltList tm y)
  calc
    _ = raw^[T+2] (embed (initList tm w)) :=
      (embed_sticky p ki ko).iterate_right (T+2) (initList tm w)
    _ = raw^[T+2] ⟨some none, none, single ki w⟩ := congrArg raw^[T+2] hi
    _ = ⟨none, none, single ko y⟩ := by
      have hs : raw^[t+2] ⟨some none, none, single ki w⟩ = ⟨none, none, single ko y⟩ :=
        absorbing_of_exec _ _ (complete_run h)
      rw [show T+2 = (T-t)+(t+2) by omega, Function.iterate_add_apply, hs]
      exact Function.iterate_fixed (BoundedExecution.absorbingNext_of_none _ rfl) _
    _ = embed (haltList tm y) := ho.symm

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/StackBooleanFrame.lean
section

/-!
# Shared Boolean frames for deterministic binary stack computations

A finite stack program is restricted to its actual finite control support.
Each clock tick appends one layer of the checked Cook–Levin Boolean
expressions. A completed execution sticks at its output, so the same frame
works for every word of bounded length and every running time below the
chosen horizon.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting.StackLanguage Turing
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity
open CookLevin CookLevin.StatementCircuit

/-- Three wires per slot distinguish an absent bit, false, and true. -/
abbrev Slots (W : ℕ) := Fin W × Option Bool

/-- The one-hot, zero-extended encoding of a variable-length stack word. -/
def padded (W : ℕ) (w : List Bool) (i : Slots W) : Bool := decide (w[i.1.val]? = i.2)

variable {K : Type} [DecidableEq K] [Fintype K]

private abbrev Bits (p : Program K) (S : ℕ) :=
  ConfigBit (fun _ : K => Bool) ↥(support p) (Option Bool) S

private def initialExpr (p : Program K) (ki ko : K) (W S : ℕ) : Bits p S → StatementCircuit.Expr (Slots W)
  | .inl l => .const (decide (some (finiteMachine p ki ko).main = l))
  | .inr (.inl v) => .const (decide ((none : Option Bool) = v))
  | .inr (.inr ⟨k,j,b⟩) =>
    if k = ki then
      if h : j.val < W then .input (⟨j.val,h⟩,b) else .const (decide ((none : Option Bool) = b))
    else .const (decide ((none : Option Bool) = b))

private theorem initialExpr_eval (p : Program K) (ki ko : K) {W S : ℕ} (w : List Bool)
    (hw : w.length ≤ W) (i : Bits p S) :
    (initialExpr p ki ko W S i).eval (padded W w) =
      configEncoding S (initList (finiteMachine p ki ko) w) i := by
  rcases i with l | v | ⟨k,j,b⟩
  · rfl
  · rfl
  · by_cases hk : k = ki
    · subst k
      by_cases hj : j.val < W
      · simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine,
          StatementCircuit.Expr.eval, hj, padded]
      · have he : w[j.val]? = none := List.getElem?_eq_none (by omega)
        simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine, StatementCircuit.Expr.eval,
          hj, he]
    · simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine, hk, StatementCircuit.Expr.eval]

private theorem initialExpr_size (p : Program K) (ki ko : K) (W S : ℕ) (i : Bits p S) :
    (initialExpr p ki ko W S i).size ≤ 1 := by
  rcases i with l | v | ⟨k,j,b⟩
  · rfl
  · rfl
  · simp only [initialExpr]
    split_ifs <;> rfl

private noncomputable def capacity (p : Program K) (ki ko : K) (W T : ℕ) : ℕ :=
  W+(T+2)*Runtime.programPushBound (finiteMachine p ki ko)

private noncomputable def layers (p : Program K) (ki ko : K) (W S t : ℕ) :
    Frame (Slots W) (Bits p S) :=
  ((Frame.initial id).step (initialExpr p ki ko W S)).steps
    (fun _ => MachineCircuit.stickyExpr S (finiteMachine p ki ko).m) t

private theorem layers_correct (p : Program K) (ki ko : K) {W T : ℕ}
    (w : List Bool) (hw : w.length ≤ W) (t : ℕ) (ht : t ≤ T+2) :
    (layers p ki ko W (capacity p ki ko W T) t).eval (padded W w) =
      configEncoding (capacity p ki ko W T) (BoundedExecution.run (finiteMachine p ki ko) w t) := by
  let tm := finiteMachine p ki ko
  let S := capacity p ki ko W T
  induction t with
  | zero =>
    funext i
    change ((Frame.initial id).step _).eval _ _ = _
    rw [Frame.step_eval]
    have h0 : (Frame.initial id).eval (padded W w) = padded W w := funext (fun j => by simp)
    rw [h0]
    exact initialExpr_eval p ki ko w hw i
  | succ t ih =>
    funext i
    change ((layers p ki ko W S t).step (MachineCircuit.stickyExpr S tm.m)).eval _ i = _
    rw [Frame.step_eval,ih (by omega)]
    rw [BoundedExecution.run_succ]
    refine MachineCircuit.stickyExpr_eval S tm.m (BoundedExecution.run tm w t) ?_ i
    intro label _
    apply (BoundedExecution.run_statement_safe tm w (T+2) t (by omega) label).mono
    exact Nat.add_le_add_right hw _

/-- The Boolean frame for a fixed stack program. It simulates two extra steps
for entry and halt, and outputs `W` positions of the designated stack. -/
noncomputable def programFrame (p : Program K) (ki ko : K) (W T : ℕ) : Frame (Slots W) (Slots W) :=
  let S := capacity p ki ko W T
  (layers p ki ko W S (T+2)).select fun ⟨j,b⟩ =>
    .inr (.inr ⟨ko, j.castLE (Nat.le_add_right _ _), b⟩)

/-- On every stack word of length at most `W`, every genuine evaluation
completed within `T` ticks yields the correct output in each of the `W` slots. -/
theorem programFrame_correct (p : Program K) (ki ko : K) {W T : ℕ} {w y : List Bool} {t : ℕ}
    (h : Eval p (single ki w) (single ko y) t) (hw : w.length ≤ W) (ht : t ≤ T) :
    (programFrame p ki ko W T).eval (padded W w) = padded W y := by
  funext ⟨j,b⟩
  rw [programFrame,Frame.select_eval,layers_correct p ki ko w hw (T+2) le_rfl,run_of_eval p ki ko h ht]
  simp [configEncoding,inputEncoding,haltList,finiteMachine,padded,Fin.castLE]

/-- The gate count is quadratic in the combined time and word-width budget.
The constant depends only on the finite control and register set of the program. -/
theorem programFrame_size (p : Program K) (ki ko : K) :
    ∃ C : ℕ, ∀ W T, (programFrame p ki ko W T).size ≤ C*(W+T+3)^2 := by
  let tm := finiteMachine p ki ko
  let k := Fintype.card K
  let l := Fintype.card ↥(support p)
  let b := Runtime.programPushBound tm
  let e := MachineCircuit.expressionCost tm.m
  refine ⟨(l+4+3*k)*(b+1)*(e+1),?_⟩
  intro W T
  let S := capacity p ki ko W T
  let n := W+T+3
  let first := (Frame.initial id).step (initialExpr p ki ko W S)
  have hinit : first.size ≤ Fintype.card (Bits p S) := by
    simpa [first] using Frame.step_size_le (Frame.initial id) (initialExpr p ki ko W S) 1
      (initialExpr_size p ki ko W S)
  have hsim := Frame.steps_size_le first (fun _ => MachineCircuit.stickyExpr S tm.m) (T+2) e
    (fun _ _ i => MachineCircuit.stickyExpr_size_le S tm.m i)
  have hwidth : Fintype.card (Bits p S) = l+4 + k*(S*3) := by
    simp [Bits,ConfigBit,InputBit,l,k,add_assoc,add_comm,add_left_comm]
    omega
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hs : S ≤ n*(b+1) := by
    change W+(T+2)*b ≤ _
    have ht' : T+2 ≤ n := by dsimp [n]; omega
    calc
      _ ≤ n+n*b := Nat.add_le_add (by dsimp [n]; omega) (Nat.mul_le_mul_right _ ht')
      _ = _ := by ring
  have hw : Fintype.card (Bits p S) ≤ (l+4+3*k)*(b+1)*n := by
    rw [hwidth]
    have hn' : 1 ≤ n*(b+1) := Nat.mul_pos hn (by omega)
    calc
      _ ≤ (l+4)*(n*(b+1)) + k*((n*(b+1))*3) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hn') (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 3 hs))
      _ = _ := by ring
  have ht' : T+2 ≤ n := by dsimp [n]; omega
  rw [programFrame,Frame.select_size]
  calc
    _ ≤ Fintype.card (Bits p S) + (T+2)*(Fintype.card (Bits p S)*e) :=
      hsim.trans (Nat.add_le_add_right hinit _)
    _ ≤ ((l+4+3*k)*(b+1)*n)*n + n*(((l+4+3*k)*(b+1)*n)*e) :=
      Nat.add_le_add (hw.trans (Nat.le_mul_of_pos_right _ hn)) (Nat.mul_le_mul ht' (Nat.mul_le_mul_right _ hw))
    _ = _ := by dsimp [n]; ring

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/StackFramePairCode.lean
section

/-!
# Framing two bounded serialized words

The first absent slot selects the length of the first field. With that length fixed,
each output wire reads one input bit or a literal. The first field uses a false marker
before each bit and a true terminator, exactly as in the stack language's pair encoding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting.StackLanguage
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

private def slotExpr {σ : Type*} {W : ℕ} (wire : Slots W → σ) (i : ℕ) (b : Option Bool) :
    Expr σ :=
  if h : i < W then .input (wire (⟨i, h⟩, b)) else .const (decide (none = b))

private theorem slotExpr_eval {σ : Type*} {W : ℕ} (wire : Slots W → σ) (u : σ → Bool)
    (w : List Bool) (hw : w.length ≤ W) (hu : ∀ j, u (wire j) = padded W w j)
    (i : ℕ) (b : Option Bool) :
    (slotExpr wire i b).eval u = decide (w[i]? = b) := by
  by_cases h : i < W
  · simp [slotExpr, h, Expr.eval, hu, padded]
  · simp [slotExpr, h, Expr.eval, List.getElem?_eq_none (show w.length ≤ i by omega)]

private theorem slotExpr_size {σ : Type*} {W : ℕ} (wire : Slots W → σ) (i : ℕ)
    (b : Option Bool) : (slotExpr wire i b).size = 1 := by
  unfold slotExpr
  split <;> rfl

private abbrev PairInput (W₁ W₂ : ℕ) := Slots W₁ ⊕ Slots W₂

private def atLength {W₁ W₂ : ℕ} (k : ℕ) : Expr (PairInput W₁ W₂) :=
  .and (slotExpr Sum.inl k none)
    (if k = 0 then .const true else .not (slotExpr Sum.inl (k-1) none))

private theorem atLength_eval {W₁ W₂ : ℕ} (x y : List Bool) (hx : x.length ≤ W₁) (k : ℕ) :
    (atLength k).eval (Sum.elim (padded W₁ x) (padded W₂ y)) = decide (k = x.length) := by
  have hs (i : ℕ) := slotExpr_eval (W := W₁) Sum.inl
    (Sum.elim (padded W₁ x) (padded W₂ y)) x hx (fun _ => rfl) i none
  have hs' (i : ℕ) : (slotExpr Sum.inl i none).eval
      (Sum.elim (padded W₁ x) (padded W₂ y)) = decide (x.length ≤ i) := by
    rw [hs]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.getElem?_eq_none_iff]
  by_cases h : k = 0
  · subst k
    simp only [atLength, ite_true, Expr.eval, hs', Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · rw [atLength, ite_eq_right h]
    apply Bool.eq_iff_iff.mpr
    simp only [Expr.eval, hs', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega

private theorem atLength_size {W₁ W₂ : ℕ} (k : ℕ) : (atLength (W₁ := W₁) (W₂ := W₂) k).size ≤ 4 := by
  unfold atLength
  split_ifs <;> simp [Expr.size, slotExpr_size]

private theorem codeWord_lookup (x : List Bool) (j : ℕ) (hj : j < 2*x.length) :
    (codeWord x)[j]? = if j % 2 = 0 then some false else x[j / 2]? := by
  induction x generalizing j with
  | nil => simp at hj
  | cons b x ih =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        have hj' : j < 2*x.length := by simp only [List.length_cons] at hj; omega
        have hd : (j+1+1)/2 = j/2+1 := by omega
        have hm : (j+1+1)%2 = j%2 := by omega
        simpa [codeWord, hd, hm] using ih j hj'

private theorem codeWord_end (x : List Bool) : (codeWord x)[2*x.length]? = some true := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [codeWord, Nat.mul_add] using ih

private def pairSlot {W₁ W₂ : ℕ} (k j : ℕ) (b : Option Bool) : Expr (PairInput W₁ W₂) :=
  if j < 2*k then
    if j % 2 = 0 then .const (decide (some false = b)) else slotExpr Sum.inl (j/2) b
  else if j = 2*k then .const (decide (some true = b))
  else slotExpr Sum.inr (j-(2*k+1)) b

private theorem pairSlot_eval {W₁ W₂ : ℕ} (x y : List Bool) (hx : x.length ≤ W₁)
    (hy : y.length ≤ W₂) (j : ℕ) (b : Option Bool) :
    (pairSlot x.length j b).eval (Sum.elim (padded W₁ x) (padded W₂ y)) =
      decide ((codeWord x ++ y)[j]? = b) := by
  have hl := codeWord_length x
  by_cases h : j < 2*x.length
  · rw [List.getElem?_append_left (by omega), codeWord_lookup x j h]
    by_cases hm : j%2 = 0
    · simp [pairSlot, h, hm, Expr.eval]
    · simpa only [pairSlot, ite_eq_left h, ite_eq_right hm] using
        slotExpr_eval Sum.inl _ x hx (fun _ => rfl) (j/2) b
  · by_cases he : j = 2*x.length
    · rw [List.getElem?_append_left (by omega), he, codeWord_end]
      simp [pairSlot, Expr.eval]
    · rw [List.getElem?_append_right (by omega), hl]
      simpa only [pairSlot, ite_eq_right h, ite_eq_right he] using
        slotExpr_eval Sum.inr _ y hy (fun _ => rfl) _ b

private theorem pairSlot_size {W₁ W₂ : ℕ} (k j : ℕ) (b : Option Bool) :
    (pairSlot (W₁ := W₁) (W₂ := W₂) k j b).size = 1 := by
  unfold pairSlot
  split_ifs <;> simp [Expr.size, slotExpr_size]

private def pairOutput {W₁ W₂ Wout : ℕ} (o : Slots Wout) : Expr (PairInput W₁ W₂) :=
  Expr.disjoin (List.ofFn fun k : Fin (W₁+1) =>
    Expr.and (atLength k.val) (pairSlot k.val o.1.val o.2))

/-- Boolean frame for two separately padded fields in the stack language's pair format.
The output may be truncated to any desired width. -/
noncomputable def pairCodeFrame (W₁ W₂ Wout : ℕ) : Frame (Slots W₁ ⊕ Slots W₂) (Slots Wout) :=
  (Frame.initial id).step pairOutput

/-- Framing agrees bit for bit with the actual variable-length serialization. -/
theorem pairCodeFrame_correct {W₁ W₂ Wout : ℕ} (x y : List Bool)
    (hx : x.length ≤ W₁) (hy : y.length ≤ W₂) :
    (pairCodeFrame W₁ W₂ Wout).eval (Sum.elim (padded W₁ x) (padded W₂ y)) =
      padded Wout (pairCode id id (x,y)) := by
  let u := Sum.elim (padded W₁ x) (padded W₂ y)
  have hi : (Frame.initial id).eval u = u := funext fun _ => by simp
  funext o
  change ((Frame.initial id).step pairOutput).eval u o = _
  rw [Frame.step_eval, hi]
  apply Bool.eq_iff_iff.mpr
  simp only [pairOutput, Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and,
    Expr.eval, Bool.and_eq_true, u, atLength_eval x y hx, decide_eq_true_eq,
    padded, pairCode, id_eq]
  constructor
  · rintro ⟨k,hk,hv⟩
    rw [hk,pairSlot_eval x y hx hy] at hv
    exact hv
  · intro h
    refine ⟨⟨x.length, by omega⟩,rfl,?_⟩
    rw [pairSlot_eval x y hx hy]
    exact h

/-- Each one-hot output slot uses a linear scan of the first-field width. -/
theorem pairCodeFrame_size (W₁ W₂ Wout : ℕ) :
    (pairCodeFrame W₁ W₂ Wout).size ≤ 30 * Wout * (W₁+1) := by
  have h (o : Slots Wout) : (pairOutput (W₁ := W₁) (W₂ := W₂) o).size ≤ 10*(W₁+1) := by
    unfold pairOutput
    apply (Expr.size_disjoin_le _ 6 ?_).trans
    · simp; omega
    · intro e he
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
      simp only [Expr.size, pairSlot_size]
      have h := atLength_size (W₁ := W₁) (W₂ := W₂) k.val
      omega
  apply (Frame.step_size_le (Frame.initial id) _ _ h).trans
  simp [Slots]
  nlinarith

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverAddressCoding.lean
section

/-! # Canonical bit wires for cover addresses

A deck element is represented by four binary residues in the self-delimiting
record format used by the stack programs. The linear slot budget includes the
entire record, so equality of the padded wires detects equality of tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting.StackLanguage BorderVNP.StackFrame

/-- Number of padded bit positions reserved for a four-residue address. -/
abbrev width (l : ℕ) := 30 * (l+1)

/-- Serialized canonical quaternion coordinates. -/
def word (l : ℕ) (x : Address l) : List Bool := code (binaryCoords l x)

/-- One-hot address wires, with an explicit absent-bit symbol in padding. -/
def wires (l : ℕ) (x : Address l) : Slots (width l) → Bool := padded (width l) (word l x)

/-- The wire assignment of an element of the actual deck quotient. -/
def deckWires (l : ℕ) (x : Deck l) : Slots (width l) → Bool := wires l (deckAddress l x).val

/-- The binary modulus takes at most three bits per level and one additional bit. -/
theorem modulus_length (l : ℕ) : (7^l).bits.length ≤ 3*l+1 := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ]
  have h := Nat.pow_le_pow_left (show 7 ≤ 2^3 by decide) l
  rw [← pow_mul] at h
  have hp : 0 < 2^(3*l) := by positivity
  omega

/-- All four coordinate records and their delimiters fit in the reserved space. -/
theorem word_length (l : ℕ) (x : Address l) : (word l x).length ≤ width l := by
  have bits (z : ZMod (7^l)) : z.val.bits.length ≤ 3*l := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound _ _
  simp only [word,binaryCoords,prod_code_length,nat_code_length,width]
  have h1 := bits x.re
  have h2 := bits x.imI
  have h3 := bits x.imJ
  have h4 := bits x.imK
  omega

private theorem record_unique (x x' y y' : List Bool)
    (h : codeWord x ++ y = codeWord x' ++ y') : x = x' ∧ y = y' := by
  induction x generalizing x' with
  | nil => cases x' <;> simp_all [codeWord]
  | cons b x ih =>
    cases x' with
    | nil => simp [codeWord] at h
    | cons b' x' =>
      simp only [codeWord,List.cons_append,List.cons.injEq, true_and] at h
      obtain ⟨e,r⟩ := ih x' h.2
      simp [h.1,e,r]

private theorem pair_injective {A B : Type} [Coding A] [Coding B]
    (hA : Function.Injective (code : A → _)) (hB : Function.Injective (code : B → _)) :
    Function.Injective (code : A × B → _) := by
  intro x y h
  obtain ⟨u,v⟩ := record_unique _ _ _ _ h
  exact Prod.ext (hA u) (hB v)

/-- Serialized quaternion addresses are faithful. -/
theorem word_injective (l : ℕ) : Function.Injective (word l) := by
  have hn : Function.Injective (code : ℕ → _) := fun a b h => by
    simpa only [wordValue_bits] using congrArg wordValue (show a.bits = b.bits from h)
  intro x y h
  have he := (pair_injective hn (pair_injective hn (pair_injective hn hn))) h
  exact QuaternionAlgebra.ext
    (ZMod.val_injective _ (congrArg Prod.fst he))
    (ZMod.val_injective _ (congrArg (fun z => z.2.1) he))
    (ZMod.val_injective _ (congrArg (fun z => z.2.2.1) he))
    (ZMod.val_injective _ (congrArg (fun z => z.2.2.2) he))

/-- Equality on all three one-hot wires recovers every bit of each address. -/
theorem wires_injective (l : ℕ) : Function.Injective (wires l) := by
  intro x y h
  apply word_injective l
  apply List.ext_getElem?'
  intro i hi
  have hlt : i < width l := hi.trans_le (max_le (word_length l x) (word_length l y))
  have he := congrFun h (⟨i,hlt⟩, (word l x)[i]?)
  change decide ((word l x)[i]? = (word l x)[i]?) = decide ((word l y)[i]? = (word l x)[i]?) at he
  simpa [eq_comm] using he

/-- The bit wires distinguish all tiles of the deck quotient. -/
theorem deckWires_injective (l : ℕ) : Function.Injective (deckWires l) :=
  (wires_injective l).comp (Units.val_injective.comp (deckAddress_injective l))

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverMotionFrames.lean
section

/-! # Shared Boolean frames for quaternion arithmetic

The stack procedures for modular products and cleared motions each give one
Boolean frame for every cover depth. The frame works simultaneously on all
addresses of that depth. Prefixing a fixed binary modulus or unary depth
costs at most one gate per output wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame Expr)

private def prependExpr (I O : ℕ) (pre : List Bool) (j : Slots O) : Expr (Slots I) :=
  if j.1.val < pre.length then .const (decide (pre[j.1.val]? = j.2))
  else if h : j.1.val - pre.length < I then .input (⟨j.1.val-pre.length,h⟩, j.2)
  else .const (decide ((none : Option Bool) = j.2))

/-- Prefix literal bits to an incoming serialized word, padding or truncating
at the prescribed output width. -/
noncomputable def prependFrame (I O : ℕ) (pre : List Bool) : Frame (Slots I) (Slots O) :=
  (Frame.initial id).step (prependExpr I O pre)

/-- All slots of a bounded input are read from their correct shifted positions. -/
theorem prependFrame_correct (I O : ℕ) (pre x : List Bool) (hx : x.length ≤ I) :
    (prependFrame I O pre).eval (padded I x) = padded O (pre ++ x) := by
  funext ⟨j,b⟩
  rw [prependFrame,Frame.step_eval]
  by_cases h : j.val < pre.length
  · simp [prependExpr,h,padded,List.getElem?_append_left h,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
  · have he := List.getElem?_append_right (l₂ := x) (le_of_not_gt h)
    by_cases hj : j.val-pre.length < I
    · simp [prependExpr,h,hj,padded,he,
        BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
    · have hz : x[j.val-pre.length]? = none := List.getElem?_eq_none (by omega)
      simp [prependExpr,h,hj,padded,he,hz,
        BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

/-- The fixed prefix adds at most one gate per Boolean output wire. -/
theorem prependFrame_size (I O : ℕ) (pre : List Bool) :
    (prependFrame I O pre).size ≤ 3*O := by
  have h := Frame.step_size_le (Frame.initial id) (prependExpr I O pre) 1
    (by intro i; unfold prependExpr; split_ifs <;> rfl)
  simpa [prependFrame,Slots,mul_comm] using h

/-- Simulating any fixed polynomial-time procedure on a polynomial width
uses a polynomial number of shared gates, uniformly in the depth. -/
theorem procedureFrames {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A → B}
    (p : Procedure ca cb f) (widthBound : TimeBound) :
    ∃ C e : ℕ, ∀ d : ℕ,
      let W := widthBound.eval (d+1)
      (programFrame p.program p.input p.output W (p.bound.eval W)).size ≤ C*(d+1)^e := by
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let bound : TimeBound := .const c * (widthBound + p.bound.comp widthBound + 3)^2
  obtain ⟨C,e,_,_,hb⟩ := bound.growth
  refine ⟨C,e,fun d => (hc _ _).trans ?_⟩
  simpa only [bound,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_add,
    TimeBound.eval_comp,TimeBound.eval_const,TimeBound.eval_numeral] using hb (d+1) (by omega)

/-- Every depth has a single polynomial-size frame for modular multiplication
of the two serialized input addresses. Its output captures the complete product. -/
theorem binaryProduct_frames :
    ∃ C e : ℕ, ∀ l : ℕ, ∃ f : Frame (Slots (80*(l+1))) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x y : Address l,
      f.eval (padded _ (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
        : ProductInput))) = wires l (x*y) := by
  obtain ⟨p,hp⟩ := binaryProduct_bit_steps
  obtain ⟨C,e,hce⟩ := procedureFrames p (80*TimeBound.variable)
  refine ⟨C,e,?_⟩
  intro l
  let W := 80*(l+1)
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  have hwidth : width l ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width l)) : Slots W := (j.1.castLE hwidth,j.2)
  refine ⟨f.select pick, ?_, ?_⟩
  · exact hce l
  · intro x y
    obtain ⟨t,ht,he⟩ := hp l x y
    have hw := binaryProduct_input_length l x y
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega) ht
    funext i
    exact (Frame.select_eval ..).trans (congrFun hv (pick i))

/-- A fixed cleared motion acts on canonical deck-address wires at polynomial
cost in the running depth. Its finite low table is built into the program. -/
theorem motionDeck_frames {g : Cover.Frame.SL} {a : ℕ} (hg : Cover.Frame.Clears g a) :
    ∃ C e : ℕ, ∀ d : ℕ, ∃ f : Frame (Slots (width (d+2*a))) (Slots (width d)),
      f.size ≤ C*(d+1)^e ∧ ∀ (hd : 1 ≤ d) (x : Deck (d+2*a)),
      f.eval (deckWires _ x) = deckWires _ (Cover.Frame.motionDeck hg hd x) := by
  obtain ⟨u,v,p,hp⟩ := Cover.Frame.motionDeck_bit_steps hg
  let wt : TimeBound := 30 * (TimeBound.variable + .const (2*a))
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let budget : TimeBound := 3*wt + .const C * TimeBound.variable^e
  obtain ⟨D,k,_,_,hbudget⟩ := budget.growth
  refine ⟨D,k,?_⟩
  intro d
  let W := width (d+2*a)
  have hw : wt.eval (d+1) = W := by simp [wt,W,width]; omega
  let pre := codeWord (code (⟨d⟩ : Unary))
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  let combined := f.subst (prependFrame W W pre)
  have hwidth : width d ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width d)) : Slots W := (j.1.castLE hwidth,j.2)
  refine ⟨combined.select pick, ?_, ?_⟩
  · have hs := hce d
    dsimp only at hs
    rw [hw] at hs
    have hh := hbudget (d+1) (by omega)
    simp only [budget,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,hw,
      TimeBound.eval_const,TimeBound.eval_pow,TimeBound.eval_variable] at hh
    simpa only [Frame.select_size,combined,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size W W pre) hs).trans hh
  · intro hd x
    obtain ⟨t,ht,he⟩ := hp d hd x
    have hx := Cover.Frame.motionDeck_input_length d a (deckAddress _ x).val
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by dsimp [W,width]; omega) ht
    have hpref := prependFrame_correct W W pre (word _ (deckAddress _ x).val) (word_length ..)
    funext i
    change ((f.subst (prependFrame W W pre)).select pick).eval (padded W _) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpref]
    exact congrFun hv (pick i)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckFrameOperations.lean
section

/-! # Multiplication and projection on deck wires

Both operands to the multiplier are variable inputs. The lower-depth
projection shares one modular-remainder procedure across all depth pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- One polynomial-size circuit multiplies any two independently supplied
deck elements at the specified depth. -/
theorem deckMul_frames :
    ∃ C e : ℕ, ∀ l : ℕ, ∃ f : Frame (Slots (width l) ⊕ Slots (width l)) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x y : Deck l,
      f.eval (Sum.elim (deckWires l x) (deckWires l y)) = deckWires l (x*y) := by
  obtain ⟨C,e,hce⟩ := binaryProduct_frames
  let w : TimeBound := 30*TimeBound.variable
  let v : TimeBound := 80*TimeBound.variable
  let budget : TimeBound := 30*v*(w+1) + 3*v + .const C * TimeBound.variable^e
  obtain ⟨D,k,_,_,hbudget⟩ := budget.growth
  refine ⟨D,k,?_⟩
  intro l
  let W := 80*(l+1)
  let header := codeWord (7^l).bits
  obtain ⟨mul,hs,hm⟩ := hce l
  let pair := pairCodeFrame (width l) (width l) W
  let pre := prependFrame W W header
  refine ⟨mul.subst (pre.subst pair), ?_, ?_⟩
  · have h := hbudget (l+1) (by omega)
    simp only [budget,w,v,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at h
    exact (show (mul.subst (pre.subst pair)).size ≤ 30*W*(width l+1) + 3*W + C*(l+1)^e by
      simp only [Frame.subst_size]
      exact Nat.add_le_add (Nat.add_le_add (pairCodeFrame_size ..) (prependFrame_size ..)) hs).trans h
  · intro x y
    let X := (deckAddress l x).val
    let Y := (deckAddress l y).val
    let fields := pairCode id id (word l X,word l Y)
    have hf : fields.length ≤ W := by
      have hx := binaryProduct_input_length l X Y
      change (header ++ fields).length+1 ≤ W at hx
      rw [List.length_append] at hx
      omega
    have hp := pairCodeFrame_correct (Wout := W) (word l X) (word l Y) (word_length ..) (word_length ..)
    have hpre := prependFrame_correct W W header fields hf
    funext i
    change (mul.subst (pre.subst pair)).eval (Sum.elim (padded _ (word l X)) (padded _ (word l Y))) i = _
    rw [Frame.subst_eval]
    have both := funext (Frame.subst_eval pre pair (Sum.elim (padded _ (word l X)) (padded _ (word l Y))))
    rw [both,hp,hpre]
    have hout := congrFun (hm X Y) i
    change mul.eval (padded W (header ++ fields)) i = wires l (X*Y) i at hout
    change _ = wires l (deckAddress l (x*y)).val i
    rw [map_mul]
    exact hout

private abbrev ModCoords := {m : ℕ // 0 < m} × BinaryCoords

private theorem reduce_poly : Poly (fun z : ModCoords => Cover.Frame.lowCoords z.1.val z.2) := by
  have rem {f : ModCoords → ℕ} (hf : Poly f) : Poly (fun p => f p % p.1.val) :=
    modularRemainder_poly.comp (hf.pair Poly.fst)
  exact (rem (by fun_prop)).pair ((rem (by fun_prop)).pair ((rem (by fun_prop)).pair (rem (by fun_prop))))

private theorem reduction_correct {k l : ℕ} (h : k ≤ l) (x : Deck l) :
    Cover.Frame.lowCoords (7^k) (binaryCoords l (deckAddress l x).val) =
      binaryCoords k (deckAddress k (deckReduction h x)).val := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) x
  exact Cover.Frame.lowCoords_correct h v.val.val

/-- A polynomial number of shared gates, uniform over every shallower level,
projects a depth-`l` tile to its actual lower quotient. -/
theorem deckReduction_frames :
    ∃ C e : ℕ, ∀ (l k : ℕ) (h : k ≤ l), ∃ f : Frame (Slots (width l)) (Slots (width k)),
      f.size ≤ C*(l+1)^e ∧ ∀ x : Deck l, f.eval (deckWires _ x) = deckWires _ (deckReduction h x) := by
  obtain ⟨p⟩ := reduce_poly
  let wt : TimeBound := 40*TimeBound.variable
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let budget : TimeBound := 3*wt + .const C * TimeBound.variable^e
  obtain ⟨D,z,_,_,hb⟩ := budget.growth
  refine ⟨D,z,?_⟩
  intro l k h
  let W := 40*(l+1)
  let pre := codeWord (7^k).bits
  let prep := prependFrame (width l) W pre
  let run := programFrame p.program p.input p.output W (p.bound.eval W)
  have hw : width k ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width k)) : Slots W := (j.1.castLE hw,j.2)
  refine ⟨(run.subst prep).select pick, ?_, ?_⟩
  · have hs : run.size ≤ C*(l+1)^e := hce l
    have hh := hb (l+1) (by omega)
    simp only [budget,wt,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at hh
    simpa only [Frame.select_size,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size (width l) W pre) hs).trans hh
  · intro x
    let X := (deckAddress l x).val
    let src : ModCoords := (⟨7^k,by positivity⟩,binaryCoords l X)
    obtain ⟨t,ht,he⟩ := p.correct src
    have hs : (code src).length+1 ≤ W := by
      change (pre ++ word l X).length+1 ≤ W
      have hx := word_length l X
      have hm := modulus_length k
      simp only [pre,List.length_append,codeWord_length,W,width] at hx ⊢
      omega
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega) (ht.trans (p.bound.monotone hs))
    have hpre := prependFrame_correct (width l) W pre (word l X) (word_length ..)
    funext i
    change ((run.subst prep).select pick).eval (padded (width l) (word l X)) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpre]
    have heval := congrFun hv (pick i)
    change _ = padded W (code (Cover.Frame.lowCoords (7^k) (binaryCoords l X))) (pick i) at heval
    rw [reduction_correct h x] at heval
    exact heval

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckLookupFrame.lean
section

/-!
# Literal low-residue tables

The low residue is drawn from a fixed finite set. A shared first layer tests equality
with each possible key. Each output bit then reads its row from the fixed displacement
table. The cost counts every comparison and each output selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

private noncomputable def keyTest {σ : Type*} [Fintype σ] (key : σ → Bool) : Expr σ :=
  .not (Expr.disjoin (Finset.univ.toList.map fun i =>
    if key i then .not (.input i) else .input i))

private theorem keyTest_eval {σ : Type*} [Fintype σ] (key x : σ → Bool) :
    (keyTest key).eval x = true ↔ x = key := by
  have mismatch (i : σ) :
      ((if key i then .not (.input i) else .input i : Expr σ).eval x = true) ↔ x i ≠ key i := by
    cases key i <;> cases hx : x i <;> simp [hx,Expr.eval]
  simp only [keyTest,Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Expr.eval_disjoin_true,
    List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,exists_exists_eq_and,mismatch,
    not_exists,not_not]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

private theorem keyTest_size {σ : Type*} [Fintype σ] (key : σ → Bool) :
    (keyTest key).size ≤ 3*Fintype.card σ+2 := by
  unfold keyTest
  simp only [Expr.size]
  apply (Nat.add_le_add_right (Expr.size_disjoin_le _ 2 ?_) 1).trans
  · simp [mul_comm]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    cases key i <;> simp [Expr.size]

private noncomputable def tableBit {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ) :
    Expr α := Expr.disjoin (Finset.univ.toList.map fun a => if table a j then .input a else .const false)

private theorem tableBit_eval {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ)
    (hit : α → Bool) (a : α) (h : ∀ b, hit b = true ↔ b = a) :
    (tableBit table j).eval hit = table a j := by
  have term (b : α) :
      ((if table b j then .input b else .const false : Expr α).eval hit = true) ↔
        table b j = true ∧ b = a := by
    cases table b j <;> simp [Expr.eval,h]
  apply Bool.eq_iff_iff.mpr
  simp [tableBit,Expr.eval_disjoin_true,term]

private theorem tableBit_size {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ) :
    (tableBit table j).size ≤ 2*Fintype.card α+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [mul_comm]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    cases table i j <;> rfl

/-- One shared equality test for each encoded key, followed by a table-bit
selection for each output. The gate bound is independent of the table contents. -/
theorem lookupFrame {α σ ρ : Type*} [Fintype α] [Fintype σ] [Fintype ρ]
    (encode : α → σ → Bool) (injective : Function.Injective encode) (table : α → ρ → Bool) :
    ∃ f : Frame σ ρ,
      f.size ≤ Fintype.card α * (3*Fintype.card σ+2) + Fintype.card ρ * (2*Fintype.card α+1) ∧
      ∀ a, f.eval (encode a) = table a := by
  let selectors := (Frame.initial (id : σ → σ)).step (fun a => keyTest (encode a))
  refine ⟨selectors.step (tableBit table), ?_, ?_⟩
  · have hs := Frame.step_size_le (Frame.initial id) (fun a => keyTest (encode a)) _
      (fun a => keyTest_size (encode a))
    exact (Frame.step_size_le selectors (tableBit table) _ (tableBit_size table)).trans
      (Nat.add_le_add_right (by simpa [selectors] using hs) _)
  · intro a
    have hi : (Frame.initial id).eval (encode a) = encode a := funext fun _ => by simp
    have he (b : α) : selectors.eval (encode a) b = true ↔ b = a := by
      dsimp only [selectors]
      rw [Frame.step_eval,hi,keyTest_eval,injective.eq_iff,eq_comm]
    funext j
    rw [Frame.step_eval,tableBit_eval table j _ a he]

/-- Boolean lookup of an arbitrary displacement at a fixed low level. All high-level
output bits share the same low-level key comparisons. -/
theorem offsetFrame (k l : ℕ) (offset : Deck k → Deck l) :
    ∃ f : Frame (Slots (width k)) (Slots (width l)),
      f.size ≤ Fintype.card (Deck k) * (9*width k + 2) +
        3*width l * (2*Fintype.card (Deck k) + 1) ∧
      ∀ x, f.eval (deckWires k x) = deckWires l (offset x) := by

  obtain ⟨f,hf,he⟩ := lookupFrame (deckWires k) (deckWires_injective k) (fun x => deckWires l (offset x))
  refine ⟨f,?_,he⟩
  simpa [Slots,mul_assoc,mul_comm,mul_left_comm] using hf

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckProductKey.lean
section

/-!
# Binary keys for sparse product-cover tables

A product residue is keyed by the concatenated canonical quaternion address
wires of its factors. Sorting records by these keys needs one row per residue
even when many binary keys do not encode a tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame

/-- Width of the ordinary binary sort key for a product residue. -/
abbrev keyWidth (q d : ℕ) := q * (width d * 3)

/-- Fixed ordering of the product factor, quaternion position, and symbol. -/
def keySlots (q d : ℕ) : Fin q × Slots (width d) ≃ Fin (keyWidth q d) :=
  let symbol : Option Bool ≃ Fin 3 :=
    (Equiv.optionCongr finTwoEquiv.symm).trans (finSuccEquiv 2).symm
  let slot := (Equiv.prodCongr (Equiv.refl (Fin (width d))) symbol).trans finProdFinEquiv
  (Equiv.prodCongr (Equiv.refl (Fin q)) slot).trans finProdFinEquiv

/-- Flattened product-address wires in numerical sort order. -/
def keyWord (q d : ℕ) (x : Fin q → Deck d) (b : Fin (keyWidth q d)) : Bool :=
  let i := (keySlots q d).symm b
  deckWires d (x i.1) i.2

@[simp] theorem keyWord_slot (q d : ℕ) (x : Fin q → Deck d) (i : Fin q) (j : Slots (width d)) :
    keyWord q d x (keySlots q d (i,j)) = deckWires d (x i) j := by simp [keyWord]

/-- A sparse numerical key directly readable from the quaternion wires. -/
noncomputable def productKey (q d : ℕ) : (Fin q → Deck d) ↪ Fin (2^(keyWidth q d)) where
  toFun x := ParseBatchCounts.numberWords _ (keyWord q d x)
  inj' := by
    intro x y h
    have hword := (ParseBatchCounts.numberWords _).injective h
    funext i
    apply deckWires_injective
    funext j
    simpa using congrFun hword (keySlots q d (i,j))

@[simp] theorem encode_productKey (q d : ℕ) (x : Fin q → Deck d) :
    (ParseBatchCounts.numberWords _).symm (productKey q d x) = keyWord q d x := by
  exact (ParseBatchCounts.numberWords _).symm_apply_apply _

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckGreedy.lean
section

/-!
# Completing a deterministic deck translation down the tower

At each level the procedure chooses the first child minimizing the exact
histogram score. At the final level conditioning on the chosen residue is
conditioning on the translation itself. The resulting translation therefore
has no larger squared-deviation increment than the initial conditional mean.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

private theorem product_reduce_self (q l : ℕ) (x : Fin q → Deck l) :
    productReduction q (le_rfl : l ≤ l) x = x := by
  funext i
  change deckReduction le_rfl (x i) = x i
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective _ (x i)
  rw [← hg]
  rfl

private theorem self_mean (q l : ℕ) (f : (Fin q → Deck l) → ℚ) (x : Fin q → Deck l) :
    CoverDeck.residueMean (productReduction q (le_rfl : l ≤ l)) f x = f x := by
  have he : CoverDeck.fiber (productReduction q (le_rfl : l ≤ l)) x = {x} := by
    ext y
    simp [CoverDeck.fiber,product_reduce_self]
  simp [CoverDeck.residueMean,CoverDeck.histogram,he]

/-- Ascending canonical quaternion-address order breaks ties at every level. -/
noncomputable def digitChildren (q d : ℕ) (v : Fin q → Deck d) : List (Fin q → Deck (d+1)) :=
  letI := LinearOrder.lift' (AddressCircuit.productKey q (d+1)) (AddressCircuit.productKey q (d+1)).injective
  (CoverDeck.fiber (productReduction q (Nat.le_succ d)) v).sort

/-- Resolve `k` successive translation digits, retaining the selected
parent residue between steps. -/
noncomputable def refineDigits {B : Type*} [Fintype B] (q d l : ℕ)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ) (start : Fin q → Deck d) :
    (k : ℕ) → d+k ≤ l → Option (Fin q → Deck (d+k))
  | 0, _ => some start
  | k+1, hk => (refineDigits q d l prior candidate mean start k (by omega)).bind fun v =>
    CoverDeck.chooseResidue (CoverDeck.conditionalScore (productReduction q hk) prior candidate mean)
      (digitChildren q (d+k) v)

private theorem resolve_mean {B : Type*} [Fintype B] (q d l : ℕ)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ) (start : Fin q → Deck d)
    (k : ℕ) (hk : d+k ≤ l) :
    ∃ v, refineDigits q d l prior candidate mean start k hk = some v ∧
      CoverDeck.residueMean (productReduction q hk) (CoverDeck.increment prior candidate mean) v ≤
      CoverDeck.residueMean (productReduction q (show d ≤ l by omega))
        (CoverDeck.increment prior candidate mean) start := by
  induction k with
  | zero => exact ⟨start,rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨v,hv,hprior⟩ := ih (by omega)
    have hlist (w) : w ∈ digitChildren q (d+k) v ↔
        productReduction q (Nat.le_succ (d+k)) w = v := by
      simp [digitChildren,CoverDeck.fiber]
    obtain ⟨u,hu,_,hule⟩ := choose_product_digit q (d+k) l hk prior candidate mean
      v (digitChildren q (d+k) v) hlist
    exact ⟨u, by rw [refineDigits,hv,Option.bind_some]; exact hu, hule.trans hprior⟩

/-- Resolving every remaining digit returns an actual translation whose
unconditional increment in the selected placement meets the original
conditional bound. -/
theorem refineDigits_complete {B : Type*} [Fintype B] (q d k : ℕ)
    (prior candidate : B → (Fin q → Deck (d+k)) → ℚ) (mean : B → ℚ)
    (start : Fin q → Deck d) :
    ∃ v, refineDigits q d (d+k) prior candidate mean start k le_rfl = some v ∧
      CoverDeck.increment prior candidate mean v ≤
      CoverDeck.residueMean (productReduction q (show d ≤ d+k by omega))
        (CoverDeck.increment prior candidate mean) start := by
  obtain ⟨v,hv,h⟩ := resolve_mean q d (d+k) prior candidate mean start k le_rfl
  exact ⟨v,hv,by rwa [self_mean] at h⟩

/-- The level-one starting residue is unique, so the fully resolved translation
meets the expectation over all product deck translations. -/
theorem refineDigits_uniform {B : Type*} [Fintype B] (q k : ℕ)
    (prior candidate : B → (Fin q → Deck (1+k)) → ℚ) (mean : B → ℚ) :
    ∃ v, refineDigits q 1 (1+k) prior candidate mean 1 k le_rfl = some v ∧
      CoverDeck.increment prior candidate mean v ≤
        (∑ h, CoverDeck.increment prior candidate mean h) / Fintype.card (Fin q → Deck (1+k)) := by
  have hroot (v : Deck 1) : v = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ v
    exact (QuotientGroup.eq_one_iff _).mpr g.property
  have hπ (h : Fin q → Deck (1+k)) : productReduction q (show 1 ≤ 1+k by omega) h = 1 :=
    funext fun i => hroot _
  obtain ⟨v,hv,h⟩ := refineDigits_complete q 1 k prior candidate mean 1
  exact ⟨v,hv,by simpa [CoverDeck.residueMean,CoverDeck.histogram,CoverDeck.fiber,hπ] using h⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckChildFrames.lean
section

/-!
# Listing the children of a dynamically supplied product-cover residue

One shared literal test identifies each possible parent in the public table.
The second gate layer reads the addresses of that parent's children in
ascending canonical order. The number of tests is the number of actual
parent tiles, independently of the ambient binary key space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)
open VPVNP.VerifierMachineDecode
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Number of children of any parent at the given level. -/
noncomputable def childCount (q d : ℕ) :=
  (CoverDeck.fiber (productReduction q (Nat.le_succ d)) 1).card

/-- The first quotient layer may be smaller than later layers. Every layer
used in digit refinement has at most this fixed number of children. -/
theorem childCount_le (q d : ℕ) (hd : 1 ≤ d) : childCount q d ≤ 7^(3*q) := by
  rcases d with _ | _ | d
  · omega
  · have h := Finset.card_le_univ (CoverDeck.fiber (productReduction q (Nat.le_succ 1)) 1)
    simp only [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card (α := Deck _),deck_card] at h
    exact h.trans ((Nat.pow_le_pow_left tileCount_two_bounds.2 q).trans_eq (pow_mul ..).symm)
  · exact (product_children_card q d 1).le

/-- The fiber over the identity contains the identity. -/
theorem childCount_pos (q d : ℕ) : 0 < childCount q d := by
  exact Finset.card_pos.mpr ⟨1,by simp [CoverDeck.fiber]⟩

/-- The ordered child list has the same length at each parent. -/
theorem digitChildren_length (q d : ℕ) (u : Fin q → Deck d) :
    (digitChildren q d u).length = childCount q d := by
  simpa [digitChildren,childCount] using
    CoverDeck.fiber_card_eq_kernel _ (productReduction_surjective q (Nat.le_succ d)) u

/-- The child with a specified position in the ordered list. -/
noncomputable def childAt (q d : ℕ) (u : Fin q → Deck d) (j : Fin (childCount q d)) :
    Fin q → Deck (d+1) := (digitChildren q d u)[j.val]'(by rw [digitChildren_length]; exact j.isLt)

theorem childAt_list (q d : ℕ) (u : Fin q → Deck d) :
    List.ofFn (childAt q d u) = digitChildren q d u := by
  apply List.ext_getElem (by simp [digitChildren_length])
  intros
  simp [childAt]

private def parentTest (q d : ℕ) (u : Fin q → Deck d) :=
  matchAt (keyWidth q d) 0 (List.ofFn (keyWord q d u))

private theorem parentTest_eval (q d : ℕ) (u v : Fin q → Deck d) :
    (parentTest q d v).eval (keyWord q d u) = decide (u = v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [parentTest,eval_matchAt_drop,Nat.zero_le,List.drop_zero,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨t,ht⟩
    have hlen := congrArg List.length ht
    simp only [List.length_append,List.length_ofFn] at hlen
    have hempty : t = [] := List.length_eq_zero_iff.mp (by omega)
    have hw := List.ofFn_injective (by simpa [hempty] using ht)
    apply (productKey q d).injective
    exact congrArg (ParseBatchCounts.numberWords _) hw
  · rintro rfl
    exact ⟨[],by simp⟩

private noncomputable def parentFlags (q d : ℕ) : Frame (Fin (keyWidth q d)) (Fin q → Deck d) :=
  (Frame.initial id).step (parentTest q d)

private theorem parentFlags_size (q d : ℕ) : (parentFlags q d).size ≤
    Fintype.card (Fin q → Deck d) * (3 * keyWidth q d + 1) := by
  apply (Frame.step_size_le (Frame.initial id) (parentTest q d) _ ?_).trans_eq (Nat.zero_add _)
  intro u
  simpa [parentTest] using size_matchAt (keyWidth q d) 0 (List.ofFn (keyWord q d u))

/-- Shared parent equality tests followed by hardwired table reads. -/
noncomputable def childrenFrame (q d : ℕ) :
    Frame (Fin (keyWidth q d)) (Fin (childCount q d) × Fin (keyWidth q (d+1))) :=
  (parentFlags q d).step fun p =>
    StatementCircuit.table (fun u => keyWord q (d+1) (childAt q d u p.1) p.2)
      StatementCircuit.Expr.input true

/-- On canonical product-address wires, every output row is the indicated
child of the supplied parent. -/
theorem childrenFrame_eval (q d : ℕ) (u : Fin q → Deck d) (j : Fin (childCount q d))
    (b : Fin (keyWidth q (d+1))) :
    (childrenFrame q d).eval (keyWord q d u) (j,b) = keyWord q (d+1) (childAt q d u j) b := by
  rw [childrenFrame,Frame.step_eval]
  have hf (v : Fin q → Deck d) :
      (StatementCircuit.Expr.input v).eval ((parentFlags q d).eval (keyWord q d u)) = decide (u=v) := by
    have hid : (Frame.initial id).eval (keyWord q d u) = keyWord q d u :=
      funext (Frame.initial_eval id (keyWord q d u))
    simpa [parentFlags,StatementCircuit.Expr.eval,hid] using parentTest_eval q d u v
  simpa using StatementCircuit.eval_table ((parentFlags q d).eval (keyWord q d u))
    (fun v => keyWord q (d+1) (childAt q d v j) b) StatementCircuit.Expr.input u hf true

/-- The table circuit has linear cost in the actual number of parents at
fixed output arity and key width. -/
theorem childrenFrame_size (q d : ℕ) : (childrenFrame q d).size ≤
    Fintype.card (Fin q → Deck d) * (3 * keyWidth q d + 1) +
    (childCount q d * keyWidth q (d+1)) * (Fintype.card (Fin q → Deck d) * 4 + 1) := by
  unfold childrenFrame
  have h := Frame.step_size_le (parentFlags q d)
    (fun (p : Fin (childCount q d) × Fin (keyWidth q (d+1))) =>
      StatementCircuit.table (fun u => keyWord q (d+1) (childAt q d u p.1) p.2)
        StatementCircuit.Expr.input true) _ (fun _ => StatementCircuit.size_table_le _ _ _ 1 (fun _ => le_rfl))
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_right (parentFlags_size q d) _)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

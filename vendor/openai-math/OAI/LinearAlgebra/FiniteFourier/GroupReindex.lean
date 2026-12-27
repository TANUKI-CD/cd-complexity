-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.FiniteFourier.Feedback
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Basic
import OAI.LinearAlgebra.FiniteFourier.FeedbackBorder
import OAI.LinearAlgebra.FiniteFourier.CircuitReindex
import OAI.LinearAlgebra.FiniteFourier.Transform
import Mathlib.Algebra.Group.Shrink

-- OAI/LinearAlgebra/FiniteFourier/Feedback/FeedbackTransfer.lean
section

/-! # The rational transfer and its specializations

The common denominator is the determinant of the delayed state pencil. Its
value is one at zero, and is nonzero at one precisely for regular systems.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Feedback

open Matrix Polynomial
noncomputable section

variable {K I O : Type*} [Field K] {s : ℕ} (F : Feedback K I O s)

/-- The polynomial state pencil. -/
def statePencil : Matrix (Fin s) (Fin s) K[X] :=
  1 - (X : K[X]) • F.stateMatrix.map C

/-- A common denominator, equal to one when the delays vanish. -/
def transferDenom : K[X] := F.statePencil.det

/-- The common-denominator numerator for the rational input-output matrix. -/
def transferNumer : Matrix O I K[X] :=
  F.transferDenom • F.readInput.map C +
    F.readState.map C * F.statePencil.adjugate * ((X : K[X]) • F.inputMatrix.map C)

/-- The rational transfer matrix over the one-variable function field. -/
def rationalTransfer : Matrix O I (RatFunc K) := fun i j =>
  algebraMap K[X] (RatFunc K) (F.transferNumer i j) /
    algebraMap K[X] (RatFunc K) F.transferDenom

variable {R : Type*} [CommRing R]

theorem map_statePencil (φ : K[X] →+* R) :
    F.statePencil.map φ = 1 - φ X • F.stateMatrix.map (φ.comp C) := by
  ext i j
  simp [statePencil, Matrix.one_apply]
  exact mul_comm _ _

theorem map_transferDenom (φ : K[X] →+* R) :
    φ F.transferDenom = (1 - φ X • F.stateMatrix.map (φ.comp C)).det := by
  simpa only [transferDenom, RingHom.map_det, RingHom.mapMatrix_apply] using
    congrArg Matrix.det (F.map_statePencil φ)

private theorem map_poly_smul {m n : Type*} (φ : K[X] →+* R) (p : K[X])
    (M : Matrix m n K[X]) :
    (p • M).map φ = φ p • M.map φ := by
  ext; simp

theorem map_transferNumer (φ : K[X] →+* R) :
    F.transferNumer.map φ = φ F.transferDenom • F.readInput.map (φ.comp C) +
      F.readState.map (φ.comp C) * (F.statePencil.map φ).adjugate *
        (φ X • F.inputMatrix.map (φ.comp C)) := by
  simp only [transferNumer, Matrix.map_add _ (map_add φ), Matrix.map_mul, map_poly_smul,
    ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
  rfl

private theorem map_eval_C {m n : Type*} (M : Matrix m n K) (z : K) :
    M.map ((evalRingHom z).comp C) = M := by
  ext; simp

theorem eval_transferDenom (z : K) :
    F.transferDenom.eval z = (1 - z • F.stateMatrix).det := by
  simpa only [coe_evalRingHom, eval_X, map_eval_C] using
    F.map_transferDenom (evalRingHom z)

@[simp] theorem eval_zero_transferDenom : F.transferDenom.eval 0 = 1 := by
  simp [eval_transferDenom]

theorem eval_one_transferDenom : F.transferDenom.eval 1 = (1 - F.stateMatrix).det := by
  simp [eval_transferDenom]

theorem transferDenom_ne_zero : F.transferDenom ≠ 0 := by
  intro h
  simpa [h] using F.eval_zero_transferDenom

/-- Regularity at any point where the common denominator survives, for the
reduced denominators of every individual rational entry. -/
theorem rationalTransfer_regularAt {z : K} (hz : F.transferDenom.eval z ≠ 0) (o : O) (i : I) :
    (F.rationalTransfer o i).denom.eval z ≠ 0 := by
  obtain ⟨d, hd⟩ := RatFunc.denom_div_dvd (F.transferNumer o i) F.transferDenom
  intro hr
  apply hz
  change (algebraMap K[X] (RatFunc K) (F.transferNumer o i) /
    algebraMap K[X] (RatFunc K) F.transferDenom).denom.eval z = 0 at hr
  rw [hd, eval_mul, hr, zero_mul]

theorem rationalTransfer_regular_zero (o : O) (i : I) :
    (F.rationalTransfer o i).denom.eval 0 ≠ 0 :=
  F.rationalTransfer_regularAt (by simp) o i

theorem rationalTransfer_regular_one (h : F.Regular) (o : O) (i : I) :
    (F.rationalTransfer o i).denom.eval 1 ≠ 0 :=
  F.rationalTransfer_regularAt (by rwa [eval_one_transferDenom]) o i

/-- Evaluation of the nonreduced common-denominator expression is valid at
all regular points of the state pencil. -/
theorem eval_rationalTransfer_entry {z : K} (hz : F.transferDenom.eval z ≠ 0)
    (o : O) (i : I) :
    RatFunc.eval (RingHom.id K) z (F.rationalTransfer o i) =
      (F.transferNumer o i).eval z / F.transferDenom.eval z := by
  have h := (RatFunc.num_mul_eq_mul_denom_iff F.transferDenom_ne_zero).mpr
    (show F.rationalTransfer o i = _ from rfl)
  have he := congrArg (eval z) h
  simp only [eval_mul] at he
  change (F.rationalTransfer o i).num.eval z / (F.rationalTransfer o i).denom.eval z = _
  exact (div_eq_div_iff (F.rationalTransfer_regularAt hz o i) hz).mpr he

/-- A solution of the delayed state equations, over any commutative target
ring, gives the same polynomial transfer after clearing the common denominator.
In particular the target ring may be the formal power series ring. -/
theorem clear_transfer_of_stateEquation (φ : K[X] →+* R) (V : Matrix (Fin s) I R)
    (hV : F.statePencil.map φ * V = φ X • F.inputMatrix.map (φ.comp C)) :
    φ F.transferDenom •
      (F.readInput.map (φ.comp C) + F.readState.map (φ.comp C) * V) =
        F.transferNumer.map φ := by
  rw [F.map_transferNumer, ← hV, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ V,
    Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_add]
  have hdet : φ F.transferDenom = (F.statePencil.map φ).det :=
    φ.map_det F.statePencil
  rw [hdet]

section Field

variable {L : Type*} [Field L]

/-- The normalized numerator is the resolvent formula of the manuscript
whenever the denominator is nonzero. -/
theorem normalized_transferNumer (φ : K[X] →+* L) (h : φ F.transferDenom ≠ 0) :
    (φ F.transferDenom)⁻¹ • F.transferNumer.map φ =
      F.readInput.map (φ.comp C) + F.readState.map (φ.comp C) *
        (F.statePencil.map φ)⁻¹ * (φ X • F.inputMatrix.map (φ.comp C)) := by
  have hdet : φ F.transferDenom = (F.statePencil.map φ).det :=
    φ.map_det F.statePencil
  rw [F.map_transferNumer, smul_add, smul_smul, inv_mul_cancel₀ h, one_smul,
    Matrix.inv_def, Ring.inverse_eq_inv, ← hdet, Matrix.mul_smul (F.readState.map (φ.comp C)) _ _, Matrix.smul_mul]

/-- The pencil has nonzero determinant over the rational function field,
including when its specialization at one is singular. -/
theorem det_rational_statePencil_ne_zero :
    (1 - (RatFunc.X : RatFunc K) • F.stateMatrix.map RatFunc.C).det ≠ 0 := by
  let φ := algebraMap K[X] (RatFunc K)
  have h := F.map_transferDenom φ
  have hc : φ.comp C = (RatFunc.C : K →+* RatFunc K) := by ext; simp [φ]
  rw [hc] at h
  exact h ▸ RatFunc.algebraMap_ne_zero F.transferDenom_ne_zero

/-- Identity of matrices over the rational function field. -/
theorem rationalTransfer_eq_resolvent :
    F.rationalTransfer = F.readInput.map RatFunc.C + F.readState.map RatFunc.C *
      (1 - (RatFunc.X : RatFunc K) • F.stateMatrix.map RatFunc.C)⁻¹ *
        ((RatFunc.X : RatFunc K) • F.inputMatrix.map RatFunc.C) := by
  let φ := algebraMap K[X] (RatFunc K)
  have hφ : φ F.transferDenom ≠ 0 := RatFunc.algebraMap_ne_zero F.transferDenom_ne_zero
  have h := F.normalized_transferNumer φ hφ
  rw [F.map_statePencil] at h
  have hc : φ.comp C = (RatFunc.C : K →+* RatFunc K) := by ext; simp [φ]
  rw [hc] at h
  calc
    _ = (φ F.transferDenom)⁻¹ • F.transferNumer.map φ := by
      ext; simp [rationalTransfer, φ, div_eq_mul_inv, mul_comm]
    _ = _ := h

/-- The delayed rational transfer evaluated at any regular scalar delay. -/
theorem eval_rationalTransfer {z : K} (hz : F.transferDenom.eval z ≠ 0) :
    F.rationalTransfer.map (RatFunc.eval (RingHom.id K) z) =
      F.readInput + F.readState * (1 - z • F.stateMatrix)⁻¹ * (z • F.inputMatrix) := by
  have h := F.normalized_transferNumer (evalRingHom z) hz
  rw [F.map_statePencil] at h
  simp only [map_eval_C, coe_evalRingHom, eval_X] at h
  convert h using 1
  ext o i
  simp [eval_rationalTransfer_entry F hz, div_eq_mul_inv, mul_comm]

@[simp] theorem eval_zero_rationalTransfer :
    F.rationalTransfer.map (RatFunc.eval (RingHom.id K) 0) = F.readInput := by
  simp [F.eval_rationalTransfer (z := 0) (by simp)]

theorem eval_one_rationalTransfer (h : F.Regular) :
    F.rationalTransfer.map (RatFunc.eval (RingHom.id K) 1) = F.matrix := by
  simp [F.eval_rationalTransfer (z := 1) (by rwa [eval_one_transferDenom]), matrix]

end Field

end
end Feedback

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/Feedback/WalkCount.lean
section

/-!
# Short-walk supports in a binary feedback system

All tensor slots share one delay variable. A first slot that has reached an input
fixes its column label and disappears without consuming a bit. Visiting a state
consumes one bit and selects one of two predecessors. Induction on total degree
and number of slots therefore counts endpoints without encoding the individual
walk lengths, even when the state graph has cycles.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators Classical

namespace Feedback

noncomputable section

open PowerSeries

variable {K I O : Type*} [Field K] {s : ℕ} (F : Feedback K I O s)

/-- Coefficient of the signal on a wire, with one delay charged at every state. -/
def signalCoeff : ℕ → I ⊕ Fin s → I → K
  | 0, .inl a, x => if a = x then 1 else 0
  | 0, .inr _, _ => 0
  | _ + 1, .inl _, _ => 0
  | n + 1, .inr a, x => (F.equation a).eval (fun w => signalCoeff n w x)

/-- Formal transfer to an individual input or state wire. -/
def signalSeries (p : I ⊕ Fin s) (x : I) : PowerSeries K :=
  PowerSeries.mk (fun n => F.signalCoeff n p x)

@[simp] theorem signalSeries_input (a x : I) :
    F.signalSeries (.inl a) x = if a = x then 1 else 0 := by
  ext n
  cases n <;> by_cases h : a = x <;> simp [signalSeries, signalCoeff, h, PowerSeries.coeff_one]

theorem signalSeries_state (a : Fin s) (x : I) :
    F.signalSeries (.inr a) x = X *
      (C (F.equation a).leftCoeff * F.signalSeries (F.equation a).left x +
       C (F.equation a).rightCoeff * F.signalSeries (F.equation a).right x) := by
  ext n
  cases n with
  | zero => simp [signalSeries, signalCoeff]
  | succ n => simp [signalSeries, signalCoeff, BinaryGate.eval, coeff_succ_X_mul, coeff_C_mul]

/-- The output transfer as a matrix of power series at delay zero. -/
def delaySeries (o : O) (x : I) : PowerSeries K :=
  match F.output o with
  | .zero => 0
  | .scaled c p => C c * F.signalSeries p x

/-- A coefficient row tested on the state registers evaluates the chosen predecessor
when it is a state, and gives zero when it is an input. -/
private theorem statePart {W Z : Type*} [Fintype Z] [DecidableEq (W ⊕ Z)] (w : W ⊕ Z) (c : K) (v : Z → K) :
    ∑ a, Pi.single (M := fun _ => K) w c (.inr a) * v a =
      Sum.elim (fun _ => 0) (fun a => c * v a) w := by
  classical
  cases w with
  | inl i => simp
  | inr a => simp [Pi.single_apply, ite_mul]

private theorem oneStateCoeff (a : Fin s) (x : I) :
    F.signalCoeff 1 (.inr a) x = F.inputMatrix a x := by
  let _ : DecidableEq (I ⊕ Fin s) := Classical.decEq _
  simp only [signalCoeff, BinaryGate.eval, inputMatrix, gateRow, Pi.add_apply]
  let g := F.equation a
  change g.leftCoeff * F.signalCoeff 0 g.left x + g.rightCoeff * F.signalCoeff 0 g.right x =
    Pi.single (M := fun _ => K) g.left g.leftCoeff (.inl x) + Pi.single (M := fun _ => K) g.right g.rightCoeff (.inl x)
  have h (w : I ⊕ Fin s) (v : K) :
      v * F.signalCoeff 0 w x = Pi.single (M := fun _ => K) w v (.inl x) := by
    cases w <;> simp [signalCoeff, Pi.single_apply, eq_comm, mul_ite]
  rw [h, h]

/-- The coefficient obtained after visiting `n+1` states is the usual matrix walk
sum, including repeated state visits. -/
theorem signalCoeff_state (n : ℕ) (a : Fin s) (x : I) :
    F.signalCoeff (n + 1) (.inr a) x = (F.stateMatrix ^ n * F.inputMatrix) a x := by
  classical
  let _ : DecidableEq (I ⊕ Fin s) := Classical.decEq _
  induction n generalizing a with
  | zero => simpa using F.oneStateCoeff a x
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    simp only [signalCoeff, BinaryGate.eval, stateMatrix, gateRow, Pi.add_apply]
    let g := F.equation a
    let v (b : Fin s) := (F.stateMatrix ^ n * F.inputMatrix) b x
    change g.leftCoeff * F.signalCoeff (n + 1) g.left x +
        g.rightCoeff * F.signalCoeff (n + 1) g.right x =
      ∑ b, (Pi.single (M := fun _ => K) g.left g.leftCoeff (.inr b) + Pi.single (M := fun _ => K) g.right g.rightCoeff (.inr b)) * v b
    simp_rw [add_mul, Finset.sum_add_distrib, statePart]
    have h (w : I ⊕ Fin s) (c : K) : c * F.signalCoeff (n + 1) w x =
        Sum.elim (fun _ => 0) (fun b => c * v b) w := by
      cases w with
      | inl a => simp [signalCoeff]
      | inr b => exact congrArg (c * ·) (ih b)
    rw [h, h]

/-- The direct term of the delay transfer is the input-to-output readout matrix. -/
theorem coeff_zero_delaySeries (o : O) (x : I) :
    PowerSeries.coeff 0 (F.delaySeries o x) = F.readInput o x := by
  cases h : F.output o with
  | zero => simp [delaySeries, h, readInput, readRow]
  | scaled c w =>
    cases w <;> simp [delaySeries, h, readInput, readRow, signalSeries, signalCoeff,
      coeff_C_mul, Pi.single_apply, eq_comm, mul_ite]

/-- The positive-degree transfer coefficients are `E C^n T` for degree `n+1`. -/
theorem coeff_succ_delaySeries (n : ℕ) (o : O) (x : I) :
    PowerSeries.coeff (n + 1) (F.delaySeries o x) =
      (F.readState * F.stateMatrix ^ n * F.inputMatrix) o x := by
  let _ : DecidableEq (I ⊕ Fin s) := Classical.decEq _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  cases h : F.output o with
  | zero => simp [delaySeries, h, readState, readRow]
  | scaled c w =>
    simp only [delaySeries, h, coeff_C_mul, signalSeries, coeff_mk, readState, readRow]
    rw [statePart w c (fun a => (F.stateMatrix ^ n * F.inputMatrix) a x)]
    cases w with
    | inl a => simp [signalCoeff]
    | inr a => simp [F.signalCoeff_state]

/-- Tensor entry of the signals selected in a tuple, in the common variable. -/
def signalProduct {j : ℕ} (p : Fin j → I ⊕ Fin s) (x : Fin j → I) : PowerSeries K :=
  ∏ a, F.signalSeries (p a) (x a)

private theorem product_cons {j : ℕ} (p : I ⊕ Fin s) (ps : Fin j → I ⊕ Fin s)
    (x : Fin (j + 1) → I) :
    F.signalProduct (Fin.cons p ps) x = F.signalSeries p (x 0) * F.signalProduct ps (Fin.tail x) := by
  simp [signalProduct, Fin.prod_univ_succ, Fin.tail]

variable [Fintype I]

/-- Input tuples supporting one total degree at the indicated tuple of signals. -/
def walkSupport (n : ℕ) {j : ℕ} (p : Fin j → I ⊕ Fin s) : Finset (Fin j → I) :=
  Finset.univ.filter fun x => PowerSeries.coeff n (F.signalProduct p x) ≠ 0

private theorem mem_walkSupport (n : ℕ) {j : ℕ} (p : Fin j → I ⊕ Fin s) (x : Fin j → I) :
    x ∈ F.walkSupport n p ↔ PowerSeries.coeff n (F.signalProduct p x) ≠ 0 := by
  simp [walkSupport]

/-- For arbitrary starting signals, all tuples of walks with total length `n` have
at most `2^n` different tuples of endpoints with nonzero coefficients. -/
theorem card_walkSupport (n j : ℕ) (p : Fin j → I ⊕ Fin s) :
    (F.walkSupport n p).card ≤ 2 ^ n := by
  classical
  cases j with
  | zero =>
    exact (Finset.card_le_univ _).trans (by simp; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
  | succ j =>
    let ps := Fin.tail p
    have hp : Fin.cons (p 0) ps = p := Fin.cons_self_tail p
    cases he : p 0 with
    | inl a =>
      have hsub : F.walkSupport n p ⊆
          (F.walkSupport n ps).image (fun xs => Fin.cons a xs) := by
        intro x hx
        have h := (F.mem_walkSupport _ _ _).mp hx
        rw [← hp, he, F.product_cons, F.signalSeries_input] at h
        by_cases ha : a = x 0
        · rw [ite_eq_left ha, one_mul] at h
          exact Finset.mem_image.mpr ⟨Fin.tail x, (F.mem_walkSupport _ _ _).mpr h,
            ha ▸ Fin.cons_self_tail x⟩
        · simp [ha] at h
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (card_walkSupport n j ps))
    | inr a =>
      let g := F.equation a
      cases n with
      | zero =>
        have he' : F.walkSupport 0 p = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have h := (F.mem_walkSupport _ _ _).mp hx
          rw [← hp, he, F.product_cons, F.signalSeries_state, mul_assoc,
            coeff_zero_X_mul] at h
          exact h rfl
        simp [he']
      | succ n =>
        let l : Fin (j + 1) → I ⊕ Fin s := Fin.cons g.left ps
        let r : Fin (j + 1) → I ⊕ Fin s := Fin.cons g.right ps
        have hsub : F.walkSupport (n + 1) p ⊆ F.walkSupport n l ∪ F.walkSupport n r := by
          intro x hx
          by_contra! hneg
          rw [Finset.mem_union, not_or] at hneg
          have hl : PowerSeries.coeff n (F.signalProduct l x) = 0 := by
            simpa [F.mem_walkSupport] using hneg.1
          have hr : PowerSeries.coeff n (F.signalProduct r x) = 0 := by
            simpa [F.mem_walkSupport] using hneg.2
          have h := (F.mem_walkSupport _ _ _).mp hx
          rw [← hp, he, F.product_cons, F.signalSeries_state, mul_assoc, coeff_succ_X_mul,
            add_mul, mul_assoc, mul_assoc, map_add, coeff_C_mul, coeff_C_mul] at h
          rw [← F.product_cons, ← F.product_cons] at h
          apply h
          change g.leftCoeff * PowerSeries.coeff n (F.signalProduct l x) +
              g.rightCoeff * PowerSeries.coeff n (F.signalProduct r x) = 0
          simp [hl, hr]
        calc
          _ ≤ (F.walkSupport n l ∪ F.walkSupport n r).card := Finset.card_le_card hsub
          _ ≤ (F.walkSupport n l).card + (F.walkSupport n r).card := Finset.card_union_le _ _
          _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add
            (card_walkSupport n (j + 1) l) (card_walkSupport n (j + 1) r)
          _ = _ := by rw [pow_succ]; omega
termination_by (n, j)

/-- Columns where the degree-`n` coefficient of the tensor power is nonzero
in this row of output selections. -/
def outputSupport (n : ℕ) {j : ℕ} (row : Fin j → O) : Finset (Fin j → I) :=
  Finset.univ.filter fun x => PowerSeries.coeff n (∏ t, F.delaySeries (row t) (x t)) ≠ 0

/-- The small-price walk bound for actual circuit readouts, including free zero outputs,
repeated reads and arbitrary scaling. -/
theorem card_outputSupport (n j : ℕ) (row : Fin j → O) :
    (F.outputSupport n row).card ≤ 2 ^ n := by
  classical
  by_cases hzero : ∃ t, F.output (row t) = .zero
  · obtain ⟨t, ht⟩ := hzero
    have h : F.outputSupport n row = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x
      have hz : (∏ a, F.delaySeries (row a) (x a)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) (by simp [delaySeries, ht])
      simp [outputSupport, hz]
    simp [h]
  · have hscaled (a : Fin j) : ∃ c p, F.output (row a) = .scaled c p := by
      cases he : F.output (row a) with
      | zero => exact (hzero ⟨a, he⟩).elim
      | scaled c p => exact ⟨c, p, rfl⟩
    choose c p hp using hscaled
    apply (Finset.card_le_card (s := F.outputSupport n row) (t := F.walkSupport n p) ?_).trans
      (F.card_walkSupport n j p)
    intro x hx
    have hprod : (∏ a, F.delaySeries (row a) (x a)) =
        PowerSeries.C (R := K) (∏ a, c a) * F.signalProduct p x := by
      simp [delaySeries, hp, Finset.prod_mul_distrib, map_prod, signalProduct]
    rw [F.mem_walkSupport]
    simp only [outputSupport, Finset.mem_filter, Finset.mem_univ, true_and, hprod,
      PowerSeries.coeff_C_mul] at hx
    exact right_ne_zero_of_mul hx

end
end Feedback

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/FeedbackReindex.lean
section

/-! # Relabeling and scaling in the feedback model

Permuting the input and output labels and scaling their coordinates preserves
the bound on the number of feedback states.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable {K I O I' O' : Type*} [Field K] {s : ℕ}

private def scaledReindex (M : Matrix O I K) (eo : O ≃ O') (ei : I ≃ I')
    (b : O' → K) (a : I' → K) : Matrix O' I' K :=
  Matrix.of fun o i => b o * M (eo.symm o) (ei.symm i) * a i

namespace Feedback

private def gateSubst {W V : Type*} (g : BinaryGate K W) (e : W ≃ V) (a : V → K) :
    BinaryGate K V :=
  g.rewire fun w => (a (e w), e w)

private def readSubst {W V : Type*} (r : Readout K W) (e : W ≃ V) (a : V → K) (b : K) :
    Readout K V :=
  r.rewire b fun w => (a (e w), e w)

private theorem gateRow_subst {W V : Type*} (g : BinaryGate K W) (e : W ≃ V)
    (a : V → K) (v : V) : gateRow (gateSubst g e a) v = gateRow g (e.symm v) * a v := by
  classical
  obtain ⟨w,rfl⟩ := e.surjective v
  simp only [gateRow, gateSubst, BinaryGate.rewire, Pi.add_apply, Pi.single_apply, Equiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq, add_mul]
  split_ifs <;> simp_all

private theorem readRow_subst {W V : Type*} (r : Readout K W) (e : W ≃ V)
    (a : V → K) (b : K) (v : V) :
    readRow (readSubst r e a b) v = b * readRow r (e.symm v) * a v := by
  classical
  obtain ⟨w,rfl⟩ := e.surjective v
  cases r with
  | zero => simp [readSubst, Readout.rewire, readRow]
  | scaled c z => by_cases h : w = z <;>
      simp [readSubst, Readout.rewire, readRow, h]

private def scaled (F : Feedback K I O s) (eo : O ≃ O') (ei : I ≃ I')
    (b : O' → K) (a : I' → K) : Feedback K I' O' s where
  equation j := gateSubst (F.equation j) (ei.sumCongr (Equiv.refl _)) (Sum.elim a fun _ => 1)
  output o := readSubst (F.output (eo.symm o)) (ei.sumCongr (Equiv.refl _)) (Sum.elim a fun _ => 1) (b o)

variable (F : Feedback K I O s) (eo : O ≃ O') (ei : I ≃ I') (b : O' → K) (a : I' → K)

private theorem state_scaled : (scaled F eo ei b a).stateMatrix = F.stateMatrix := by
  ext i j
  simp [stateMatrix, scaled, gateRow_subst]

private theorem matrix_scaled : (scaled F eo ei b a).matrix = scaledReindex F.matrix eo ei b a := by
  ext o i
  unfold matrix scaledReindex
  rw [state_scaled]
  simp only [Matrix.add_apply, Matrix.mul_apply, inputMatrix, readInput, readState,
    scaled, readRow_subst, gateRow_subst, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr, mul_one,
    Matrix.of_apply]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end Feedback

/-- Independent relabelings and coordinate scalings keep the exact feedback-state budget. -/
theorem FeedbackAtMost.scaledReindex {M : Matrix O I K} {S : ℕ} (h : FeedbackAtMost M S)
    (eo : O ≃ O') (ei : I ≃ I') (b : O' → K) (a : I' → K) :
    FeedbackAtMost (Matrix.of fun o i => b o * M (eo.symm o) (ei.symm i) * a i) S := by
  obtain ⟨s, hs, F, hf, rfl⟩ := h
  exact ⟨s, hs, F.scaled eo ei b a, by simpa [Feedback.Regular, Feedback.state_scaled] using hf,
    F.matrix_scaled eo ei b a⟩

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/FeedbackBorderReindex.lean
section

/-! # Changes of coordinates in the geometric feedback model

The pullback of a polynomial equation by a scaled permutation is again polynomial.
Consequently each Zariski-closed feedback bound survives index permutations and
nonzero coordinate scalings.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix MvPolynomial
noncomputable section

variable {K I O I' O' : Type*} [Field K]

private theorem eval_scale_rename {L : Type*} [Field L] (f : O' × I' → O × I)
    (b : O' → L) (a : I' → L) (v : O × I → L) (p : MvPolynomial (O' × I') L) :
    eval v (bind₁ (fun ij => C (b ij.1) * X (f ij) * C (a ij.2)) p) =
      eval (fun ij => b ij.1 * v (f ij) * a ij.2) p := by
  change eval₂Hom (RingHom.id L) v _ = _
  rw [eval₂Hom_bind₁]
  simp only [map_mul, eval₂Hom_C, eval₂Hom_X', RingHom.id_apply]
  rfl

/-- Scaling matrix rows and columns and reindexing them preserves the state bound in closure. -/
theorem GeometricBorderAtMost.scaledReindex {M : Matrix O I K} {s : ℕ}
    (h : GeometricBorderAtMost M s) (eo : O ≃ O') (ei : I ≃ I') (b : O' → K) (a : I' → K) :
    GeometricBorderAtMost (Matrix.of fun o i => b o * M (eo.symm o) (ei.symm i) * a i) s := by
  intro p hp
  let b' : O' → AlgebraicClosure K := fun o => algebraMap K (AlgebraicClosure K) (b o)
  let a' : I' → AlgebraicClosure K := fun i => algebraMap K (AlgebraicClosure K) (a i)
  let f : O' × I' → O × I := fun ij => (eo.symm ij.1, ei.symm ij.2)
  let q := bind₁ (fun ij => C (b' ij.1) * X (f ij) * C (a' ij.2)) p
  have hq (A : Matrix O I (AlgebraicClosure K)) (hA : FeedbackAtMost A s) :
      eval (fun ij => A ij.1 ij.2) q = 0 := by
    dsimp only [q]
    rw [eval_scale_rename]
    exact hp (Matrix.of fun o i => b' o * A (eo.symm o) (ei.symm i) * a' i) (hA.scaledReindex eo ei b' a')
  have he := h q hq
  dsimp only [q] at he
  rw [eval_scale_rename] at he
  simpa only [b', a', f, Matrix.of_apply, map_mul] using he

theorem GeometricBorderAtMost.reindex {M : Matrix O I K} {s : ℕ}
    (h : GeometricBorderAtMost M s) (eo : O ≃ O') (ei : I ≃ I') :
    GeometricBorderAtMost (Matrix.reindex eo ei M) s := by
  have he : Matrix.reindex eo ei M =
      Matrix.of (fun o i => (1 : K) * M (eo.symm o) (ei.symm i) * 1) := by
    ext o i
    simp [Matrix.reindex]
  rw [he]
  exact h.scaledReindex eo ei (fun _ => 1) (fun _ => 1)

theorem GeometricBorderAtMost.smul {M : Matrix O I K} {s : ℕ}
    (h : GeometricBorderAtMost M s) (z : K) : GeometricBorderAtMost (z • M) s := by
  have he : z • M = Matrix.of (fun o i => z * M o i * 1) := by ext; simp
  rw [he]
  exact h.scaledReindex (Equiv.refl _) (Equiv.refl _) (fun _ => z) (fun _ => 1)

/-- Reindexing by bijections preserves geometric border membership in both directions. -/
theorem geometricBorderAtMost_reindex_iff (M : Matrix O I K) (s : ℕ)
    (eo : O ≃ O') (ei : I ≃ I') :
    GeometricBorderAtMost (Matrix.reindex eo ei M) s ↔ GeometricBorderAtMost M s :=
  ⟨fun h => by simpa using h.reindex eo.symm ei.symm, fun h => h.reindex eo ei⟩

/-- Uniform nonzero scaling is free even for geometric border. -/
theorem geometricBorderAtMost_smul_iff (M : Matrix O I K) (s : ℕ)
    {z : K} (hz : z ≠ 0) : GeometricBorderAtMost (z • M) s ↔ GeometricBorderAtMost M s :=
  ⟨fun h => by simpa [smul_smul, hz] using h.smul z⁻¹, fun h => h.smul z⟩

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/GroupReindex.lean
section

/-! # Transport of a finite Fourier problem along a group isomorphism -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [Field K]

/-- Reindex the characters by precomposing with the inverse group isomorphism. -/
def characterGroupEquiv (e : G ≃+ H) : Character G K ≃ Character H K :=
  (AddEquiv.toMultiplicative e).monoidHomCongrLeftEquiv

/-- Reindexing both the characters and the arguments transports the whole character table. -/
theorem reindex_fourierMatrix (e : G ≃+ H) :
    Matrix.reindex (characterGroupEquiv (K := K) e) e.toEquiv (fourierMatrix G K) =
      fourierMatrix H K := by
  ext χ h
  change (χ (Multiplicative.ofAdd (e (e.symm h))) : K) = _
  rw [e.apply_symm_apply]
  rfl

variable [Fintype G] [Fintype H]

/-- Both the group exponent and the order defining admissibility are isomorphism invariant. -/
theorem Admissible.of_groupEquiv (h : Admissible G K) (e : G ≃+ H) : Admissible H K := by
  rwa [Admissible, ← Fintype.card_congr e.toEquiv, ← AddMonoid.exponent_eq_of_addEquiv e]

omit [Fintype G] [Fintype H] in
/-- Geometric border feedback complexity of the Fourier matrix is independent of its
chosen presentation as a finite group. -/
theorem border_fourierMatrix_of_groupEquiv (e : G ≃+ H) {S : ℕ}
    (h : GeometricBorderAtMost (fourierMatrix G K) S) :
    GeometricBorderAtMost (fourierMatrix H K) S := by
  rw [← reindex_fourierMatrix (K := K) e]
  exact h.reindex _ _

end FiniteFourier
end LinearAlgebra
end OAI

end

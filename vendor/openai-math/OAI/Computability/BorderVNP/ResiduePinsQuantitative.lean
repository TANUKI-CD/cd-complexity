-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeISAOwnedDigits
import OAI.Computability.BorderVNP.BranchChartIndependent
import OAI.Computability.BorderVNP.CubeLabelISAPassImage
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.Computability.BorderVNP.ResiduePinsBranch
import OAI.Computability.BorderVNP.CrossingSplitRate

-- OAI/Computability/BorderVNP/BranchPoleRatioEliminant.lean
section

/-! # A bounded eliminant for a rational function on a finite parameter fiber

Apply the Macaulay minor to the equations obtained by adjoining the inverse of
the denominator. The bidegree bound is uniform in the number of fiber equations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- A nonzero bivariate equation for every defined value of the rational function on the
fiber over `φ`, with separate bounds in the value variable and the base parameter. -/
theorem defined_fiber_ratio_eliminant {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hfin : {x : Fin h → L | (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0}.Finite) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  obtain ⟨Q, hQ, hW, ht, he⟩ := generic_fiber_eliminant φ (ratioSystem g A B) (by omega : 3 ≤ d+1)
    (ratioSystem_totalDegree_le g A B hg hA hB) (ratioSystem_Wdegree_le g A B)
    (ratioSystem_tdegree_le g A B hgt hAt hBt) (finite_ratioSystem_parameters_of_domain φ g A B hfin)
  refine ⟨Q, hQ, hW, ht, fun x hx hden => ?_⟩
  obtain ⟨y, hy⟩ := (ratioSystem_solution_iff φ _ g A B).2 ⟨x, hx, hden, rfl⟩
  exact he _ y hy

/-- A nonzero bivariate equation for every defined value of the rational function on the
fiber over `φ`, with separate bounds in the value variable and the base parameter. -/
theorem finite_fiber_ratio_eliminant {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hfin : {x : Fin h → L | ∀ i, eval₂ φ x (g i) = 0}.Finite) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  exact defined_fiber_ratio_eliminant φ g A B hd hg hA hB hgt hAt hBt
    (hfin.subset fun _ h => h.1)

/-- A bounded eliminant when every point where the ratio is defined is a simple root.
Singular components of the cleared equations can have arbitrary dimension. -/
theorem nonsingular_fiber_ratio_eliminant {K L : Type*} [Field K] [Field L] [IsAlgClosed L]
    {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : Fin h → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hsimple : ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
      (Matrix.of fun i j => eval₂ φ x (pderiv j (g i))).det ≠ 0) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  apply defined_fiber_ratio_eliminant φ g A B hd hg hA hB hgt hAt hBt
  apply (finite_nonsingular_roots (fun i => map φ (g i))).subset
  intro x hx
  refine ⟨fun i => ?_, ?_⟩
  · simpa only [← eval₂_eq_eval_map] using hx.1 i
  · simpa only [pderiv_map, ← eval₂_eq_eval_map] using hsimple x hx.1 hx.2

/-- The equation produced over the geometric fiber holds in the arithmetic function
field itself, by injectivity of its embedding in the algebraic closure. -/
theorem nonsingular_fiber_ratio_eliminant_over_field {K L : Type*} [Field K] [Field L]
    {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : Fin h → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hsimple : let ψ := (algebraMap L (AlgebraicClosure L)).comp φ
      ∀ x : Fin h → AlgebraicClosure L, (∀ i, eval₂ ψ x (g i) = 0) → eval₂ ψ x B ≠ 0 →
        (Matrix.of fun i j => eval₂ ψ x (pderiv j (g i))).det ≠ 0) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  let incl := algebraMap L (AlgebraicClosure L)
  obtain ⟨Q, hQ, hW, ht, hr⟩ := nonsingular_fiber_ratio_eliminant (incl.comp φ)
    g A B hd hg hA hB hgt hAt hBt hsimple
  refine ⟨Q, hQ, hW, ht, fun x hx hb => incl.injective ?_⟩
  have he (p : MvPolynomial (Fin h) (Polynomial K)) :
      eval₂ (incl.comp φ) (incl ∘ x) p = incl (eval₂ φ x p) :=
    (eval₂_comp_left incl φ x p).symm
  have hr' := hr (incl ∘ x) (fun i => (he _).trans ((congrArg incl (hx i)).trans (map_zero _)))
    (by rw [he]; exact (map_ne_zero_iff _ incl.injective).2 hb)
  rwa [Polynomial.hom_eval₂, map_div₀, ← he, ← he, map_zero]

/-- A polynomial exponent bounds the value-degree cutoff when the input degree has
at most `b+1` bits. The extra variable is the inverse of the denominator. -/
theorem ratioEliminant_width_le {h d b : ℕ} (hd : d ≤ 2 ^ b) :
    eliminantWidth (h+1) (d+1) ≤ 2 ^ (((b+2) * (4*(h+3)) + 2) * (h+1)) := by
  let k := 4 * (h+3)
  have h₁ : d+1 ≤ 2 ^ (b+1) := by rw [pow_succ]; have := Nat.two_pow_pos b; omega
  have h₂ : 2*(d+1) ≤ 2 ^ (b+2) := by rw [pow_succ' 2 (b+1)]; omega
  have hm : (2*(d+1))^k ≤ 2 ^ ((b+2)*k) := by
    rw [pow_mul 2 (b+2) k]
    exact Nat.pow_le_pow_left h₂ _
  have hn : d+1 ≤ 2 ^ ((b+2)*k) := by
    have hpos : 1 ≤ k := by dsimp [k]; omega
    exact h₁.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hpos]))
  have hbase : (2*(d+1))^k + (d+1) + 1 ≤ 2 ^ ((b+2)*k + 2) := by
    rw [pow_add]
    have := Nat.two_pow_pos ((b+2)*k)
    omega
  rw [pow_mul]
  exact Nat.pow_le_pow_left hbase _

/-- The parameter-degree cutoff also has polynomial bit length, including the input
parameter degree factor in the Macaulay determinant. -/
theorem ratioEliminant_parameterDegree_le {h d e b : ℕ} (hd : d ≤ 2 ^ b) (he : e ≤ 2 ^ b) :
    eliminantWidth (h+1) (d+1) * e ≤ 2 ^ ((((b+2) * (4*(h+3)) + 2) * (h+1)) + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul (ratioEliminant_width_le hd) he

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveBoxEliminants.lean
section

/-! # Bounded eliminants for all the coordinate functions and box tests

The denominator always contains the Jacobian. Its nonvanishing removes the
singular components before elimination. Coordinate eliminants use `xᵢJ/J`,
and box eliminants use the explicitly cleared `tʲxᵅ/J`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial ResidueBox Residue.JetRing

variable {E L : Type*} [Field E] [Field L] {h : ℕ}

private theorem chart_ratio_eliminant (φ : Polynomial E →+* L)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (A U : MvPolynomial (Option (Fin h)) E)
    (d : ℕ) (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d)
    (hA : A.totalDegree ≤ d) (hB : (U * boxJacobian g).totalDegree ≤ d) (x : Fin h → L)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0)
    (hden : eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (U * boxJacobian g) ≠ 0) :
    let v := eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x)
    ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ k, (Q.coeff k).natDegree ≤ eliminantWidth (h+1) (d+1) * d) ∧
      Q.eval₂ φ (v A / v (U * boxJacobian g)) = 0 := by
  let T := optionEquivRight E (Fin h)
  let B := U * boxJacobian g
  let ψ := (algebraMap L (AlgebraicClosure L)).comp φ
  have simple (y : Fin h → AlgebraicClosure L) (hy : eval₂ ψ y (T B) ≠ 0) :
      (Matrix.of fun i j => eval₂ ψ y (pderiv j (T (g i)))).det ≠ 0 := by
    let v := eval₂Hom (ψ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (ψ Polynomial.X) y)
    have hden' : v (U * boxJacobian g) ≠ 0 :=
      fun hz => hy ((eval_parameter_coefficients ψ y B).trans hz)
    rw [map_mul, eval_boxJacobian] at hden'
    have e : (Matrix.of fun i j => eval₂ ψ y (pderiv j (T (g i)))) =
        chartJacobian (ψ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (ψ Polynomial.X) y) g := by
      ext i j
      rw [Matrix.of_apply, parameter_pderiv, eval_parameter_coefficients]
      rfl
    rw [e]
    exact right_ne_zero_of_mul hden'
  obtain ⟨Q, hQ, hW, hD, ha⟩ := nonsingular_fiber_ratio_eliminant_over_field φ (fun i => T (g i))
    (T A) (T B) hd (fun i => (parameter_totalDegree_le _).trans (hg i))
    ((parameter_totalDegree_le A).trans hA) ((parameter_totalDegree_le B).trans hB)
    (fun i m => (parameter_coeff_natDegree_le _ m).trans (hg i))
    (fun m => (parameter_coeff_natDegree_le A m).trans hA)
    (fun m => (parameter_coeff_natDegree_le B m).trans hB) (fun y _ => simple y)
  refine ⟨Q, hQ, hW, hD, ?_⟩
  have hAx := ha x (fun i => (eval_parameter_coefficients φ x (g i)).trans (hx i))
    (fun e => hden ((eval_parameter_coefficients φ x B).symm.trans e))
  rwa [eval_parameter_coefficients φ x A, eval_parameter_coefficients φ x B] at hAx

/-- The affine coordinates of a nonsingular solution satisfy bivariate
eliminants with bounded degrees in both the coordinate and the parameter. -/
theorem chart_coordinate_eliminants (φ : Polynomial E →+* L)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (d : ℕ) (hd : 2 ≤ d)
    (hS : (∑ j, (g j).totalDegree) + 1 ≤ d) (x : Fin h → L)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C)
      (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0)
    (hJ : eval₂Hom (φ.comp Polynomial.C)
      (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (boxJacobian g) ≠ 0) :
    ∀ i : Fin h, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ k, (Q.coeff k).natDegree ≤ eliminantWidth (h+1) (d+1) * d) ∧
      Q.eval₂ φ (x i) = 0 := by
  intro i
  let A := X (some i) * boxJacobian g
  have hg (j) : (g j).totalDegree ≤ d := (Finset.single_le_sum
    (fun l _ => Nat.zero_le (g l).totalDegree) (Finset.mem_univ j)).trans (Nat.le_succ _ |>.trans hS)
  have hA : A.totalDegree ≤ d := (totalDegree_mul ..).trans (by
    rw [totalDegree_X, Nat.add_comm]
    exact (Nat.add_le_add_right (boxJacobian_degree g) 1).trans hS)
  have hB : (1 * boxJacobian g).totalDegree ≤ d := by
    simpa using (boxJacobian_degree g).trans (Nat.le_succ _ |>.trans hS)
  obtain ⟨Q, hQ, hW, hD, hr⟩ := chart_ratio_eliminant φ g A 1 d hd hg hA hB x hx (by simpa using hJ)
  refine ⟨Q, hQ, hW, hD, ?_⟩
  rwa [one_mul, show A = X (some i) * boxJacobian g from rfl, map_mul, eval₂Hom_X',
    Option.elim_some, mul_div_cancel_right₀ _ hJ] at hr

/-- A uniform degree bound for the cleared coordinate and box quotients. -/
def boxEliminantInputDegree (h H S : ℕ) : ℕ := 2 + H + h * H + S

/-- Coordinate and ratio eliminants at one actual simple root, over the coefficient
field of the equations. Both degree bounds are independent of the chosen root. -/
theorem chart_box_eliminants (φ : Polynomial E →+* L) (t : Lˣ) (ht : φ Polynomial.X = t)
    (x : Fin h → L) (g : Fin h → MvPolynomial (Option (Fin h)) E) (H : ℕ)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) (g i) = 0)
    (hJ : (chartJacobian (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) g).det ≠ 0) :
    let S := ∑ i, (g i).totalDegree
    let d := boxEliminantInputDegree h H S
    let C := eliminantWidth (h+1) (d+1)
    let J := (chartJacobian (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) g).det
    (∀ i : Fin h, ∃ R : Polynomial (Polynomial E), R ≠ 0 ∧ R.natDegree ≤ C ∧ R.eval₂ φ (x i) = 0) ∧
    (∀ e : {a : Exponent (Fin h) // InBox H a}, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      (∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ C*d) ∧
      Q.eval₂ φ ((t : L) ^ (e.val none) * (∏ i, x i ^ (e.val (some i)).toNat) / J) = 0) := by
  let S := ∑ i, (g i).totalDegree
  let d := boxEliminantInputDegree h H S
  let v := eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x)
  have hd : 2 ≤ d := by dsimp [d, boxEliminantInputDegree]; omega
  have hS : S + 1 ≤ d := by dsimp [d, boxEliminantInputDegree]; omega
  have hg (i) : (g i).totalDegree ≤ d := (Finset.single_le_sum
    (fun j _ => Nat.zero_le (g j).totalDegree) (Finset.mem_univ i)).trans (Nat.le_succ S |>.trans hS)
  have hx' : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0 :=
    ht ▸ hx
  have hjv : v (boxJacobian g) ≠ 0 := by
    change eval₂Hom _ _ (boxJacobian g) ≠ 0
    rw [eval_boxJacobian]
    exact hJ
  dsimp only
  constructor
  · intro i
    obtain ⟨Q, hQ, hW, _, hr⟩ := chart_coordinate_eliminants φ g d hd hS x hx' (ht ▸ hjv) i
    exact ⟨Q, hQ, hW, hr⟩
  · intro e
    let U : MvPolynomial (Option (Fin h)) E := X none ^ (-(e.val none)).toNat
    have hA : (boxNumerator (E := E) e.val).totalDegree ≤ d :=
      (boxNumerator_degree _ e.property).trans (by simp only [Fintype.card_fin]; dsimp [d, boxEliminantInputDegree]; omega)
    have hB : (U * boxJacobian g).totalDegree ≤ d := (boxDenominator_degree _ _ e.property).trans (by
      dsimp [d, boxEliminantInputDegree, S]; omega)
    obtain ⟨Q, hQ, _, hD, hr⟩ := chart_ratio_eliminant φ g (boxNumerator e.val) U d hd hg hA hB x hx'
      (by rw [ht, map_mul]; apply mul_ne_zero _ hjv; simp [U])
    refine ⟨Q, hQ, fun k _ => hD k, ?_⟩
    rw [ht] at hr
    exact (eval_boxRatio (φ.comp Polynomial.C) (t : L) x g e.val) ▸ hr

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveBoxOrder.lean
section

/-!
# The pole cutoff for the completed arithmetic branch

Every concrete finite test of Lemma 10.1 satisfies one pole bound, computed
from the equation degrees and the box radius. The cutoff applies to a simple
root on a possibly reducible fiber. Its binary length grows polynomially in
the coordinate count and the binary lengths of the input degree bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Residue ResidueBox ResiduePins Residue.JetRing Module

/-- Uniform pole cutoff in terms of the number of coordinates, the radius,
and the sum of the equation degrees. -/
def chartBoxPoleBudget (h H S : ℕ) : ℕ :=
  let d := boxEliminantInputDegree h H S
  let C := eliminantWidth (h+1) (d+1)
  C * d * C ^ h

/-- At a nonsingular root of the given chart system, all box tests times `dt/J`
have order bounded below by the explicit budget. The estimate applies in the
DVR completion used for the residue and permits poles of the individual coordinates. -/
theorem nonsingular_box_test_order {E L β : Type*} [Field E] [Finite E] [Field L]
    [Algebra E L] [Algebra (Polynomial E) L] [IsScalarTower E (Polynomial E) L]
    [Algebra (FractionRing (Polynomial E)) L] [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime] [CharP V p]
    [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)] [Algebra (ZMod p) E]
    (s : V) (hs : Irreducible s) (t : Lˣ) (ht : (t : L) = algebraMap (Polynomial E) L Polynomial.X)
    (h0 : (t : L) ∈ V.nonunits) {h : ℕ} (x : Fin h → L)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (H : ℕ) (B : Basis β (ZMod p) E)
    (hx : ∀ i, MvPolynomial.eval₂Hom (algebraMap E L) (fun j => j.elim (t : L) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E L) (fun j => j.elim (t : L) x) g).det ≠ 0) :
    let ρ := branchLaurentExpansion p s hs L
    let φ := ρ.comp (algebraMap E L)
    let τ := Units.map ρ.toMonoidHom t
    let J := (chartJacobian φ (fun j => j.elim (τ : LaurentSeries _) (ρ ∘ x)) g).det
    ∀ i : Index β (Fin h) H, -((chartBoxPoleBudget h H (∑ j, (g j).totalDegree) : ℕ) : ℤ) ≤
      (evaluate φ (ρ ∘ x) τ (test B i) *
        (LaurentSeries.derivative (IsLocalRing.ResidueField V) (τ : LaurentSeries _) / J)).order := by
  let φ₀ := algebraMap (Polynomial E) L
  let d := boxEliminantInputDegree h H (∑ j, (g j).totalDegree)
  let C := eliminantWidth (h+1) (d+1)
  have hφ : φ₀.comp Polynomial.C = algebraMap E L := (IsScalarTower.algebraMap_eq E (Polynomial E) L).symm
  obtain ⟨hRs, hQ⟩ := chart_box_eliminants φ₀ t ht.symm x g H (hφ ▸ hx) (hφ ▸ hJ)
  choose R hne hC hr using hRs
  have root (i) : Polynomial.aeval (x i)
      ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      ← IsScalarTower.algebraMap_eq (Polynomial E) (FractionRing (Polynomial E)) L]
    exact hr i
  have hp := box_test_pole_bound V p s hs t ht h0 x R hgen hne root C hC g H (C*d) B (hφ ▸ hQ)
  simpa only [Fintype.card_fin, chartBoxPoleBudget, d, C] using hp

/-- The first admissible cardinality power has a polynomial binary-length bound
in the field-cardinality bits, input-degree bits, and number of coordinates. -/
theorem chart_box_pin_power_bits {q k h H S a b : ℕ} (hk : k ≤ 2 ^ a)
    (hd : boxEliminantInputDegree h H S ≤ 2 ^ b)
    (hq : q ≤ k * max (chartBoxPoleBudget h H S) 1) :
    let c := ((b+2) * (4*(h+3)) + 2) * (h+1)
    Nat.clog 2 q ≤ a + (c+b) + c*h := by
  let d := boxEliminantInputDegree h H S
  exact pin_power_bit_bound hk (ratioEliminant_parameterDegree_le (h := h) (d := d) hd hd)
    (ratioEliminant_width_le (h := h) hd) hq

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResiduePinsQuantitative.lean
section

/-! # Quantitative residue pins for a nonsingular arithmetic chart

The local input is a place over the vanishing parameter on the field generated by
the coordinates of a nonsingular chart root. The pole cutoff and a common extraction
power are obtained from the equation degrees. Neither the pin nor the power depends
on the input polynomial whose special value will be read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Residue.JetRing Branch Module Matrix IsLocalRing
open scoped Matrix BigOperators Classical

variable {E K β : Type*} [Field E] [Fintype E] [Field K] [Fintype β]
  [Algebra E K] [Algebra (Polynomial E) K] [IsScalarTower E (Polynomial E) K]
  [Algebra (FractionRing (Polynomial E)) K] [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)] [CharP E p] [Algebra (ZMod p) E]

/-- Scalar action of the prime field on the finite residue field. -/
noncomputable local instance chartResidueAlgebra : Algebra (ZMod p) (ResidueField V) := ZMod.algebra _ _

/-- Lemma 10.1's explicit index dimension and bounded, uniformly chosen extraction
power on the branch from Proposition 9.2. The vector is nonzero and every regular
polynomial of degree at most L acts by its prime-field residue. -/
theorem quantitative_residue_pins (π : V) (hπ : Irreducible π) (t : Kˣ)
    (ht : (t : K) = algebraMap (Polynomial E) K Polynomial.X) (h0 : (t : K) ∈ V.nonunits)
    {h : ℕ} (x : Fin h → K)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin h → MvPolynomial (Option (Fin h)) E)
    (hg : ∀ i, MvPolynomial.eval₂Hom (algebraMap E K) (fun j => j.elim (t : K) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det ≠ 0)
    (B : Basis β (ZMod p) E) (L : ℕ) :
    let ρ := branchLaurentExpansion p π hπ K
    let φ := ρ.comp (algebraMap E K)
    let v := ρ ∘ x
    let τ := Units.map ρ.toMonoidHom t
    let J := (chartJacobian φ (fun j => j.elim (τ : LaurentSeries _) v) g).det
    let η₀ := LaurentSeries.derivative (ResidueField V) (τ : LaurentSeries _) / J
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let Ω := pin B H (testFunctional p φ v τ η₀)
    Fintype.card (Index β (Fin h) H) = Module.finrank (ZMod p) E * (H+1)^h * (2*H+1) ∧
    ∃ u > 0, chartBoxPoleBudget h H S < p ^ u ∧
      p ^ u ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧ (∃ i, Ω i ≠ 0) ∧
      ∀ A : MvPolynomial (Fin h) E, A.totalDegree ≤ L → ∀ z : ZMod p,
        0 ≤ (MvPolynomial.eval₂ φ v A).order →
        (MvPolynomial.eval₂ φ v A).coeff 0 = algebraMap (ZMod p) (ResidueField V) z →
        (∑ μ ∈ A.support, weights B H (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) g
          (RingHom.id E) (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω := by
  intro ρ φ v τ J η₀ S H Ω
  constructor
  · simpa only [Fintype.card_fin] using (pin_dimension (σ := Fin h) B H)
  have hgen' : IntermediateField.adjoin E (insert (t : K) (Set.range x)) = ⊤ := by
    rw [ht]; exact parameter_adjoin_eq_top x hgen
  let r : V := ⟨(t : K), V.nonunits_subset h0⟩
  have hr : r ≠ 0 := fun hz => t.ne_zero (congrArg Subtype.val hz)
  have ht' : 0 < (ρ (t : K)).order :=
    positive_order_at_zero p π hπ r hr ((residue_eq_zero_iff r).mpr (V.coe_mem_nonunits_iff.mp h0))
  have hg' (i : Fin h) : MvPolynomial.eval₂Hom φ (fun j => j.elim (τ : LaurentSeries _) v) (g i) = 0 := by
    have eq := congrArg ρ (hg i)
    rw [MvPolynomial.map_eval₂Hom, map_zero] at eq
    have hy : (fun j : Option (Fin h) => j.elim (τ : LaurentSeries _) v) =
        (fun j => ρ (j.elim (t : K) x)) := by funext j; cases j <;> rfl
    rw [hy]
    exact eq
  have hJ' : J ≠ 0 := by
    have eq : ρ (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det = J :=
      map_chartJacobian_det (algebraMap E K) ρ (t : K) x g
    rw [← eq]
    exact (map_ne_zero_iff _ ρ.injective).mpr hJ
  exact branch_residue_pins p π hπ x t hgen' B L (chartBoxPoleBudget h H S) g ht' hg' hJ'
    (nonsingular_box_test_order V p π hπ t ht h0 x hgen g H B hg hJ)

end ResiduePins

end BorderVNP
end Computability
end OAI

end

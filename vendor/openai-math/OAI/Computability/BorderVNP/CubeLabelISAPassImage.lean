-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Basic
import Lemmata.FockCircuits.Families
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import OAI.Computability.VPVNP.SpectralMidpointToCAT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAI.Computability.BorderVNP.ModelExtension
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- OAI/Computability/BorderVNP/BranchCurveDegreeBound.lean
section

/-!
# Extension degree from coordinate eliminants

The function field of a branch is generated over the parameter field by its
coordinates. Each coordinate has degree at most the degree of its nonzero
eliminant in the coordinate variable. Taking composita gives a product bound
without any assumption of separability or independence among the coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial

variable {σ F L : Type*} [Field F] [Field L] [Algebra F L] [Fintype σ]

/-- A family of nonzero univariate annihilators of field generators proves
finiteness and bounds the extension degree by the product of their degrees. -/
theorem finrank_le_prod_of_annihilators (x : σ → L) (g : σ → Polynomial F)
    (hgen : IntermediateField.adjoin F (Set.range x) = ⊤) (hne : ∀ i, g i ≠ 0)
    (hroot : ∀ i, aeval (x i) (g i) = 0) :
    FiniteDimensional F L ∧ Module.finrank F L ≤ ∏ i, (g i).natDegree := by
  classical
  have integral (i : σ) : IsIntegral F (x i) :=
    (show IsAlgebraic F (x i) from ⟨g i, hne i, hroot i⟩).isIntegral
  have fin := IntermediateField.finiteDimensional_adjoin (S := Set.range x) (by
    rintro _ ⟨i, rfl⟩
    exact integral i)
  rw [hgen] at fin
  refine ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, ?_⟩
  have bound (s : Finset σ) :
      Module.finrank F (IntermediateField.adjoin F (x '' (s : Set σ))) ≤ ∏ i ∈ s, (g i).natDegree := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
        IntermediateField.finrank_bot, Finset.prod_empty]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union,
        IntermediateField.adjoin_union]
      refine IntermediateField.finrank_sup_le _ _ |>.trans (Nat.mul_le_mul ?_ ih)
      rw [IntermediateField.adjoin.finrank (integral i)]
      exact natDegree_le_of_dvd (minpoly.dvd F (x i) (hroot i)) (hne i)
  have total := bound Finset.univ
  rwa [Finset.coe_univ, Set.image_univ, hgen, IntermediateField.finrank_top'] at total

/-- For bivariate eliminants over `E[t]`, only their degrees in the outer
coordinate variable enter the extension bound over the rational function field. -/
theorem finrank_le_of_bivariate_eliminants {E : Type*} [Field E]
    [Algebra (FractionRing (Polynomial E)) L] (x : σ → L) (R : σ → Polynomial (Polynomial E))
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (hne : ∀ i, R i ≠ 0) (hroot : ∀ i,
      aeval (x i) ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0)
    (D : ℕ) (hD : ∀ i, (R i).natDegree ≤ D) :
    FiniteDimensional (FractionRing (Polynomial E)) L ∧
      Module.finrank (FractionRing (Polynomial E)) L ≤ D ^ Fintype.card σ := by
  let f := algebraMap (Polynomial E) (FractionRing (Polynomial E))
  have hinj : Function.Injective f := IsFractionRing.injective _ _
  obtain ⟨fin, bound⟩ := finrank_le_prod_of_annihilators x (fun i => (R i).map f) hgen
    (fun i => (Polynomial.map_ne_zero_iff hinj).mpr (hne i)) hroot
  refine ⟨fin, bound.trans ?_⟩
  calc
    ∏ i, ((R i).map f).natDegree ≤ ∏ _ : σ, D := Finset.prod_le_prod fun i _ =>
      (Polynomial.natDegree_map_le).trans (hD i)
    _ = _ := by simp

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueSocle.lean
section

/-!
# Jacobian determinant on truncated parameter jets

In characteristic `p`, a linear coordinate change multiplies the top monomial
in variables killed by `q = p^u` by its determinant to the power `q - 1`.
This is the parameter-coordinate calculation used when extracting a complete
intersection residue.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open Matrix
open scoped Matrix

variable {F R ι : Type*} [Field F] [CommRing R] [Algebra F R]
  [Fintype ι] [DecidableEq ι]

private def linearRows (A : Matrix ι ι F) (x : ι → R) (i : ι) : R :=
  ∑ j, algebraMap F R (A i j) * x j

omit [DecidableEq ι] in
private theorem linearRows_mul (A B : Matrix ι ι F) (x : ι → R) :
    linearRows (A * B) x = linearRows A (linearRows B x) := by
  funext i
  simp only [linearRows, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

private theorem nilpotent_shear (d : ℕ) (x y c : R) (hy : y ^ (d + 1) = 0) :
    (x + c * y) ^ d * y ^ d = x ^ d * y ^ d := by
  obtain ⟨b, hb⟩ := sub_dvd_pow_sub_pow (x + c * y) x d
  rw [add_sub_cancel_left] at hb
  rw [← sub_eq_zero, ← sub_mul, hb, show c * y * b * y ^ d = c * b * y ^ (d+1) by ring,
    hy, mul_zero]

/-- The top monomial of the `q`-truncated coordinate ring transforms by `det(A)^(q-1)`.
The target may be any commutative algebra with the specified nilpotent coordinates. -/
theorem socle_determinant (p u : ℕ) [ExpChar R p] (A : Matrix ι ι F)
    (x : ι → R) (hx : ∀ i, x i ^ p ^ u = 0) :
    (∏ i, (∑ j, algebraMap F R (A i j) * x j) ^ (p ^ u - 1)) =
      algebraMap F R (A.det ^ (p ^ u - 1)) * ∏ i, x i ^ (p ^ u - 1) := by
  let d := p ^ u - 1
  have hq : d + 1 = p ^ u := Nat.sub_add_cancel (expChar_pow_pos R p u)
  let P := fun B : Matrix ι ι F ↦ ∀ (y : ι → R), (∀ i, y i ^ p ^ u = 0) →
    (∏ i, (linearRows B y i) ^ d) = algebraMap F R (B.det ^ d) * ∏ i, y i ^ d
  refine Matrix.diagonal_transvection_induction P A ?_ ?_ ?_ x hx
  · intro D _ y _
    have hd (i : ι) : linearRows (diagonal D) y i = algebraMap F R (D i) * y i := by
      simp [linearRows, diagonal_apply, apply_ite, ite_mul]
    simp only [hd, mul_pow, Finset.prod_mul_distrib, Matrix.det_diagonal, map_pow, map_prod,
      Finset.prod_pow]
  · intro t y hy
    have hrow (i : ι) : linearRows t.toMatrix y i =
        if i = t.i then y i + algebraMap F R t.c * y t.j else y i := by
      by_cases hi : i = t.i
      · subst i
        simp [linearRows, TransvectionStruct.toMatrix, transvection, single_apply, one_apply,
          add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single t.j]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      · simp [linearRows, TransvectionStruct.toMatrix, transvection, one_apply, hi, Ne.symm hi,
          apply_ite, ite_mul]
    rw [t.det, one_pow, map_one, one_mul]
    let S : Finset ι := Finset.univ.erase t.i
    have hj : t.j ∈ S := Finset.mem_erase.mpr ⟨t.hij.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t.i),
      ← Finset.mul_prod_erase _ (fun i ↦ y i ^ d) (Finset.mem_univ t.i), hrow t.i, ite_eq_left rfl]
    have rest : (∏ i ∈ S, (linearRows t.toMatrix y i) ^ d) = ∏ i ∈ S, y i ^ d := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hrow, ite_eq_right (Finset.mem_erase.mp hi).1]
    rw [rest, ← Finset.mul_prod_erase S (fun i ↦ y i ^ d) hj, ← mul_assoc, ← mul_assoc,
      nilpotent_shear d _ _ _ (hq ▸ hy t.j)]
  · intro A B hA hB y hy
    have hb (i : ι) : linearRows B y i ^ p ^ u = 0 := by
      change iterateFrobenius R p u (∑ j, algebraMap F R (B i j) * y j) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j _
      change (algebraMap F R (B i j) * y j) ^ p ^ u = 0
      rw [mul_pow, hy j, mul_zero]
    dsimp only [P] at *
    rw [linearRows_mul, hA _ hb, hB _ hy, Matrix.det_mul, mul_pow, map_mul, mul_assoc]

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveParameterCoefficients.lean
section

/-!
# Separating the deformation parameter from the curve equations

The equations in the manuscript are polynomials in `(X,t)`; the eliminant
uses polynomials in `X` over `E[t]`. The change of representation preserves
evaluation and partial derivatives in the parameter coordinates. Both the
coefficient degrees in `t` and the total `X`-degree remain bounded by the
original total degree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {E σ : Type*} [Field E]

private theorem param_monomial (m : Option σ →₀ ℕ) (a : E) :
    optionEquivRight E σ (monomial m a) =
      monomial m.some (Polynomial.monomial (m none) a) := by
  rw [optionEquivRight_apply, aeval_monomial, Finsupp.prod_option_index]
  · rw [monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Option.elim_none, Option.elim_some, MvPolynomial.algebraMap_apply, Polynomial.algebraMap_eq,
      map_mul, map_pow, mul_assoc]
  · simp
  · intros; rw [pow_add]

private theorem transposed_coeff (f : MvPolynomial (Option σ) E) (m : σ →₀ ℕ) (n : ℕ) :
    ((optionEquivRight E σ f).coeff m).coeff n = ((optionEquivLeft E σ f).coeff n).coeff m := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial j a =>
    rw [param_monomial, optionEquivLeft_monomial]
    by_cases h : j.some = m <;> by_cases h' : j none = n <;>
      simp [coeff_monomial, Polynomial.coeff_monomial, h, h']
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hp, hq]

/-- A coefficient polynomial in the deformation parameter has degree bounded
by the total degree of the original equation. -/
theorem parameter_coeff_natDegree_le (f : MvPolynomial (Option σ) E) (m : σ →₀ ℕ) :
    ((optionEquivRight E σ f).coeff m).natDegree ≤ f.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h : (optionEquivLeft E σ f).natDegree < n := by
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ _).trans_lt hn
  rw [transposed_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt h]
  rfl

/-- Viewing the deformation parameter as a scalar cannot increase total
degree in the remaining variables. -/
theorem parameter_totalDegree_le (f : MvPolynomial (Option σ) E) :
    (optionEquivRight E σ f).totalDegree ≤ f.totalDegree := by
  classical
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  have h := (mem_support_iff.mp hm : (optionEquivRight E σ f).coeff m ≠ 0)
  let p := (optionEquivRight E σ f).coeff m
  have hn : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h
  rw [transposed_coeff] at hn
  exact (le_totalDegree (mem_support_iff.mpr hn)).trans (totalDegree_coeff_optionEquivLeft_le E σ f _)

/-- Partial differentiation in a coordinate commutes with moving the
deformation parameter to the coefficient ring. -/
theorem parameter_pderiv (f : MvPolynomial (Option σ) E) (j : σ) :
    pderiv j (optionEquivRight E σ f) = optionEquivRight E σ (pderiv (some j) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp only [optionEquivRight_C, pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
    congr 2
    cases i with
    | none => simp [pderiv_X]
    | some i =>
      by_cases e : i = j <;> simp [pderiv_X, e]

/-- The two representations agree under every field specialization, including
at values where the chosen chart denominator vanishes. -/
theorem eval_parameter_coefficients {L : Type*} [Field L] (φ : Polynomial E →+* L)
    (x : σ → L) (f : MvPolynomial (Option σ) E) :
    eval₂ φ x (optionEquivRight E σ f) =
      eval₂ (φ.comp Polynomial.C) (fun i => i.elim (φ Polynomial.X) x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [optionEquivRight_C, eval₂_C, RingHom.comp_apply]
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    cases i <;> simp only [map_mul, eval₂_mul, optionEquivRight_X_none,
      optionEquivRight_X_some, eval₂_C, eval₂_X, hp, Option.elim_some, Option.elim_none]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchPoleRatio.lean
section

/-! # Equations for the values of a rational function on a finite fiber

To bound poles in §10.2, the elimination pencil for a rational function must discard
all points where the denominator vanishes. The first extra coordinate is its inverse.
The coefficient variable `W` records the value of the function, leaving the parameter
`t` in the ground ring `Polynomial K`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K E I : Type*} [Field K] [Field E] {h : ℕ}

/-- Insert the inverse coordinate at position zero and view coefficients as constant in W. -/
noncomputable def ratioLift (p : MvPolynomial (Fin h) (Polynomial K)) :
    MvPolynomial (Fin (h+1)) (Polynomial (Polynomial K)) :=
  map Polynomial.C (rename Fin.succ p)

/-- Equations for the graph of `A/B` on the part of the fiber where `B` is nonzero. -/
noncomputable def ratioSystem (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) :
    I ⊕ Bool → MvPolynomial (Fin (h+1)) (Polynomial (Polynomial K))
  | .inl i => ratioLift (g i)
  | .inr false => X 0 * ratioLift B - 1
  | .inr true => C Polynomial.X * ratioLift B - ratioLift A

private theorem eval_ratioLift (φ : Polynomial K →+* E) (w : E) (y : Fin (h+1) → E)
    (p : MvPolynomial (Fin h) (Polynomial K)) :
    eval₂ (Polynomial.eval₂RingHom φ w) y (ratioLift p) = eval₂ φ (y ∘ Fin.succ) p := by
  rw [ratioLift, eval₂_map, Polynomial.eval₂RingHom_comp_C, eval₂_rename]

/-- The graph equations admit exactly the ratios at points where the denominator is nonzero. -/
theorem ratioSystem_solution_iff (φ : Polynomial K →+* E) (w : E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K)) :
    (∃ y : Fin (h+1) → E, ∀ i, eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0) ↔
      ∃ x : Fin h → E, (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0 ∧
        w = eval₂ φ x A / eval₂ φ x B := by
  constructor
  · rintro ⟨y, hy⟩
    let x := y ∘ Fin.succ
    have hi : y 0 * eval₂ φ x B = 1 := by
      simpa [x, ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, sub_eq_zero] using hy (.inr false)
    have hb : eval₂ φ x B ≠ 0 := fun hz => by simp [hz] at hi
    refine ⟨x, fun i => ?_, hb, (eq_div_iff hb).2 ?_⟩
    · simpa [x, ratioSystem, eval_ratioLift] using hy (.inl i)
    · simpa [x, ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, sub_eq_zero] using hy (.inr true)
  · rintro ⟨x, hg, hb, rfl⟩
    let y := Fin.cons (α := fun _ => E) (eval₂ φ x B)⁻¹ x
    have hxy : y ∘ Fin.succ = x := by ext i; simp [y]
    refine ⟨y, fun i => ?_⟩
    rcases i with i | ( _ | _ )
    · simpa [ratioSystem, eval_ratioLift, hxy] using hg i
    · simp [ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, hxy, y, hb]
    · simp [ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, hxy, hb]

/-- Only finiteness of the locus where the denominator is nonzero is needed to
control the value image. -/
theorem finite_ratioSystem_parameters_of_domain (φ : Polynomial K →+* E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hfin : {x : Fin h → E | (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0}.Finite) :
    {w : E | ∃ y : Fin (h+1) → E, ∀ i,
      eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0}.Finite := by
  apply (hfin.image (fun x => eval₂ φ x A / eval₂ φ x B)).subset
  intro w hw
  obtain ⟨x, hx, hB, rfl⟩ := (ratioSystem_solution_iff φ w g A B).mp hw
  exact ⟨x, ⟨hx, hB⟩, rfl⟩

/-- A finite geometric fiber gives finitely many values of the ratio. The denominator
need only be nonzero at the selected point. -/
theorem finite_ratioSystem_parameters (φ : Polynomial K →+* E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hfin : {x : Fin h → E | ∀ i, eval₂ φ x (g i) = 0}.Finite) :
    {w : E | ∃ y : Fin (h+1) → E, ∀ i,
      eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0}.Finite := by
  exact finite_ratioSystem_parameters_of_domain φ g A B (hfin.subset fun _ h => h.1)

private theorem degree_ratioLift (p : MvPolynomial (Fin h) (Polynomial K)) :
    (ratioLift p).totalDegree ≤ p.totalDegree := by
  refine le_trans ?_ (totalDegree_rename_le Fin.succ p)
  apply Finset.sup_le
  intro m hm
  apply le_totalDegree
  exact support_map_subset Polynomial.C _ hm

/-- Total degree in the fiber coordinates and the inverse coordinate. -/
theorem ratioSystem_totalDegree_le {d : ℕ} (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (hg : ∀ i, (g i).totalDegree ≤ d)
    (hA : A.totalDegree ≤ d) (hB : B.totalDegree ≤ d) (i : I ⊕ Bool) :
    (ratioSystem g A B i).totalDegree ≤ d+1 := by
  rcases i with i | ( _ | _ )
  · exact (degree_ratioLift _).trans ((hg i).trans (Nat.le_succ d))
  · apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · apply (totalDegree_mul ..).trans
      rw [totalDegree_X, Nat.add_comm]
      exact Nat.add_le_add_right ((degree_ratioLift _).trans hB) _
    · simp
  · apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · apply (totalDegree_mul ..).trans
      rw [totalDegree_C, zero_add]
      exact (degree_ratioLift _).trans (hB.trans (Nat.le_succ d))
    · exact (degree_ratioLift _).trans (hA.trans (Nat.le_succ d))

private theorem coeff_ratioLift (p : MvPolynomial (Fin h) (Polynomial K))
    (m : Fin (h+1) →₀ ℕ) :
    (ratioLift p).coeff m = Polynomial.C ((rename Fin.succ p).coeff m) := by
  rw [ratioLift, coeff_map]

private theorem tdegree_renamed {e : ℕ} (p : MvPolynomial (Fin h) (Polynomial K))
    (hp : ∀ m, (p.coeff m).natDegree ≤ e) (m : Fin (h+1) →₀ ℕ) :
    ((rename Fin.succ p).coeff m).natDegree ≤ e := by
  by_cases hz : (rename Fin.succ p).coeff m = 0
  · simp [hz]
  obtain ⟨u, rfl, _⟩ := coeff_rename_ne_zero Fin.succ p m hz
  rw [coeff_rename_mapDomain _ (Fin.succ_injective h)]
  exact hp u

/-- Every coefficient of the graph equations is at most linear in the value parameter W. -/
theorem ratioSystem_Wdegree_le (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (i : I ⊕ Bool) (m : Fin (h+1) →₀ ℕ) :
    ((ratioSystem g A B i).coeff m).natDegree ≤ 1 := by
  classical
  rcases i with i | ( _ | _ )
  · simp [ratioSystem, coeff_ratioLift]
  · rw [ratioSystem, coeff_sub, coeff_X_mul', coeff_one]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split <;> simp [coeff_ratioLift]
    · split <;> simp
  · rw [ratioSystem, coeff_sub, coeff_C_mul, coeff_ratioLift, coeff_ratioLift]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le ..).trans (by simp)
    · simp

/-- Every t-coefficient retains the original t-degree bound, also after introducing W. -/
theorem ratioSystem_tdegree_le {e : ℕ} (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (hg : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hA : ∀ m, (A.coeff m).natDegree ≤ e) (hB : ∀ m, (B.coeff m).natDegree ≤ e)
    (i : I ⊕ Bool) (m : Fin (h+1) →₀ ℕ) (j : ℕ) :
    (((ratioSystem g A B i).coeff m).coeff j).natDegree ≤ e := by
  classical
  rcases i with i | ( _ | _ )
  · rw [ratioSystem, coeff_ratioLift, Polynomial.coeff_C]
    split
    · exact tdegree_renamed _ (hg i) _
    · simp
  · rw [ratioSystem, coeff_sub, Polynomial.coeff_sub, coeff_X_mul', coeff_one]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split
      · rw [coeff_ratioLift, Polynomial.coeff_C]
        split
        · exact tdegree_renamed _ hB _
        · simp
      · simp
    · split
      · rw [Polynomial.coeff_one]
        split <;> simp
      · simp
  · rw [ratioSystem, coeff_sub, Polynomial.coeff_sub, coeff_C_mul, coeff_ratioLift, coeff_ratioLift,
      mul_comm Polynomial.X, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split
      · exact tdegree_renamed _ hB _
      · simp
    · split
      · exact tdegree_renamed _ hA _
      · simp

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingSignedModes.lean
section

/-!
# Signed witnesses for the fermionic modes

For a fixed derivative order, one witness selects creation or deletion and a mode.
Reading the choices in the order of the normally ordered recursion erases one mode from
the desired output (creation) or from the input (deletion). The integer weight records the
binomial coefficient and the signs of the interchanges. This gives an explicit signed
expansion of the finite operator matrices in Appendix A.

The proofs use the exterior-algebra basis and its creation and contraction operators from
Kirill Khoruzhii's Lemmata entry
[Crossing Decomposition for Subquadratic Noncommutative Circuits](https://github.com/ZIB-IOL/lemmata/blob/a2dd430f283febd755a6ee6932d0b0fdabfb330c/docs/crossing-decomposition/index.md),
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators

/-- Sign for moving the mode `k` past all earlier occupied modes. -/
def insertionSign (k : ℕ) (S : Finset ℕ) : ℤ := (-1) ^ (S.filter (· < k)).card

private theorem sign_sq (k : ℕ) (S : Finset ℕ) :
    insertionSign k S * insertionSign k S = 1 := by
  simp [insertionSign, ← mul_pow]

private theorem basis_insert_min (k : ℕ) (S : Finset ℕ) (h : ∀ j ∈ S, k < j) :
    Fock.basis ℤ (insert k S) = Fock.create ℤ k (Fock.basis ℤ S) := by
  rw [Fock.basis_eq_sorted_prod, Finset.sort_insert (· ≤ ·) (fun j hj => (h j hj).le)
    (fun hk => (h k hk).false), Fock.basis_eq_sorted_prod]
  rfl

/-- Creation on an unoccupied mode, with the explicit sign in the sorted basis. -/
theorem create_basis {k : ℕ} {S : Finset ℕ} (hk : k ∉ S) :
    Fock.create ℤ k (Fock.basis ℤ S) = insertionSign k S • Fock.basis ℤ (insert k S) := by
  induction S using Finset.induction_on_min with
  | empty => simp [insertionSign]
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => (ha a h).false
    have hkS : k ∉ S := fun h => hk (Finset.mem_insert_of_mem h)
    have hka : k ≠ a := fun h => hk (h ▸ Finset.mem_insert_self a S)
    by_cases h : k < a
    · have hall : ∀ j ∈ insert a S, k < j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h
        · exact h.trans (ha j hj)
      have hf : (insert a S).filter (· < k) = ∅ := Finset.filter_eq_empty_iff.mpr
        (fun j hj => (hall j hj).not_gt)
      rw [basis_insert_min k _ hall]
      simp [insertionSign, hf]
    · have hak : a < k := by omega
      have hsmall : ∀ j ∈ insert k S, a < j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hak
        · exact ha j hj
      rw [basis_insert_min a S ha, eq_neg_of_add_eq_zero_left (Fock.create_anticommute ℤ k a _),
        ih hkS, map_smul, Finset.insert_comm k a, basis_insert_min a _ hsmall]
      simp [insertionSign, Finset.filter_insert, hak, haS, pow_succ, neg_smul]

/-- Deletion on an occupied mode has the same sign as its inverse creation. -/
theorem contract_basis {k : ℕ} {S : Finset ℕ} (hk : k ∈ S) :
    Fock.contract ℤ k (Fock.basis ℤ S) =
      insertionSign k (S.erase k) • Fock.basis ℤ (S.erase k) := by
  have h := create_basis (k := k) (S := S.erase k) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hk] at h
  have hinv : Fock.basis ℤ S =
      insertionSign k (S.erase k) • Fock.create ℤ k (Fock.basis ℤ (S.erase k)) := by
    rw [h, smul_smul, sign_sq, one_smul]
  rw [hinv, map_smul, Fock.contract_create, Fock.contract_basis_of_not_mem ℤ
    (Finset.notMem_erase k S)]
  simp

private theorem repr_create (x : Fock ℤ) (k : ℕ) (I : Finset ℕ) :
    (Fock.basis ℤ).repr (Fock.create ℤ k x) I =
      if k ∈ I then insertionSign k (I.erase k) * (Fock.basis ℤ).repr x (I.erase k) else 0 := by
  let coord (J : Finset ℕ) := (Finsupp.lapply J).comp (Fock.basis ℤ).repr.toLinearMap
  let lhs := (coord I).comp (Fock.create ℤ k)
  let rhs : Fock ℤ →ₗ[ℤ] ℤ :=
    if k ∈ I then insertionSign k (I.erase k) • coord (I.erase k) else 0
  have hr (y : Fock ℤ) : rhs y =
      if k ∈ I then insertionSign k (I.erase k) * (Fock.basis ℤ).repr y (I.erase k) else 0 := by
    by_cases hi : k ∈ I <;> simp [rhs, coord, hi]
  have h : lhs = rhs := by
    apply (Fock.basis ℤ).ext
    intro J
    change (Fock.basis ℤ).repr (Fock.create ℤ k (Fock.basis ℤ J)) I = rhs _
    rw [hr]
    by_cases hk : k ∈ J
    · have hn : J ≠ I.erase k := fun h => Finset.notMem_erase k I (h ▸ hk)
      rw [Fock.create_basis_of_mem ℤ hk, Module.Basis.repr_self_apply]
      simp [hn]
    · by_cases he : insert k J = I
      · subst I
        rw [create_basis hk, map_smul]
        simp [Finset.erase_insert hk]
      · have hn (hI : k ∈ I) : J ≠ I.erase k := fun h => he (h ▸ Finset.insert_erase hI)
        rw [create_basis hk, map_smul]
        by_cases hi : k ∈ I <;>
          simp [he, hi, hn]
  exact (LinearMap.congr_fun h x).trans (hr x)

/-- A word of `n` choices. Each choice takes one mode among `L`, with one bit for deletion. -/
def ModePath (L : ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => (Bool × Fin L) × ModePath L n

instance instFintypeModePath (L : ℕ) (n : ℕ) : Fintype (ModePath L n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype ((Bool × Fin L) × ModePath L n))

/-- Integer weight of a particular path through a list of creation/deletion fields. -/
def modeWeight {L : ℕ} : (s : List ((Fin L → ℤ) × (Fin L → ℤ))) →
    ModePath L s.length → Finset ℕ → Finset ℕ → ℤ
  | [], _, I, J => if J = I then 1 else 0
  | a :: s, ((del, k), tail), I, J =>
    if del then
      if (k : ℕ) ∈ J then
        (-1 : ℤ) ^ s.length * a.2 k * insertionSign k (J.erase k) * modeWeight s tail I (J.erase k)
      else 0
    else
      if (k : ℕ) ∈ I then
        a.1 k * insertionSign k (I.erase k) * modeWeight s tail (I.erase k) J
      else 0

/-- The path sum equals the corresponding coefficient of the normally ordered operator. -/
theorem sum_modeWeight {L : ℕ} (s : List ((Fin L → ℤ) × (Fin L → ℤ))) (I J : Finset ℕ) :
    (Fock.basis ℤ).repr (Fock.normalList ℤ (plainList ℤ L s) (Fock.basis ℤ J)) I =
      ∑ p : ModePath L s.length, modeWeight s p I J := by
  induction s generalizing I J with
  | nil =>
    change _ = ∑ _ : Unit, if J = I then (1 : ℤ) else 0
    simp [plainList, Finsupp.single_apply]
  | cons a s ih =>
    change _ = ∑ p : (Bool × Fin L) × ModePath L s.length, _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [plainList, List.map_cons, Fock.normalList_cons, List.length_map, createVector_finiteVector,
      contractVector_finiteVector, map_sum, map_add, map_smul, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, Finsupp.add_apply, smul_eq_mul, repr_create]
    rw [add_comm, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      by_cases h : (k : ℕ) ∈ J
      · simp only [contract_basis h, map_smul, Finsupp.smul_apply, smul_eq_mul, modeWeight, h,
          ite_true, ← Finset.mul_sum, ← ih, plainList]
        ring
      · simp [Fock.contract_basis_of_not_mem ℤ h, modeWeight, h]
    · apply Finset.sum_congr rfl
      intro k _
      by_cases h : (k : ℕ) ∈ I
      · simp only [modeWeight, h, ite_true, Bool.false_eq_true, ite_false, ← Finset.mul_sum,
          ← ih, plainList]
        ring
      · simp [modeWeight, h]

/-- A pure derivative state gives the signed mode-path expansion of its matrix entry. -/
theorem matrix_single_paths {L : ℕ} (A I J : Index L) (c : ℤ) :
    matrix ℤ L (Pi.single A c) I J =
      c * ∑ p : ModePath L (sourceWord ℤ L A).length, modeWeight (sourceWord ℤ L A) p I.val J.val := by
  rw [matrix_single_eq_normalList, sum_modeWeight]

/-- The finite derivative field word with executable integer coefficient functions. -/
def derivativeWord {L : ℕ} (A : Index L) : List ((Fin L → ℤ) × (Fin L → ℤ)) :=
  A.val.sort.map fun m =>
    ((fun k => positiveCoefficient m k), (fun k => negativeCoefficient m k))

/-- The guessed normal word uses at most one mode choice per available derivative. -/
theorem derivativeWord_length_le {L : ℕ} (A : Index L) : (derivativeWord A).length ≤ L := by
  simpa [derivativeWord] using Finset.card_le_card (Finset.mem_powerset.mp A.property)

/-- The number of possible mode paths, before the integer multiplicity witness. -/
theorem card_modePath (L n : ℕ) : Fintype.card (ModePath L n) = (2 * L) ^ n := by
  induction n with
  | zero => change Fintype.card Unit = _; simp
  | succ n ih =>
    change Fintype.card ((Bool × Fin L) × ModePath L n) = _
    simp [ih, pow_succ, mul_comm]

/-- A bound on each path separately. Every recursive factor is consumed exactly once. -/
theorem modeWeight_bound {L : ℕ} (s : List ((Fin L → ℤ) × (Fin L → ℤ))) (d : ℕ)
    (hs : ∀ a ∈ s, ∀ k : Fin L, (a.1 k).natAbs ≤ 2 ^ d ∧ (a.2 k).natAbs ≤ 2 ^ d)
    (p : ModePath L s.length) (I J : Finset ℕ) :
    (modeWeight s p I J).natAbs ≤ 2 ^ (d * s.length) := by
  induction s generalizing I J with
  | nil => by_cases h : J = I <;> simp [modeWeight, h]
  | cons a s ih =>
    obtain ⟨⟨del, k⟩, tail⟩ := p
    have htail := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) tail
    have h := hs a List.mem_cons_self k
    cases del <;> simp only [modeWeight, Bool.false_eq_true, ite_false, ite_true]
    · split_ifs with hk
      · simpa [insertionSign, Int.natAbs_mul, Int.natAbs_pow, List.length_cons,
          Nat.mul_succ, pow_add, Nat.mul_comm] using Nat.mul_le_mul h.1 (htail (I.erase k) J)
      · simp
    · split_ifs with hk
      · simpa [insertionSign, Int.natAbs_mul, Int.natAbs_pow, List.length_cons,
          Nat.mul_succ, pow_add, Nat.mul_comm] using Nat.mul_le_mul h.2 (htail I (J.erase k))
      · simp

/-- The integral multiplicity on a pure mode path has at most a quadratic number of bits. -/
theorem derivativeWeight_bound {L : ℕ} (A : Index L) (p : ModePath L (derivativeWord A).length)
    (I J : Finset ℕ) : (modeWeight (derivativeWord A) p I J).natAbs ≤ 2 ^ (2 * L * L) := by
  apply (modeWeight_bound _ (2 * L) ?_ p I J).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (derivativeWord_length_le A)))
  intro a ha k
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  have hmem : m ∈ A.val := (Finset.mem_sort _).mp hm
  have hmL := Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) hmem)
  have hkL := k.isLt
  simp only [positiveCoefficient, negativeCoefficient, Int.natAbs_natCast,
    Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  exact ⟨(Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- A single bounded binary guess replaces an integer weight by signs. -/
def signedGuess (z : ℤ) (guess : ℕ) : ℤ := if guess < z.natAbs then z.sign else 0

/-- Summing the accepting signed guesses recovers the exact integer multiplicity. -/
theorem sum_signedGuess {z : ℤ} {b : ℕ} (h : z.natAbs ≤ b) :
    ∑ x ∈ Finset.range b, signedGuess z x = z := by
  rw [← Finset.sum_subset (Finset.range_mono h)]
  · calc
      _ = ∑ _ ∈ Finset.range z.natAbs, z.sign := Finset.sum_congr rfl fun x hx =>
        ite_eq_left (Finset.mem_range.mp hx)
      _ = z := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, Int.sign_mul_natAbs]
  · intro x _ hx
    simp [signedGuess, Finset.mem_range.mpr.mt hx]

/-- Every individual guess contributes a sign or zero. -/
theorem signedGuess_values (z : ℤ) (x : ℕ) :
    signedGuess z x = -1 ∨ signedGuess z x = 0 ∨ signedGuess z x = 1 := by
  unfold signedGuess
  split_ifs
  · rcases lt_trichotomy z 0 with h | h | h
    · exact Or.inl (Int.sign_eq_neg_one_of_neg h)
    · simp [h]
    · exact Or.inr (Or.inr (Int.sign_eq_one_of_pos h))
  · simp

/-- A signed-count formula with an explicit bit budget for the multiplicity witness. -/
theorem matrix_single_signed {L : ℕ} (A I J : Index L) :
    matrix ℤ L (Pi.single A 1) I J =
      ∑ p : ModePath L (derivativeWord A).length,
        ∑ x ∈ Finset.range (2 ^ (2 * L * L)), signedGuess (modeWeight (derivativeWord A) p I.val J.val) x := by
  rw [matrix_single_paths, one_mul]
  apply Finset.sum_congr rfl
  intro p _
  exact (sum_signedGuess (derivativeWeight_bound A p I.val J.val)).symm

end Crossing.Signed

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingDualPaths.lean
section

/-!
# Signed paths for the dual fermion field

Appendix A replaces the factor indexed by `m` with the signed Pascal combination of all
orders at most `m`. This is the exterior action of the Pascal involution defining the
integral dual state. Evaluating its normally ordered creation factors on the vacuum gives
a finite path expansion with at most `L` choices and quadratic bit length per path weight.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators

/-- The ordered list of signed Pascal creation factors for the selected state. -/
def dualWord {L : ℕ} (A : Index L) : List ((Fin L → ℤ) × (Fin L → ℤ)) :=
  A.val.sort.map fun m => (fun k => pascalCoefficient m k, fun _ => 0)

private theorem finite_pascal {L m : ℕ} (hm : m < L) :
    finiteVector ℤ L (fun k => pascalCoefficient m k) = Fock.pascal ℤ (Finsupp.single m 1) := by
  ext j
  by_cases hj : j < L
  · exact (finiteVector_apply ℤ L _ ⟨j, hj⟩).trans (Fock.pascal_single_apply ℤ m j).symm
  · rw [Fock.pascal_single_eq_zero_of_lt ℤ (by omega)]
    simp only [finiteVector, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right (show (i : ℕ) ≠ j by have := i.isLt; omega), smul_zero]

private theorem dual_vacuum {L : ℕ} (A : Index L) :
    Fock.pascalExteriorInverse ℤ (Fock.basis ℤ A.val) =
      Fock.normalList ℤ (plainList ℤ L (dualWord A)) (Fock.basis ℤ ∅) := by
  rw [Fock.pascalExteriorInverse_eq, Fock.basis_eq_sorted_prod ℤ A.val, map_list_prod,
    Fock.basis_empty, Fock.normalList_one]
  simp only [dualWord, plainList, List.map_map, Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  have hmL := Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) ((Finset.mem_sort _).mp hm))
  rw [finite_pascal hmL]
  exact ExteriorAlgebra.map_apply_ι _ _

/-- The chosen derivative orders, including their exterior permutation signs, compute
exactly the coordinate used by the dual family in the integral crossing. -/
theorem dualState_paths {L : ℕ} (A J : Index L) :
    dualState ℤ L A.val J = ∑ p : ModePath L (dualWord A).length, modeWeight (dualWord A) p J.val ∅ := by
  unfold dualState
  rw [dual_vacuum A, sum_modeWeight]

/-- Each dual path contains at most `L` mode choices. -/
theorem dualWord_length_le {L : ℕ} (A : Index L) : (dualWord A).length ≤ L := by
  simpa [dualWord] using Finset.card_le_card (Finset.mem_powerset.mp A.property)

/-- Each signed multiplicity is representable with `L² + 1` bits. -/
theorem dualWeight_bound {L : ℕ} (A : Index L) (p : ModePath L (dualWord A).length) (J : Index L) :
    (modeWeight (dualWord A) p J.val ∅).natAbs ≤ 2 ^ (L * L) := by
  apply (modeWeight_bound _ L ?_ p J.val ∅).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (dualWord_length_le A)))
  intro a ha k
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  have hmL := Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) ((Finset.mem_sort _).mp hm))
  simp only [pascalCoefficient, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast, Int.natAbs_zero, Nat.zero_le, and_true]
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hmL.le)

end Crossing.Signed

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingPaddedModes.lean
section

/-!
# Fixed-width witnesses for a variable derivative word

The order mask is input to the verifier. One fixed-width packet is reserved for every
possible derivative order. Inactive orders admit just the all-zero packet. This padding
allows a single Boolean circuit to evaluate any word while counting each witness once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.Padded

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators

/-- Number of bits reserved for each of the mode and multiplicity guesses. -/
abbrev width (L : ℕ) := 2 * L + 1

/-- One mode guess, deletion bit, and multiplicity guess. -/
abbrev Packet (L : ℕ) := Bool × Fin (2 ^ width L) × Fin (2 ^ width L)

/-- Unique legal padding for an unused derivative order. -/
def padding (L : ℕ) : Packet L := (false, 0, 0)

/-- Select a creation or a deletion coefficient in either the Pascal word or the derivative word. -/
def coefficient (dual del : Bool) (m k : ℕ) : ℤ :=
  if dual then (if del then 0 else pascalCoefficient m k)
  else (if del then negativeCoefficient m k else positiveCoefficient m k)

/-- Each local coefficient fits in the prescribed multiplicity width. -/
theorem coefficient_le {L m k : ℕ} (dual del : Bool) (hm : m < L) (hk : k < L) :
    (coefficient dual del m k).natAbs ≤ 2 ^ width L := by
  have hc (a b : ℕ) (ha : a ≤ width L) : a.choose b ≤ 2 ^ width L :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) ha)
  cases dual <;> cases del <;>
    simp only [coefficient, Bool.false_eq_true, ite_true, ite_false, pascalCoefficient, negativeCoefficient,
      positiveCoefficient, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
      Int.natAbs_natCast, one_pow, one_mul, Int.natAbs_zero, Nat.zero_le]
  all_goals apply hc; unfold width; omega

/-- A packet updates the appropriate endpoint by erasing its mode if the order is active. -/
def next {L : ℕ} (active : Bool) (g : Packet L) (I J : Finset ℕ) : Finset ℕ × Finset ℕ :=
  if active then
    if g.1 then (I, J.erase g.2.1.val) else (I.erase g.2.1.val, J)
  else (I, J)

/-- Local signed acceptance of a packet, including exterior and normal-ordering signs. -/
def localWeight {L : ℕ} (dual active : Bool) (m remaining : ℕ)
    (g : Packet L) (I J : Finset ℕ) : ℤ :=
  if active then
    let k := g.2.1.val
    let S := if g.1 then J else I
    if k < L ∧ k ∈ S then
      (if g.1 then (-1 : ℤ) ^ remaining else 1) * insertionSign k (S.erase k) *
        signedGuess (coefficient dual g.1 m k) g.2.2.val
    else 0
  else if g = padding L then 1 else 0

private theorem truncate {L M : ℕ} (h : L ≤ M) (f : ℕ → ℤ) :
    (∑ k : Fin M, if k.val < L then f k.val else 0) = ∑ k : Fin L, f k.val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  simp [Fin.natAdd, Fin.castAdd]

private theorem sum_packet {L m : ℕ} (hm : m < L) (dual : Bool) (remaining : ℕ) (I J : Finset ℕ)
    (f : Finset ℕ → Finset ℕ → ℤ) :
    (∑ g : Packet L, localWeight dual true m remaining g I J *
      f (next true g I J).1 (next true g I J).2) =
    ∑ dk : Bool × Fin L,
      if dk.1 then
        (if dk.2.val ∈ J then (-1 : ℤ)^remaining * coefficient dual true m dk.2.val *
          insertionSign dk.2.val (J.erase dk.2.val) * f I (J.erase dk.2.val) else 0)
      else
        (if dk.2.val ∈ I then coefficient dual false m dk.2.val * insertionSign dk.2.val
          (I.erase dk.2.val) * f (I.erase dk.2.val) J else 0) := by
  have hL : L ≤ 2 ^ width L := (Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro del _
  rw [Fintype.sum_prod_type]
  let S := if del then J else I
  let v (k : ℕ) := (if del then (-1 : ℤ)^remaining else 1) * insertionSign k (S.erase k)
  let cont (k : ℕ) := if del then f I (J.erase k) else f (I.erase k) J
  have single (k : Fin (2 ^ width L)) :
      (∑ u : Fin (2 ^ width L), localWeight dual true m remaining (del,k,u) I J *
        f (next true (del,k,u) I J).1 (next true (del,k,u) I J).2) =
      if k.val < L then (if k.val ∈ S then v k * coefficient dual del m k * cont k else 0) else 0 := by
    by_cases h : k.val < L ∧ k.val ∈ S
    · have hu : (∑ u : Fin (2 ^ width L), signedGuess (coefficient dual del m k) u.val) =
            coefficient dual del m k := by
          rw [Fin.sum_univ_eq_sum_range, sum_signedGuess (coefficient_le dual del hm h.1)]
      cases del <;> simp_all [localWeight, v, cont, S, next, ← Finset.sum_mul, ← Finset.mul_sum]
    · cases del <;> simp_all [localWeight, S]
  simp_rw [single]
  rw [truncate hL (fun k => if k ∈ S then v k * coefficient dual del m k * cont k else 0)]
  apply Finset.sum_congr rfl
  intro k _
  cases del <;> simp only [S, v, cont, Bool.false_eq_true, ite_false, ite_true, one_mul] <;>
    split_ifs <;> ring

/-- List of actual factors in the order mask, omitting all inactive orders. -/
def word {L : ℕ} (dual : Bool) (A : Finset ℕ) (ms : List ℕ) :
    List ((Fin L → ℤ) × (Fin L → ℤ)) :=
  (ms.filter (· ∈ A)).map fun m =>
    (fun k => coefficient dual false m k, fun k => coefficient dual true m k)

/-- A witness with a fixed packet at each candidate order. -/
def value {L : ℕ} (dual : Bool) (A : Finset ℕ) : (ms : List ℕ) →
    (Fin ms.length → Packet L) → Finset ℕ → Finset ℕ → ℤ
  | [], _, I, J => if J = I then 1 else 0
  | m :: ms, gs, I, J =>
    let active := decide (m ∈ A)
    let ij := next active (gs 0) I J
    localWeight dual active m (ms.filter (· ∈ A)).length (gs 0) I J *
      value dual A ms (Fin.tail gs) ij.1 ij.2

/-- Summing fixed-width signed guesses gives the same coefficient as the sparse normally ordered word. -/
theorem value_sum {L : ℕ} (dual : Bool) (A : Finset ℕ) (ms : List ℕ)
    (hms : ∀ m ∈ ms, m < L) (I J : Finset ℕ) :
    (∑ gs : Fin ms.length → Packet L, value dual A ms gs I J) =
      ∑ p : ModePath L (word (L := L) dual A ms).length, modeWeight (word dual A ms) p I J := by
  induction ms generalizing I J with
  | nil =>
    change (∑ _ : Fin 0 → Packet L, if J = I then (1 : ℤ) else 0) =
      ∑ _ : Unit, if J = I then (1 : ℤ) else 0
    simp
  | cons m ms ih =>
    have htail := ih (fun a ha => hms _ (List.mem_cons_of_mem _ ha))
    change (∑ gs : Fin (ms.length + 1) → Packet L, value dual A (m :: ms) gs I J) = _
    rw [← (Fin.consEquiv (fun _ : Fin (ms.length+1) => Packet L)).sum_comp
      (fun gs => value dual A (m::ms) gs I J), Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, value, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum]
    by_cases ha : m ∈ A
    · simp only [ha, decide_true]
      rw [sum_packet (hms m List.mem_cons_self) dual _ I J
        (fun U V => ∑ gs : Fin ms.length → Packet L, value dual A ms gs U V)]
      let a : (Fin L → ℤ) × (Fin L → ℤ) := (fun k => coefficient dual false m k, fun k => coefficient dual true m k)
      have he : word (L := L) dual A (m :: ms) = a :: word dual A ms := by
        simp [word, ha, a]
      have hr := congrArg (fun s : List ((Fin L → ℤ) × (Fin L → ℤ)) =>
        ∑ p : ModePath L s.length, modeWeight s p I J) he
      refine Eq.trans ?_ hr.symm
      change _ = ∑ p : (Bool × Fin L) × ModePath L (word dual A ms).length, _
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      rintro ⟨del,k⟩ _
      cases del <;> simp only [modeWeight, Bool.false_eq_true, ite_true, ite_false]
      all_goals split_ifs <;> simp [← Finset.mul_sum, htail, a, word]
    · have he : word (L := L) dual A (m :: ms) = word dual A ms := by
        simp [word, ha]
      have hr := congrArg (fun s : List ((Fin L → ℤ) × (Fin L → ℤ)) =>
        ∑ p : ModePath L s.length, modeWeight s p I J) he
      rw [← htail I J] at hr
      simpa [ha, localWeight, next] using hr.symm

end Crossing.Signed.Padded

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFactorBudget.lean
section

/-! # Polynomial resource bounds for the signed crossing queries

The finite mode checker is compiled with polynomial gate and witness bounds in
the cutoff and homogeneous-slice weight. Its wrapper translates the exposed
one-hot labels to occupation masks. A single polynomial in the wire alphabet
bounds every stage of the iterated crossing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

/-- The label and padding logic around a local mode checker preserves a uniform polynomial
bound on both the number of private choices and the number of Boolean gates. -/
theorem factorChecker_budget {q H E W gates guesses size : ℕ} (hw : W ≤ 2*H)
    (hg : gates ≤ (E+H+W+2)^100) (hu : guesses ≤ (E+H+W+2)^100)
    (hs : size ≤ gates + (W+3*(E+H)+guesses)*(2*q+1) + 2*(2*W+3)) :
    guesses ≤ (q+H+E+2)^210 ∧ size ≤ (q+H+E+2)^210 := by
  let N := q+H+E+2
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hbase : E+H+W+2 ≤ N^2 := by dsimp [N]; ring_nf; omega
  have h100 := Nat.pow_le_pow_left hbase 100
  rw [← pow_mul] at h100
  have a : gates ≤ N^200 := hg.trans h100
  have b : guesses ≤ N^200 := hu.trans h100
  have c : N ≤ N^200 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0<N by omega) (show 1≤200 by decide)
  have lead : W+3*(E+H)+guesses ≤ 6*N^200 := by dsimp [N] at c ⊢; dsimp [N] at b; omega
  have mul : 2*q+1 ≤ 2*N := by dsimp [N]; omega
  have tail : 2*(2*W+3) ≤ 8*N := by dsimp [N]; omega
  have top : N^200 ≤ N^201 := Nat.pow_le_pow_right (by omega) (by decide)
  have absorb : 21 ≤ N^9 := (show 21 ≤ 2^9 by decide).trans (Nat.pow_le_pow_left hN 9)
  refine ⟨b.trans (Nat.pow_le_pow_right (by omega) (by decide : 200 ≤ 210)), ?_⟩
  change size ≤ N^210
  calc
    _ ≤ gates + (W+3*(E+H)+guesses)*(2*q+1) + 2*(2*W+3) := hs
    _ ≤ N^200 + (6*N^200)*(2*N) + 8*N := by gcongr
    _ ≤ 21*N^201 := by
      have hN' := c.trans top
      have prod : (6*N^200)*(2*N) = 12*N^201 := by
        rw [pow_succ N 200]
        change (6*N^200)*(2*N) = (6*2)*(N^200*N)
        exact mul_mul_mul_comm 6 (N^200) 2 N
      rw [prod]
      omega
    _ ≤ N^9 * N^201 := Nat.mul_le_mul_right _ absorb
    _ = N^210 := (pow_add N 9 201).symm

/-- At any of the `D ≤ m` crossing stages, `q + H + E + 2` is at most `(q+2)^2`.
Consequently a bound from the local checker applies with the same polynomial in `q`
to every stage, every orientation, and both sides. -/
theorem factorChecker_stage_budget {q H E D m s : ℕ}
    (hD : D ≤ m) (hm : m ≤ q) (hH : 2*H ≤ q) (hE : E ≤ D*H)
    (h : s ≤ (q+H+E+2)^210) : s ≤ (q+2)^420 := by
  have hE' : E ≤ q^2 := by
    rw [pow_two]
    exact hE.trans (Nat.mul_le_mul (hD.trans hm) (by omega))
  have hb : q+H+E+2 ≤ (q+2)^2 := by ring_nf; omega
  calc
    _ ≤ (q+H+E+2)^210 := h
    _ ≤ ((q+2)^2)^210 := Nat.pow_le_pow_left hb 210
    _ = (q+2)^(2*210) := (pow_mul (q+2) 2 210).symm
    _ = (q+2)^420 := congrArg (fun t : ℕ => (q+2)^t) (by decide : 2*210=420)

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFusionEnergy.lean
section

/-!
# The least energy budget of a fresh wire

Section 4.2 chooses the first positive `H` with `Q(H) > 2H · 2^m`.
Taking logarithms at this budget and at its predecessor gives the exact
leading constant even though the least budget need not be a smooth function.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter VPVNP.Crossing
open scoped Topology

/-- The manuscript's count uses half-integral energies. -/
abbrev stateCountAt (H : ℕ) : ℕ := cutoffCount (2*H)

/-- Growth constant in the manuscript's original, undoubled energy units. -/
noncomputable def countExponent : ℝ := stateExponent * Real.sqrt 2

/-- Equation (4.1), in base two and the original energy units. -/
theorem stateCountAt_limit :
    Tendsto (fun H : ℕ => Real.logb 2 (stateCountAt H) / Real.sqrt H)
      atTop (𝓝 countExponent) := by
  have hh : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2*n) tendsto_id
  apply ((cutoffCount_limit.comp hh).mul_const (Real.sqrt 2)).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  unfold stateCountAt
  field_simp

/-- The constant in the state-count asymptotic is strictly positive. -/
theorem countExponent_pos : 0 < countExponent := mul_pos stateExponent_pos (by positivity)

private theorem logb_over_sqrt :
    Tendsto (fun n : ℕ => Real.logb 2 n / Real.sqrt n) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (Real.log 2)
  rw [zero_div] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Real.logb, Real.sqrt_eq_rpow]
  ring

private noncomputable def netBits (H : ℕ) : ℝ :=
  Real.logb 2 (stateCountAt H) - Real.logb 2 (2*(H:ℝ))

private theorem netBits_rate :
    Tendsto (fun H : ℕ => netBits H / Real.sqrt H) atTop (𝓝 countExponent) := by
  have hinv : Tendsto (fun n : ℕ => (1:ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have lim := stateCountAt_limit.sub (hinv.add logb_over_sqrt)
  simp only [zero_add, sub_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with H hH
  have hpos : (H:ℝ) ≠ 0 := by positivity
  simp only [netBits, Real.logb_mul (by norm_num : (2:ℝ) ≠ 0) hpos, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),
    sub_div, add_div]

private theorem log_cost (H m : ℕ) (hH : 0 < H) :
    Real.logb 2 ((2*H*2^m : ℕ) : ℝ) = Real.logb 2 (2*(H:ℝ)) + m := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat,
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private theorem budget_iff (H m : ℕ) (hH : 0 < H) :
    2*H*2^m < stateCountAt H ↔ (m:ℝ) < netBits H := by
  rw [netBits, lt_sub_iff_add_lt, add_comm, ← log_cost H m hH]
  have h₁ : (0:ℝ) < ((2*H*2^m:ℕ):ℝ) := by positivity
  have h₂ : (0:ℝ) < (stateCountAt H:ℝ) := by exact_mod_cast cutoffCount_pos _
  constructor
  · intro h
    exact Real.logb_lt_logb (by norm_num) h₁ (by exact_mod_cast h)
  · intro h
    by_contra! h'
    exact h.not_ge (Real.logb_le_logb_of_le (by norm_num) h₂ (by exact_mod_cast h'))

private theorem exists_budget (m : ℕ) :
    ∃ H : ℕ, 0 < H ∧ 2*H*2^m < stateCountAt H := by
  have lim := netBits_rate.pos_mul_atTop countExponent_pos
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨H,hH,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (lim.eventually_gt_atTop (m:ℝ))).exists
  have hs : Real.sqrt (H:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hH)).ne'
  exact ⟨H,hH,(budget_iff H m hH).2 (by simpa only [div_mul_cancel₀ _ hs, Function.comp_apply] using h)⟩

/-- Least positive energy cutoff allowing a fresh `m`-bit wire to cross. -/
noncomputable def leastEnergy (m : ℕ) : ℕ := Nat.find (exists_budget m)

/-- The selected cutoff admits the integral crossing at every incoming energy. -/
theorem leastEnergy_spec (m : ℕ) :
    0 < leastEnergy m ∧ 2 * leastEnergy m * 2^m < stateCountAt (leastEnergy m) :=
  Nat.find_spec (exists_budget m)

private theorem count_mono : Monotone stateCountAt := by
  intro i j hij
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.range_mono
    omega
  · intros
    positivity

/-- The least budget diverges with the number of bits in the wire. -/
theorem leastEnergy_atTop : Tendsto leastEnergy atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (stateCountAt b)] with m hm
  by_contra! h
  obtain ⟨hp, hc⟩ := leastEnergy_spec m
  have h1 := count_mono h.le
  have h2 := Nat.lt_two_pow_self (n := m)
  have h3 : 2^m ≤ 2 * leastEnergy m * 2^m := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Adjacent budgets sandwich the wire bits between two copies of the same
state-count asymptotic. Equivalently `H ∼ (m / c)^2`. -/
theorem leastEnergy_sqrt_rate :
    Tendsto (fun m : ℕ => Real.sqrt (leastEnergy m) / m) atTop (𝓝 countExponent⁻¹) := by
  have predTop := (tendsto_sub_atTop_nat 1).comp leastEnergy_atTop
  have hre : Tendsto (fun m : ℕ => (1:ℝ) / (leastEnergy m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_iff (R := ℝ)).mpr leastEnergy_atTop)
  have hratio : Tendsto (fun m : ℕ =>
      Real.sqrt ((leastEnergy m - 1 : ℕ):ℝ) / Real.sqrt (leastEnergy m)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hre
    simp only [sub_zero] at h
    have hs := h.sqrt
    rw [Real.sqrt_one] at hs
    apply hs.congr fun n => ?_
    have hn := (leastEnergy_spec n).1
    rw [← Real.sqrt_div (Nat.cast_nonneg _), Nat.cast_sub hn, Nat.cast_one]
    congr 1
    have hn' : (leastEnergy n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hu := netBits_rate.comp leastEnergy_atTop
  have hl := (netBits_rate.comp predTop).mul hratio
  rw [mul_one] at hl
  have sandwich : Tendsto (fun m : ℕ => m / Real.sqrt (leastEnergy m)) atTop (𝓝 countExponent) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    · filter_upwards [leastEnergy_atTop.eventually_ge_atTop 2] with m hm
      have hn : 0 < leastEnergy m - 1 := by omega
      have no := Nat.find_min (exists_budget m) (show leastEnergy m - 1 < leastEnergy m by omega)
      have hle : netBits (leastEnergy m - 1) ≤ m :=
        le_of_not_gt (fun h => no ⟨hn, (budget_iff _ _ hn).2 h⟩)
      simp only [Function.comp_apply]
      have hden := (Real.sqrt_pos.mpr (show (0:ℝ) < ((leastEnergy m - 1:ℕ):ℝ) by exact_mod_cast hn)).ne'
      rw [div_mul_div_cancel₀ hden]
      exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
    · filter_upwards with m
      obtain ⟨hp,hc⟩ := leastEnergy_spec m
      exact div_le_div_of_nonneg_right ((budget_iff _ _ hp).1 hc).le (Real.sqrt_nonneg _)
  simpa only [inv_div] using sandwich.inv₀ countExponent_pos.ne'

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeneratorGeneric.lean
section

/-!
# Generic truth of Boolean combinations under polynomial maps

For an infinite scalar field, a truth set contains a dense Zariski open set precisely when
it contains the nonvanishing locus of a nonzero polynomial. If the image of a polynomial
map escapes every proper closed set in a finite collection, all their membership tests have
the same generic values before and after substitution. This is the finite-union step of
Corollary 15.6 and places no bound on the number of tests.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Generator

open MvPolynomial Set

/-- Zariski topology on the actual affine points, induced from the prime spectrum. -/
noncomputable abbrev affineTopology (ι K : Type*) [Field K] : TopologicalSpace (ι → K) :=
  TopologicalSpace.induced (pointToPoint (k := K) (K := K)) inferInstance

variable {ι κ K : Type*} [Field K]

/-- Use the affine Zariski topology for the point-set statements in this module. -/
noncomputable local instance pointTopologyGeneric : TopologicalSpace (ι → K) := affineTopology ι K

/-- The coefficient-identity closure used for border circuits is affine topological closure. -/
theorem affine_closure (S : Set (ι → K)) : closure S = imageClosure S := by
  ext x
  rw [closure_induced (f := pointToPoint (k := K) (K := K)), ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    vanishingIdeal_pointToPoint]
  change (∀ q ∈ vanishingIdeal K S, q ∈ vanishingIdeal K {x}) ↔ _
  simp only [mem_vanishingIdeal_iff, forall_mem_singleton]
  rfl

/-- A property holding throughout a dense open subset of affine space. -/
def Generic (S : Set (ι → K)) : Prop := ∃ U : Set (ι → K), IsOpen U ∧ Dense U ∧ U ⊆ S

/-- The basic open set where `p` is nonzero. -/
def principalOpen (p : MvPolynomial ι K) : Set (ι → K) := {x | eval x p ≠ 0}

private theorem principalOpen_isOpen (p : MvPolynomial ι K) : IsOpen (principalOpen p) := by
  apply isClosed_compl_iff.mp
  rw [← closure_subset_iff_isClosed, affine_closure]
  intro x hx
  exact fun hn => hn (hx p (fun _ hy => not_ne_iff.mp hy))

/-- The nonvanishing locus of any nonzero polynomial is Zariski dense. -/
theorem principalOpen_dense [Infinite K] {p : MvPolynomial ι K} (hp : p ≠ 0) :
    Dense (principalOpen p) := by
  rw [dense_iff_closure_eq, affine_closure, eq_univ_iff_forall]
  intro x q hq
  have hprod : q * p = 0 := MvPolynomial.funext fun y => by
    by_cases h : eval y p = 0
    · simp [h]
    · simp [hq y h]
  simp [(mul_eq_zero.mp hprod).resolve_right hp]

/-- Every nonempty affine open contains a nonempty principal open. -/
theorem principalOpen_inside {U : Set (ι → K)} (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧ principalOpen p ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  have hcx : x ∉ imageClosure Uᶜ := by
    rwa [← affine_closure, hu.isClosed_compl.closure_eq, notMem_compl_iff]
  change ¬ ∀ p : MvPolynomial ι K, (∀ y ∈ Uᶜ, eval y p = 0) → eval x p = 0 at hcx
  push Not at hcx
  obtain ⟨p, hpu, hpx⟩ := hcx
  refine ⟨p, fun e => hpx (e ▸ map_zero _), fun y hy => ?_⟩
  by_contra hyn
  exact hy (hpu y hyn)

/-- Over an infinite field, a generic property holds on a nonempty principal open, and conversely. -/
theorem generic_iff [Infinite K] (S : Set (ι → K)) :
    Generic S ↔ ∃ p : MvPolynomial ι K, p ≠ 0 ∧ principalOpen p ⊆ S := by
  constructor
  · rintro ⟨U, hu, hd, hus⟩
    obtain ⟨p, hp, hpu⟩ := principalOpen_inside hu hd.nonempty
    exact ⟨p, hp, hpu.trans hus⟩
  · rintro ⟨p, hp, hsub⟩
    exact ⟨_, principalOpen_isOpen p, principalOpen_dense hp, hsub⟩

private theorem generic_congr_on [Infinite K] {S T U : Set (ι → K)}
    (hu : Generic U) (h : ∀ x ∈ U, (x ∈ S ↔ x ∈ T)) : Generic S ↔ Generic T := by
  obtain ⟨p, hp, hpu⟩ := (generic_iff U).mp hu
  have forward (A B : Set (ι → K)) (e : ∀ x ∈ U, x ∈ A → x ∈ B) :
      Generic A → Generic B := by
    intro ha
    obtain ⟨q, hq, hqa⟩ := (generic_iff A).mp ha
    refine (generic_iff B).mpr ⟨p * q, mul_ne_zero hp hq, fun x hx => ?_⟩
    change eval x (p * q) ≠ 0 at hx
    rw [map_mul, mul_ne_zero_iff] at hx
    exact e x (hpu hx.1) (hqa hx.2)
  exact ⟨forward S T fun x hx => (h x hx).mp, forward T S fun x hx => (h x hx).mpr⟩

/-- A proper algebraic set missed by one image point has a polynomial equation whose
pullback along the map is a nonzero polynomial. -/
theorem exists_pulled_equation {Z : Set (ι → K)} (hz : IsClosed Z)
    (G : ι → MvPolynomial κ K) (hes : ¬ range (fun t i => eval t (G i)) ⊆ Z) :
    ∃ p : MvPolynomial ι K, (∀ x ∈ Z, eval x p = 0) ∧ eval₂ C G p ≠ 0 := by
  rw [Set.not_subset] at hes
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hes
  rw [← hz.closure_eq, affine_closure] at ht
  change ¬ ∀ p : MvPolynomial ι K, (∀ x ∈ Z, eval x p = 0) → eval _ p = 0 at ht
  push Not at ht
  obtain ⟨p, hp, hpt⟩ := ht
  refine ⟨p, hp, fun e => hpt ?_⟩
  have pull : eval t (eval₂ C G p) = eval (fun i => eval t (G i)) p := by
    rw [eval_eval₂]
    have : (eval t).comp C = RingHom.id K := by ext; simp
    rw [this, eval₂_id]
  rw [← pull, e, map_zero]

private theorem generic_constant {α : Type*} (c : Prop) : Generic {_x : α → K | c} ↔ c := by
  constructor
  · rintro ⟨U, _, hd, hU⟩
    obtain ⟨x, hx⟩ := hd.nonempty
    exact hU hx
  · intro hc
    exact ⟨univ, isOpen_univ, dense_univ, fun _ _ => hc⟩

/-- Every finite Boolean combination of closed-set tests preserves its generic truth value
under a polynomial map escaping each proper test set. The Boolean truth table is arbitrary. -/
theorem generic_boolean_pullback [Infinite K] {j : Type*} [Fintype j] (Z : j → Set (ι → K))
    (closed : ∀ i, IsClosed (Z i)) (G : ι → MvPolynomial κ K)
    (escapes : ∀ i, Z i ≠ univ → ¬ range (fun t k => eval t (G k)) ⊆ Z i)
    (test : (j → Prop) → Prop) :
    Generic {x | test (fun i => x ∈ Z i)} ↔
      Generic {t | test (fun i => (fun k => eval t (G k)) ∈ Z i)} := by
  classical
  have hchoose (i : j) : ∃ p : MvPolynomial ι K, eval₂ C G p ≠ 0 ∧
      (Z i ≠ univ → ∀ x ∈ Z i, eval x p = 0) := by
    by_cases hi : Z i = univ
    · exact ⟨1, by simp, fun h => (h hi).elim⟩
    obtain ⟨p, hp, hG⟩ := exists_pulled_equation (closed i) G (escapes i hi)
    exact ⟨p, hG, fun _ => hp⟩
  choose p hGp hz using hchoose
  let q := ∏ i, p i
  have hGq : eval₂ C G q ≠ 0 := by
    change eval₂Hom C G (∏ i, p i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hGp i
  have hq : q ≠ 0 := fun e => hGq (e ▸ map_zero (eval₂Hom C G))
  have value (x : ι → K) (hx : eval x q ≠ 0) :
      (fun i => x ∈ Z i) = (fun i => Z i = univ) := by
    change eval x (∏ i, p i) ≠ 0 at hx
    rw [map_prod, Finset.prod_ne_zero_iff] at hx
    funext i
    apply propext
    exact ⟨fun hi => by_contra fun h => hx i (Finset.mem_univ i) (hz i h x hi), fun h => h ▸ mem_univ x⟩
  let c := test (fun i => Z i = univ)
  trans c
  · rw [← generic_constant (K := K) (α := ι) c]
    apply generic_congr_on (U := principalOpen q)
      ((generic_iff _).mpr ⟨q, hq, subset_rfl⟩)
    intro x hx
    change test (fun i => x ∈ Z i) ↔ c
    rw [value x hx]
  · symm
    rw [← generic_constant (K := K) (α := κ) c]
    apply generic_congr_on (U := principalOpen (eval₂ C G q))
      ((generic_iff _).mpr ⟨_, hGq, subset_rfl⟩)
    intro t ht
    change eval t (eval₂ C G q) ≠ 0 at ht
    rw [eval_eval₂] at ht
    have : (eval t).comp C = RingHom.id K := by ext; simp
    rw [this, eval₂_id] at ht
    change test (fun i => (fun k => eval t (G k)) ∈ Z i) ↔ c
    rw [value _ ht]

end Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelISAPassImage.lean
section

/-! # Prefix images of the cache of conditional label means -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open scoped BigOperators

/-- Directory address and the two incident contributions for each bin ordinal. -/
structure PassBins where
  /-- Address of the current total in the shared cache. -/
  addr : ℕ → ℕ
  /-- Contribution to remove from the current total on committing a label. -/
  before : ℕ → ℕ
  /-- Contribution to add after committing the label. -/
  after : ℕ → ℕ

/-- Committing the first bins replaces their old incident contributions by the new ones. -/
def PassBins.image (b : PassBins) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | i+1 => Function.update (b.image m i) (b.addr i)
      (b.image m i (b.addr i) - b.before i + b.after i)

/-- A bin pass leaves each address outside the visited prefix intact. -/
theorem PassBins.image_off (b : PassBins) (m : ℕ → ℕ) (i a : ℕ)
    (outside : ∀ j < i, a ≠ b.addr j) : b.image m i a = m a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [PassBins.image, Function.update_of_ne (outside i (Nat.lt_succ_self _))]
    exact ih fun j hj => outside j (Nat.lt_succ_of_lt hj)

/-- On a directory of distinct addresses, every visited cache word has its new total. -/
theorem PassBins.image_at (b : PassBins) (m : ℕ → ℕ) (i j : ℕ) (hj : j < i)
    (distinct : ∀ x < i, ∀ y < i, b.addr x = b.addr y → x = y) :
    b.image m i (b.addr j) = m (b.addr j) - b.before j + b.after j := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : j = i
    · subst j
      rw [PassBins.image, Function.update_self, b.image_off m i (b.addr i)]
      intro k hk eq
      have := distinct i (by omega) k (by omega) eq
      omega
    · have ne : b.addr j ≠ b.addr i := fun he => h (distinct j hj i (by omega) he)
      rw [PassBins.image, Function.update_of_ne ne]
      exact ih (by omega) fun x hx y hy => distinct x (by omega) y (by omega)

/-- Sum of cached mean times the trial's new incident contribution on the visited prefix. -/
def PassBins.score (b : PassBins) (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, m (b.addr j) * b.after j

/-- One new score term is added by advancing the bin ordinal. -/
theorem PassBins.score_succ (b : PassBins) (m : ℕ → ℕ) (i : ℕ) :
    b.score m (i+1) = b.score m i + m (b.addr i) * b.after i := by
  simp [score, Finset.sum_range_succ]

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

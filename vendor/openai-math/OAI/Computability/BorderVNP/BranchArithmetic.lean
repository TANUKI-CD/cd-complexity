-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.BranchChartIndependent
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import OAI.Computability.BorderVNP.CubeFirstMinimum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.Computability.BorderVNP.PackedCuts
import OAI.Computability.BorderVNP.CrossingProfileValue
import OAI.Computability.BorderVNP.GeneratorNormalization
import Mathlib.FieldTheory.Finite.Valuation

-- OAI/Computability/BorderVNP/BranchRelationsBaseChange.lean
section

/-! # Base change of graph relations

The deformation component initially gives a point satisfying the graph equations
over the constant field. Effective avoidance is performed over the field of rational
functions in the deformation parameter. The two tests agree on that component:
expand an extension-field equation in an independent finite set of coefficient
scalars and test each coefficient polynomial on the rationally parametrized graph.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K T L I : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra T L]
  [Algebra K L] [IsScalarTower K T L] {m : ℕ}

set_option maxHeartbeats 800000 in
/-- A polynomial over an extension is a finite combination of polynomials over its base
with linearly independent coefficient multipliers. -/
theorem decompose_extension_polynomial (p : MvPolynomial I T) :
    ∃ (n : ℕ) (b : Fin n → T) (P : Fin n → MvPolynomial I K),
      LinearIndependent K b ∧ p = ∑ i, C (b i) * map (algebraMap K T) (P i) := by
  classical
  let c (a : p.support) := p.coeff a.val
  let S := Submodule.span K (Set.range c)
  have : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range c)
  let B := Module.finBasis K S
  let v (a : p.support) : S := ⟨c a, Submodule.subset_span ⟨a, rfl⟩⟩
  let r (a : p.support) (i : Fin (Module.finrank K S)) := B.repr (v a) i
  let b (i : Fin (Module.finrank K S)) := S.subtype (B i)
  let P (i : Fin (Module.finrank K S)) := ∑ a : p.support, monomial a.val (r a i)
  have hb : LinearIndependent K b := B.linearIndependent.map' S.subtype (Submodule.ker_subtype _)
  have hcoeff (a : p.support) : ∑ i, b i * algebraMap K T (r a i) = c a := by
    have h := congrArg S.subtype (B.sum_repr (v a))
    have hv : S.subtype (v a) = c a := rfl
    rw [hv] at h
    calc
      _ = ∑ i, r a i • b i := Finset.sum_congr rfl fun i _ => by
        rw [Algebra.smul_def, mul_comm]
      _ = c a := by simpa only [r, b, map_sum, map_smul] using h
  refine ⟨_, b, P, hb, ?_⟩
  simp only [P, map_sum, Finset.mul_sum, map_monomial, C_mul_monomial]
  rw [Finset.sum_comm]
  simp_rw [← map_sum, hcoeff]
  exact p.as_sum.trans (Finset.sum_coe_sort _ _).symm

/-- Equations over the extension field holding on all base points also hold at
any extension-valued point satisfying the base-field vanishing ideal. -/
theorem extend_ground_relations (S : Set (I → K)) (z : I → L)
    (hz : ∀ q : MvPolynomial I K, (∀ x ∈ S, eval x q = 0) → aeval z q = 0)
    (p : MvPolynomial I T) (hp : ∀ x ∈ S, eval (algebraMap K T ∘ x) p = 0) : aeval z p = 0 := by
  obtain ⟨n, b, P, hb, rfl⟩ := decompose_extension_polynomial (K := K) p
  have he (x) (hx : x ∈ S) : ∀ i, eval x (P i) = 0 := by
    apply Fintype.linearIndependent_iff.mp hb
    have h := hp x hx
    simpa only [map_sum, map_mul, eval_C, ← map_eval, Algebra.smul_def, mul_comm] using h
  have map_eval' (q : MvPolynomial I K) : aeval z (map (algebraMap K T) q) = aeval z q := by
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K T L]
    rfl
  simp only [map_sum, map_mul, map_eval', hz _ (fun x hx => he x hx _), mul_zero, Finset.sum_const_zero]

/-- Formal vanishing on the generic rational chart is equivalent to vanishing at
all base-field affine parameters off the common denominator. -/
theorem generic_rational_relation_iff [Infinite K] (den : MvPolynomial (Fin m) K)
    (num : I → MvPolynomial (Fin m) K) (hd : den ≠ 0) (p : MvPolynomial I K) :
    aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (num i) / algebraMap _ _ den) p = 0 ↔
      ∀ z : Fin m → K, eval z den ≠ 0 → eval (fun i => eval z (num i) / eval z den) p = 0 := by
  refine ⟨specialize_rational_relation den num hd p, fun h => ?_⟩
  let F := clearedSubstitution den num p.totalDegree p
  have hF : F * den = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul, map_zero]
    by_cases he : eval z den = 0
    · rw [he, mul_zero]
    · have hs := eval_clearedSubstitution z (fun i => eval z (num i) / eval z den) den num
          (fun i => div_mul_cancel₀ _ he) p le_rfl
      change eval z F = eval _ p * _ at hs
      rw [hs, h z he, zero_mul, zero_mul]
  have hzero := (mul_eq_zero.mp hF).resolve_right hd
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have hd' : inc den ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr hd
  have h := eval_clearedSubstitution (affineParameter m K) (fun i => inc (num i) / inc den) den num
    (fun i => by rw [eval_affineParameter, eval_affineParameter]; exact div_mul_cancel₀ _ hd') p le_rfl
  change aeval _ F = _ at h
  rw [hzero, map_zero, eval_affineParameter] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ hd')

/-- An extension-field equation for a rational chart vanishes on a point satisfying
every base-field equation of the same chart. -/
theorem rational_kernel_baseChange [Infinite K] (den : MvPolynomial (Fin m) K)
    (num : I → MvPolynomial (Fin m) K) (hd : den ≠ 0) (z : I → L)
    (hz : ∀ q : MvPolynomial I K, aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (num i) /
      algebraMap _ _ den) q = 0 → aeval z q = 0) (p : MvPolynomial I T)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin m) T) (map (algebraMap K T) (num i)) /
      algebraMap _ _ (map (algebraMap K T) den)) p = 0) : aeval z p = 0 := by
  let S := {y : I → K | ∃ x : Fin m → K, eval x den ≠ 0 ∧ y = fun i => eval x (num i) / eval x den}
  apply extend_ground_relations S z
  · intro q hq
    apply hz q
    apply (generic_rational_relation_iff den num hd q).mpr
    intro x hx
    exact hq _ ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    let inc := algebraMap K T
    have hn := (map_ne_zero_iff (map inc) (map_injective _ inc.injective)).mpr hd
    have hx' : eval (inc ∘ x) (map inc den) ≠ 0 := by
      rw [← map_eval]
      exact (map_ne_zero_iff inc inc.injective).mpr hx
    have h := specialize_rational_relation (map inc den) (fun i => map inc (num i)) hn p hp (inc ∘ x) hx'
    have e : (fun i => eval (inc ∘ x) (map inc (num i)) / eval (inc ∘ x) (map inc den)) =
        inc ∘ (fun i => eval x (num i) / eval x den) := by
      funext i
      rw [← map_eval, ← map_eval, ← map_div₀]
      rfl
    rw [e] at h
    exact h

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchAffineJacobian.lean
section

/-! # The Jacobian in the original affine parameters

The cleared deformation equations are expressed in the original affine coordinates.
At a root their Jacobian differs by a nonzero row factor from the quotient-rule matrix
of the displacement map. Its leading term in the deformation parameter is the chart
change. At a single coordinate point this chart change is diagonal with entries `±1`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra T L] {m : ℕ}

/-- Original-affine-coordinate denominator for chart `k`. -/
noncomputable def affineChartDen (k : Option (Fin m)) : MvPolynomial (Fin m) K := k.elim 1 X

/-- Original-affine-coordinate numerator of the `j`th independent chart variable. -/
noncomputable def affineChartNum (k : Option (Fin m)) (j : Fin m) : MvPolynomial (Fin m) K :=
  (chartIndex k j).elim 1 X

/-- The chart numerator and denominator degrees in the affine parameters. -/
theorem affineChart_degrees (k : Option (Fin m)) :
    (affineChartDen (K := K) k).totalDegree ≤ 1 ∧
      ∀ j, (affineChartNum (K := K) k j).totalDegree ≤ 1 := by
  constructor
  · cases k <;> simp [affineChartDen]
  · intro j
    rcases h : chartIndex k j with _ | i <;> simp [affineChartNum, h]

omit [Algebra K T] in
private theorem generic_two_matrix (inc : K →+* T) (lift : Polynomial K →+* T)
    (hi : Function.Injective lift) (hc : ∀ k, lift (Polynomial.C k) = inc k)
    (A B : Matrix (Fin m) (Fin m) K) (hB : B.det ≠ 0) :
    (inc.mapMatrix A + (lift Polynomial.X) • inc.mapMatrix B).det ≠ 0 := by
  let t := lift Polynomial.X
  have hfactor : inc.mapMatrix A + t • inc.mapMatrix B =
      (Matrix.scalar (Fin m) t + inc.mapMatrix (A*B⁻¹)) * inc.mapMatrix B := by
    rw [add_mul, ← map_mul, B.nonsing_inv_mul_cancel_right _ (isUnit_iff_ne_zero.mpr hB), add_comm]
    congr 1
    rw [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  rw [hfactor, Matrix.det_mul, ← RingHom.map_det]
  exact mul_ne_zero (determinant_generic_scalar inc lift hi hc _) ((map_ne_zero_iff inc inc.injective).mpr hB)

private theorem chart_jacobian_at_axis (k : Option (Fin m)) :
    let z : Fin m → K := fun i => if k = some i then 1 else 0
    (eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) (affineChartNum k)) =
      Matrix.diagonal (fun i => if k = some i then (-1 : K) else 1) := by
  intro z
  ext i j
  cases k with
  | none =>
    by_cases h : i = j <;> simp [jacobianNumerator, affineChartDen, affineChartNum, chartIndex,
      Matrix.scalar, Matrix.diagonal, Pi.single_apply, h]
  | some k =>
    by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hij : i = j <;>
      simp_all [jacobianNumerator, affineChartDen, affineChartNum, chartIndex,
        Matrix.scalar, Matrix.diagonal, Pi.single_apply, z, eq_comm]

/-- Determinant numerator for `Aᵢ(x) / den(x) + t zᵢ(x)`, written in the original
affine variables. -/
noncomputable def affineDisplacementJacobian (k : Option (Fin m)) (t : T)
    (A : Fin m → MvPolynomial (Fin m) T) : MvPolynomial (Fin m) T :=
  (jacobianNumerator 0 (affineChartDen k) (fun i => A i + C t * affineChartNum k i)).det

private theorem affine_displacement_pencil (k : Option (Fin m)) (t : T) (z : Fin m → K)
    (A : Fin m → MvPolynomial (Fin m) K) :
    let inc := algebraMap K T
    (eval (inc ∘ z)).mapMatrix (jacobianNumerator 0 (affineChartDen k)
      (fun i => map inc (A i) + C t * affineChartNum k i)) =
      inc.mapMatrix ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) A)) +
      t • inc.mapMatrix ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) (affineChartNum k))) := by
  intro inc
  have hd : map inc (affineChartDen (K := K) k) = affineChartDen (K := T) k := by
    cases k <;> simp [affineChartDen]
  have hn (i) : map inc (affineChartNum (K := K) k i) = affineChartNum (K := T) k i := by
    cases he : chartIndex k i <;> simp [affineChartNum, he]
  ext i j
  simp only [jacobianNumerator, map_zero, zero_mul, Matrix.scalar, zero_add,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, map_mul, map_add, pderiv_C_mul, eval_C]
  rw [← hd, ← hn, pderiv_map, pderiv_map, pderiv_map]
  simp only [← map_eval]
  ring

/-- The actual affine-coordinate displacement determinant is a nonzero polynomial over
the rational deformation field, in every characteristic. -/
theorem affineDisplacementJacobian_generic [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (k : Option (Fin m)) (A : Fin m → MvPolynomial (Fin m) K) :
    affineDisplacementJacobian k (algebraMap (Polynomial K) T Polynomial.X)
      (fun i => map (algebraMap K T) (A i)) ≠ 0 := by
  let z : Fin m → K := fun i => if k = some i then 1 else 0
  let inc := algebraMap K T
  let lift := algebraMap (Polynomial K) T
  have hB : ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) (affineChartNum k))).det ≠ 0 := by
    rw [chart_jacobian_at_axis (K := K) k, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split <;> simp
  have hn := generic_two_matrix inc lift (IsFractionRing.injective _ _)
    (fun a => (IsScalarTower.algebraMap_apply K (Polynomial K) T a).symm)
    ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) A)) _ hB
  intro hz
  have h := congrArg (eval (inc ∘ z)) hz
  change eval (inc ∘ z) (jacobianNumerator 0 (affineChartDen k)
    (fun i => map inc (A i) + C (lift Polynomial.X) * affineChartNum k i)).det = _ at h
  rw [RingHom.map_det, affine_displacement_pencil, map_zero] at h
  exact hn h

/-- A degree bound on the affine displacement determinant, independent of the target. -/
theorem affineDisplacementJacobian_degree (k : Option (Fin m)) (t : T)
    (A : Fin m → MvPolynomial (Fin m) T) {d : ℕ} (hd : 1 ≤ d) (hA : ∀ i, (A i).totalDegree ≤ d) :
    (affineDisplacementJacobian k t A).totalDegree ≤ m*(2*d) := by
  obtain ⟨hb, hn⟩ := affineChart_degrees (K := T) k
  have h (i) : (A i + C t * affineChartNum k i).totalDegree ≤ d := by
    apply (totalDegree_add ..).trans (max_le (hA i) _)
    exact (totalDegree_mul ..).trans (by simpa using (hn i).trans hd)
  simpa [affineDisplacementJacobian] using jacobianNumerator_det_degree 0 _ _ (hb.trans hd) h

/-- The original affine row after clearing the common chart denominator. -/
noncomputable def affineRow (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (v : Fin m → T) (i : Fin m) : MvPolynomial (Fin m) T :=
  A i + C t * affineChartNum k i - C (t*v i) * affineChartDen k

/-- Nonvanishing of the target-independent numerator at a root gives a nonsingular
Jacobian for the actual cleared affine equations. -/
theorem nonsingular_affineRow (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (v : Fin m → T) (x : Fin m → L) (hroot : ∀ i, aeval x (affineRow k t A v i) = 0)
    (hn : aeval x (affineDisplacementJacobian k t A) ≠ 0) :
    (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))).det ≠ 0 := by
  let P := fun i => A i + C t * affineChartNum k i
  let den := affineChartDen (K := T) k
  have hr (i) : aeval x (P i) = algebraMap T L (t*v i) * aeval x den := by
    have h := hroot i
    change aeval x (P i - C _ * den) = 0 at h
    simpa only [map_sub, map_mul, aeval_C, sub_eq_zero] using h
  have he : (aeval x).mapMatrix (jacobianNumerator 0 den P) =
      (aeval x den) • (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))) := by
    ext i j
    change _ = _ * aeval x (pderiv j (P i - C (t*v i) * den))
    rw [(pderiv j).map_sub, pderiv_C_mul]
    simp only [jacobianNumerator, map_zero, zero_mul, Matrix.scalar, zero_add, AlgHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, map_sub, map_mul, aeval_C, hr]
    ring
  change aeval x (jacobianNumerator 0 den P).det ≠ 0 at hn
  rw [(aeval x).map_det, he, Matrix.det_smul] at hn
  exact (mul_ne_zero_iff.mp hn).2

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchTarget.lean
section

/-! # Choosing the constant displacement in Proposition 9.2

A single target over a finite extension avoids both the parameter boundary and the
zero of the deformed Jacobian. The construction works over the rational function
field in `t`, but the coordinates of the displacement are constants. The displayed
bound controls the cardinality of their finite advice field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K T I : Type*} [Field K] [Field T] [Algebra K T] {m d D : ℕ}

/-- Total degree of the target equation used to choose the finite grid. -/
def displacementDegree (h tableDegree rowDegree : ℕ) : ℕ :=
  perronSimplexBound (h+1) ((h*(2*rowDegree)+1)*(tableDegree+1)+1)

/-- The product of the boundary coordinate and the cleared Jacobian determinant
on the specified chart. -/
noncomputable def chartException (k : Option (Fin m)) (t : T)
    (den : MvPolynomial (Fin m) T) (num : Fin m → MvPolynomial (Fin m) T) :
    MvPolynomial (Option (Fin m) ⊕ I) T :=
  X (.inl none) * rename (Sum.inl ∘ chartIndex k) (jacobianNumerator t den num).det

/-- One polynomial identity excludes the boundary and singular locus on all generic
fibers over targets where its left side is nonzero. -/
theorem graph_deformation_exception [Infinite K] [Infinite T] [Algebra (Polynomial K) T]
    [IsScalarTower K (Polynomial K) T] [IsFractionRing (Polynomial K) T]
    (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m)) (hd : ∀ i, (Y i).totalDegree ≤ d)
    (den : MvPolynomial (Fin m) K) (num : Fin m → MvPolynomial (Fin m) K) (hne : den ≠ 0)
    (hden : den.totalDegree ≤ D) (hnum : ∀ j, (num j).totalDegree ≤ D)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T) (hψ : ∀ i, (ψ i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let exc : MvPolynomial (Option (Fin m) ⊕ I) T :=
      chartException k t (map (algebraMap K T) den) (fun i => map (algebraMap K T) (num i))
    ∃ f : MvPolynomial (Fin m) T, f ≠ 0 ∧ f.totalDegree ≤ displacementDegree m d D ∧
      ∃ q, graphChartMap Y k (aeval ψ f - exc*q) = 0 := by
  let inc := algebraMap K T
  let t := algebraMap (Polynomial K) T Polynomial.X
  let J := (jacobianNumerator t (map inc den) (fun i => map inc (num i))).det
  have hJ : J ≠ 0 := generic_jacobianNumerator_ne_zero den num hne
  have hN : graphChartMap Y k (X (.inl none)) ≠ 0 := by
    change eval₂Hom _ _ (X _) ≠ 0
    rw [eval₂Hom_X']
    change 1 / homogeneousParameters (Fin m) T k ≠ 0
    cases k with
    | none => simp [homogeneousParameters]
    | some i =>
      apply div_ne_zero one_ne_zero
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero i)
  let exc : MvPolynomial (Option (Fin m) ⊕ I) T := X (.inl none) * rename (Sum.inl ∘ chartIndex k) J
  have he : graphChartMap Y k exc ≠ 0 := by
    change graphChartMap Y k (_ * _) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hN (graphChart_rename_ne_zero Y k J hJ)
  have hm (p : MvPolynomial (Fin m) K) : (map inc p).totalDegree = p.totalDegree := by
    simp only [totalDegree, support_map_of_injective p inc.injective]
  have hJD : J.totalDegree ≤ m*(2*D) := by
    simpa using jacobianNumerator_det_degree t (map inc den) (fun i => map inc (num i))
      ((hm den) ▸ hden) (fun i => (hm (num i)) ▸ hnum i)
  have hED : exc.totalDegree ≤ m*(2*D)+1 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    exact Nat.add_le_add_right ((totalDegree_rename_le ..).trans hJD) _
  exact graphChart_bad_locus Y k hd exc ψ he hED (fun i => (hψ i).trans (by omega))

/-- Choose a finite extension and a single constant target for the generic deformation.
Its field cardinality is at most the ground cardinality times the target degree bound. -/
theorem exists_good_displacement (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K]
    [IsAlgClosed K] [Infinite T] [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m))
    (hd : ∀ i, (Y i).totalDegree ≤ d) (den : MvPolynomial (Fin m) K)
    (num : Fin m → MvPolynomial (Fin m) K) (hne : den ≠ 0) (hden : den.totalDegree ≤ D)
    (hnum : ∀ j, (num j).totalDegree ≤ D) (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T)
    (hψ : ∀ i, (ψ i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let exc : MvPolynomial (Option (Fin m) ⊕ I) T :=
      chartException k t (map (algebraMap K T) den) (fun i => map (algebraMap K T) (num i))
    ∃ E : IntermediateField E₀ K, Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (displacementDegree m d D) 1 ∧
      ∃ (v : Fin m → E) (f : MvPolynomial (Fin m) T),
        eval (fun i => algebraMap K T (v i : K)) f ≠ 0 ∧
        ∃ q, graphChartMap Y k (aeval ψ f - exc*q) = 0 := by
  classical
  obtain ⟨f, hf, hfd, q, hq⟩ := graph_deformation_exception Y k hd den num hne hden hnum ψ hψ
  obtain ⟨E, hE, hlo, hhi⟩ := exists_gridExtension E₀ K (displacementDegree m d D)
  let := Fintype.ofFinite E
  let inc := (algebraMap K T).comp E.subtype
  obtain ⟨v, hv⟩ := exists_constants_avoiding inc (fun _ : Fin 1 => f) (fun _ => hf)
    (by simpa [← Nat.card_eq_fintype_card] using hfd.trans_lt hlo)
  exact ⟨E, hE, hhi, v, f, hv 0, q, hq⟩

/-- At a graph point above a good target both the boundary coordinate and the chart
Jacobian numerator are nonzero. This applies to points over arbitrary extensions. -/
theorem good_displacement_regular {L : Type*} [Field L] [Algebra T L]
    (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m)) (t : T)
    (den : MvPolynomial (Fin m) T) (num : Fin m → MvPolynomial (Fin m) T)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T)
    (f : MvPolynomial (Fin m) T) (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap Y k (aeval ψ f - chartException k t den num * q) = 0)
    (z : Option (Fin m) ⊕ I → L) (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval z).toRingHom)
    (hf : aeval (fun i => aeval z (ψ i)) f ≠ 0) :
    z (.inl none) ≠ 0 ∧ aeval (z ∘ Sum.inl ∘ chartIndex k) (jacobianNumerator t den num).det ≠ 0 := by
  have h : aeval z (aeval ψ f - chartException k t den num * q) = 0 := hz he
  rw [map_sub, map_mul, sub_eq_zero, ← AlgHom.comp_apply (aeval z) (aeval ψ), comp_aeval] at h
  rw [h, mul_ne_zero_iff] at hf
  simpa only [chartException, map_mul, aeval_X, aeval_rename, mul_ne_zero_iff, Function.comp_assoc]
    using hf.1

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchTargetBaseChange.lean
section

/-! # Applying generic-target avoidance to the deformation component

A point of the graph over the original constants satisfies the extended graph relations
over the parameter field. This lets the single chosen constant target enforce chart
regularity and Jacobian nonsingularity on the actual generic deformation fiber.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m : ℕ}

private noncomputable def paramHomogeneous (j : Option (Fin m)) : MvPolynomial (Fin m) K :=
  j.elim 1 X

private noncomputable def graphNums (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m)) :
    Option (Fin m) ⊕ I → MvPolynomial (Fin m) K :=
  Sum.elim paramHomogeneous (fun i => Y i * paramHomogeneous k)

private theorem generic_graph_eq (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (p : MvPolynomial (Option (Fin m) ⊕ I) K) :
    graphChartMap Y k p = aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (graphNums Y k i) /
      algebraMap _ _ (paramHomogeneous (K := K) k)) p := by
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have eq (j : Option (Fin m)) : inc (paramHomogeneous j) = homogeneousParameters (Fin m) K j := by
    cases j <;> simp [paramHomogeneous, homogeneousParameters, inc]
  have hn : inc (paramHomogeneous k) ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases k <;> simp [paramHomogeneous]
  rw [← graphChartAlgHom_toRingHom]
  change aeval (graphValues Y k) p = _
  congr 2
  funext j
  cases j with
  | inl j => exact (congrArg₂ (· / ·) (eq j) (eq k)).symm
  | inr i =>
    change inc (eval₂Hom C Y (X i)) = inc (Y i * paramHomogeneous k) / inc (paramHomogeneous k)
    rw [eval₂Hom_X', map_mul, mul_div_cancel_right₀ _ hn]

/-- A point over any common extension satisfying the base graph equations satisfies
the graph equations after extension of constants. -/
theorem graphChart_kernel_baseChange [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (z : Option (Fin m) ⊕ I → L)
    (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom) :
    RingHom.ker (graphChartMap (fun i => map (algebraMap K T) (Y i)) k) ≤
      RingHom.ker (aeval (R := T) z).toRingHom := by
  intro p hp
  let inc := algebraMap K T
  have hd (j : Option (Fin m)) : map inc (paramHomogeneous j) = paramHomogeneous j := by
    cases j <;> simp [paramHomogeneous]
  have hn (j) : graphNums (fun i => map inc (Y i)) k j = map inc (graphNums Y k j) := by
    cases j <;> simp [graphNums, hd]
  refine rational_kernel_baseChange (paramHomogeneous k) (graphNums Y k)
    (by cases k <;> simp [paramHomogeneous]) z ?_ p ?_
  · intro q hq
    apply hz
    change graphChartMap Y k q = 0
    rwa [generic_graph_eq]
  · change graphChartMap (fun i => map inc (Y i)) k p = 0 at hp
    rw [generic_graph_eq] at hp
    simp_rw [hn] at hp
    rw [hd]
    exact hp

/-- Good target values force both chart regularity and generic Jacobian nonsingularity
on points of the original constant-field graph. -/
theorem good_displacement_on_base_graph [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (t : T) (den : MvPolynomial (Fin m) T)
    (num : Fin m → MvPolynomial (Fin m) T) (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T)
    (f : MvPolynomial (Fin m) T) (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval ψ f - chartException k t den num * q) = 0)
    (z : Option (Fin m) ⊕ I → L)
    (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom)
    (v : Fin m → T) (hv : eval v f ≠ 0) (hψ : ∀ i, aeval z (ψ i) = algebraMap T L (v i)) :
    z (.inl none) ≠ 0 ∧ aeval (z ∘ Sum.inl ∘ chartIndex k) (jacobianNumerator t den num).det ≠ 0 := by
  apply good_displacement_regular _ k t den num ψ f q he z (graphChart_kernel_baseChange Y k z hz)
  rw [funext hψ]
  have eq (p : MvPolynomial (Fin m) T) :
      aeval (fun i => algebraMap T L (v i)) p = algebraMap T L (eval v p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [eq]
  exact (map_ne_zero_iff _ (algebraMap T L).injective).mpr hv

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchAffineTarget.lean
section

/-! # A good constant target for the cleared affine equations

Clear the affine displacement determinant in graph coordinates using
`xⱼ = z_(some j) / z_none`. Multiplying by `z_none` excludes the parameter boundary as
well. A single short constant target therefore gives the nonsingular Jacobian of the
actual affine rows on each generic deformation component through a retained point.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m d D : ℕ}

/-- Polynomial on the graph obtained by clearing the affine determinant to degree `s`
and multiplying by the boundary coordinate. -/
noncomputable def affineChartException (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (s : ℕ) : MvPolynomial (Option (Fin m) ⊕ I) T :=
  X (.inl none) * clearedSubstitution (X (.inl none)) (fun i => X (.inl (some i))) s
    (affineDisplacementJacobian k t A)

/-- On any finite-parameter point of the graph the affine determinant is recovered
from the exceptional polynomial by a nonzero power of the boundary coordinate. -/
theorem aeval_affineChartException (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (s : ℕ) (hD : (affineDisplacementJacobian k t A).totalDegree ≤ s)
    (z : Option (Fin m) ⊕ I → L) (x : Fin m → L) (hx : ∀ i, x i * z (.inl none) = z (.inl (some i))) :
    aeval z (affineChartException k t A s) =
      z (.inl none) * (aeval x (affineDisplacementJacobian k t A) * z (.inl none)^s) := by
  rw [affineChartException, map_mul, aeval_X, eval_clearedSubstitution z x _ _
    (fun i => by simpa only [aeval_X] using hx i) _ hD, aeval_X]

private theorem graph_affine_exception (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m))
    (t : T) (A : Fin m → MvPolynomial (Fin m) T) (s : ℕ)
    (hD : (affineDisplacementJacobian k t A).totalDegree ≤ s) (hne : affineDisplacementJacobian k t A ≠ 0) :
    graphChartMap Y k (affineChartException k t A s) ≠ 0 := by
  let z := graphValues Y k
  let x := affineParameter m T
  let u := homogeneousParameters (Fin m) T
  have hu : u k ≠ 0 := by
    cases k with
    | none => exact one_ne_zero
    | some i => exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero i)
  have hfront : z (.inl none) ≠ 0 := div_ne_zero one_ne_zero hu
  have hx (i) : x i * z (.inl none) = z (.inl (some i)) := by
    change x i * (1 / u k) = x i / u k
    rw [one_div, div_eq_mul_inv]
  rw [← graphChartAlgHom_toRingHom]
  change aeval z _ ≠ 0
  rw [aeval_affineChartException _ _ _ _ hD z x hx]
  change _ * (aeval (affineParameter m T) _ * _) ≠ 0
  rw [eval_affineParameter]
  exact mul_ne_zero hfront (mul_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hne) (pow_ne_zero _ hfront))

/-- A single bounded finite constant extension and target avoiding the boundary and
the singular locus of the original affine rows. The underlying row polynomial family
is obtained by clearing degree-one slices on the chart. -/
theorem exists_good_affine_target (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K] [IsAlgClosed K]
    [Infinite T] [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (A : Fin m → MvPolynomial (Fin m) K)
    (hD : 1 ≤ D) (hA : ∀ i, (A i).totalDegree ≤ D)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T) (hψ : ∀ i, (ψ i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let exc : MvPolynomial (Option (Fin m) ⊕ I) T :=
      affineChartException k t (fun i => map (algebraMap K T) (A i)) (m*(2*D))
    ∃ E : IntermediateField E₀ K, Finite E ∧ Nat.card E ≤ Fintype.card E₀ * max (displacementDegree m d D) 1 ∧
      ∃ (v : Fin m → E) (f : MvPolynomial (Fin m) T), eval (fun i => algebraMap K T (v i : K)) f ≠ 0 ∧
        ∃ q, graphChartMap Y k (aeval ψ f - exc*q) = 0 := by
  classical
  let t := algebraMap (Polynomial K) T Polynomial.X
  let A' (i) := map (algebraMap K T) (A i)
  let s := m*(2*D)
  let exc : MvPolynomial (Option (Fin m) ⊕ I) T := affineChartException k t A' s
  have hD' : (affineDisplacementJacobian k t A').totalDegree ≤ s :=
    affineDisplacementJacobian_degree k t A' hD (fun i => by
      simpa only [A', totalDegree, support_map_of_injective _ (algebraMap K T).injective] using hA i)
  have hn : graphChartMap Y k exc ≠ 0 :=
    graph_affine_exception Y k t A' s hD' (affineDisplacementJacobian_generic k A)
  have hdeg : exc.totalDegree ≤ s+1 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    apply Nat.add_le_add_right
    simpa only [Nat.mul_one] using clearedSubstitution_degree (K := T) (σ := Option (Fin m) ⊕ I) (X (.inl none)) (fun i => X (.inl (some i)))
      (d := 1) (e := s) (by simp) (fun _ => by simp) (affineDisplacementJacobian k t A') hD'
  obtain ⟨f, hf, hfd, q, hq⟩ := graphChart_bad_locus Y k hY exc ψ hn hdeg
    (fun i => (hψ i).trans (by omega))
  obtain ⟨E, hE, hlo, hhi⟩ := exists_gridExtension E₀ K (displacementDegree m d D)
  let := Fintype.ofFinite E
  let inc := (algebraMap K T).comp E.subtype
  have hfdeg : f.totalDegree ≤ displacementDegree m d D := hfd
  obtain ⟨v, hv⟩ := exists_constants_avoiding inc (fun _ : Fin 1 => f) (fun _ => hf)
    (by simpa [← Nat.card_eq_fintype_card] using hfdeg.trans_lt hlo)
  exact ⟨E, hE, hhi, v, f, hv 0, q, hq⟩

/-- At a root on the good constant fiber the square system in the original affine
parameters has nonzero Jacobian. The chart point only needs the original field equations. -/
theorem good_affine_target_nonsingular [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T) (s : ℕ)
    (hD : (affineDisplacementJacobian k t A).totalDegree ≤ s)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T)
    (f : MvPolynomial (Fin m) T) (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval ψ f - affineChartException k t A s * q) = 0)
    (z : Option (Fin m) ⊕ I → L)
    (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom)
    (v : Fin m → T) (hv : eval v f ≠ 0) (hψ : ∀ i, aeval z (ψ i) = algebraMap T L (v i)) :
    z (.inl none) ≠ 0 ∧
      let x := fun i => z (.inl (some i)) / z (.inl none)
      (∀ i, aeval x (affineRow k t A v i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))).det ≠ 0 := by
  have he' : aeval z (aeval ψ f - affineChartException k t A s * q) = 0 :=
    graphChart_kernel_baseChange Y k z hz he
  rw [map_sub, sub_eq_zero, map_mul, ← AlgHom.comp_apply (aeval z) (aeval ψ), comp_aeval, funext hψ] at he'
  have hf : aeval (fun i => algebraMap T L (v i)) f ≠ 0 := by
    change eval₂ (algebraMap T L) ((algebraMap T L) ∘ v) f ≠ 0
    rw [← eval_map, ← map_eval]
    exact (map_ne_zero_iff _ (algebraMap T L).injective).mpr hv
  rw [he', mul_ne_zero_iff] at hf
  have hn := hf.1
  rw [affineChartException, map_mul, aeval_X, mul_ne_zero_iff] at hn
  let x (i) := z (.inl (some i)) / z (.inl none)
  have hx (i) : x i * z (.inl none) = z (.inl (some i)) := div_mul_cancel₀ _ hn.1
  have h := hf.1
  rw [aeval_affineChartException k t A s hD z x hx, mul_ne_zero_iff, mul_ne_zero_iff] at h
  exact ⟨hn.1, fun hroot => nonsingular_affineRow k t A v x hroot h.2.1⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchAffineRows.lean
section

/-! # The selected affine slice rows on the graph deformation

Clear each degree-one graph slice in the original parameters, evaluate the chosen
target on the generic component, and obtain the actual roots and nonzero Jacobian
in those parameters. The fiber and the affine equations use the same slice polynomials.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m d : ℕ}

/-- Graph-coordinate numerators in the original affine parameters. -/
noncomputable def affineGraphNums (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m)) :
    Option (Fin m) ⊕ I → MvPolynomial (Fin m) K :=
  Sum.elim affineChartDen (fun i => Y i * affineChartDen k)

/-- Numerator of a degree-one graph slice expressed in the original affine parameters. -/
noncomputable def affineSlice (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (row : MvPolynomial (Option (Fin m) ⊕ I) K) : MvPolynomial (Fin m) K :=
  clearedSubstitution (affineChartDen k) (affineGraphNums Y k) 1 row

/-- A linear graph slice gives an affine numerator of degree at most `d + 1`. -/
theorem affineSlice_degree (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (row : MvPolynomial (Option (Fin m) ⊕ I) K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (hr : row.totalDegree ≤ 1) : (affineSlice Y k row).totalDegree ≤ d+1 := by
  have hd := (affineChart_degrees (K := K) k).1
  have hn (j) : (affineGraphNums Y k j).totalDegree ≤ d+1 := by
    cases j with
    | inl l => exact (affineChart_degrees (K := K) l).1.trans (by omega)
    | inr i => exact (totalDegree_mul ..).trans (Nat.add_le_add (hY i) hd)
  simpa only [affineSlice, one_mul] using clearedSubstitution_degree (affineChartDen k)
    (affineGraphNums Y k) (hd.trans (by omega)) hn row hr

/-- The graph map whose fiber at `v` is the deformation (9.1) at generic `t`. -/
noncomputable def displacementMap (k : Option (Fin m)) (t : T)
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (i : Fin m) :
    MvPolynomial (Option (Fin m) ⊕ I) T :=
  X (.inl (chartIndex k i)) + C t⁻¹ * map (algebraMap K T) (D i)

private theorem mapDegree (p : MvPolynomial I K) :
    (map (algebraMap K T) p).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ (algebraMap K T).injective]

/-- Select the finite advice-field target for the specified degree-one graph rows. -/
theorem choose_affine_slice_target (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K] [IsAlgClosed K]
    [Infinite T] [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K)
    (hD : ∀ i, (D i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let A := fun i => map (algebraMap K T) (affineSlice Y k (D i))
    let s := m*(2*(d+1))
    ∃ E : IntermediateField E₀ K, Finite E ∧ Nat.card E ≤ Fintype.card E₀ * max (displacementDegree m d (d+1)) 1 ∧
      ∃ (v : Fin m → E) (f : MvPolynomial (Fin m) T), eval (fun i => algebraMap K T (v i : K)) f ≠ 0 ∧
        ∃ q : MvPolynomial (Option (Fin m) ⊕ I) T,
          graphChartMap (fun i => map (algebraMap K T) (Y i)) k
            (aeval (displacementMap k t D) f - affineChartException k t A s * q) = 0 := by
  let t := algebraMap (Polynomial K) T Polynomial.X
  have hψ (i) : (displacementMap k t D i).totalDegree ≤ 1 := by
    apply (totalDegree_add ..).trans (max_le (by simp) _)
    exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add, mapDegree] using hD i)
  exact exists_good_affine_target E₀ (fun i => map (algebraMap K T) (Y i)) k
    (fun i => (mapDegree (T := T) _).trans_le (hY i)) (fun i => affineSlice Y k (D i))
    (by omega) (fun i => affineSlice_degree Y k _ hY (hD i)) (displacementMap k t D) hψ

private theorem aeval_map_tower {σ : Type*} (x : σ → L) (p : MvPolynomial σ K) :
    aeval x (map (algebraMap K T) p) = aeval x p := by
  rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K T L]
  rfl

private theorem root_finite_chart (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (φ : ChartRing Y k →ₐ[K] L) (hk : homogeneousParameters (Fin m) K k ≠ 0)
    (hd : φ (chartRatio Y k none) ≠ 0) :
    let z := Sum.elim (fun j => φ (chartRatio Y k j)) (fun i => φ (chartOutput Y k i))
    let x := chartParameters Y k φ
    ∀ j, z j * aeval x (affineChartDen (K := K) k) = aeval x (affineGraphNums Y k j) := by
  intro z x
  have hgen : chartRatio Y k k = 1 := by
    apply Subtype.ext
    change aeval (graphValues Y k) (X (.inl k)) = 1
    rw [aeval_X]; exact div_self hk
  have hkey : z (.inl k) = 1 := by change φ (chartRatio Y k k) = 1; rw [hgen, map_one]
  have hx (i) : z (.inl (some i)) / z (.inl none) = x i := rfl
  have hden : aeval x (affineChartDen (K := K) k) = (z (.inl none))⁻¹ := by
    cases k with
    | none => simp [affineChartDen, hkey]
    | some j => rw [affineChartDen, Option.elim_some, aeval_X, ← hx, hkey, one_div]
  intro j
  cases j with
  | inl j =>
    rw [hden]
    cases j with
    | none => exact (mul_inv_cancel₀ hd).trans (map_one _).symm
    | some j => simpa only [affineGraphNums, Sum.elim_inl, affineChartDen, Option.elim_some,
        aeval_X, ← div_eq_mul_inv] using hx j
  | inr i =>
    change φ (chartOutput Y k i) * _ = aeval x (Y i * affineChartDen k)
    rw [map_mul, chartOutput_specializes Y k φ hd i]

/-- At every generic component root of the graph deformation the affine row equations
vanish and their actual Jacobian is invertible. -/
theorem affine_slice_component_root [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (hk : homogeneousParameters (Fin m) K k ≠ 0)
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (hD : ∀ i, (D i).totalDegree ≤ 1)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (t : T) (ht : t ≠ 0)
    (v : Fin m → T) (f : MvPolynomial (Fin m) T) (hv : eval v f ≠ 0)
    (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval (displacementMap k t D) f -
        affineChartException k t (fun i => map (algebraMap K T) (affineSlice Y k (D i))) (m*(2*(d+1))) * q) = 0)
    (φ : ChartRing Y k →ₐ[K] L)
    (hroot : ∀ i, φ ((graphChartAlgHom Y k).rangeRestrict (D i)) +
      algebraMap T L t * (φ (chartRatio Y k (chartIndex k i)) - algebraMap T L (v i)) = 0) :
    φ (chartRatio Y k none) ≠ 0 ∧
      let x := chartParameters Y k φ
      let A := fun i => map (algebraMap K T) (affineSlice Y k (D i))
      (∀ i, aeval x (affineRow k t A v i) = 0) ∧
      (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))).det ≠ 0 := by
  let z := Sum.elim (fun j => φ (chartRatio Y k j)) (fun i => φ (chartOutput Y k i))
  let x := chartParameters Y k φ
  let A (i) := map (algebraMap K T) (affineSlice Y k (D i))
  have hmap : aeval (R := K) z = φ.comp (graphChartAlgHom Y k).rangeRestrict := by
    ext j
    rw [aeval_X, AlgHom.comp_apply]
    cases j <;> rfl
  have hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom := by
    intro p hp
    change aeval z p = 0
    rw [hmap, AlgHom.comp_apply]
    have h : (graphChartAlgHom Y k).rangeRestrict p = 0 := by
      apply Subtype.ext
      change (graphChartAlgHom Y k).toRingHom p = 0
      rwa [graphChartAlgHom_toRingHom]
    rw [h, map_zero]
  have hr (i) : aeval z (D i) + algebraMap T L t * (z (.inl (chartIndex k i)) - algebraMap T L (v i)) = 0 := by
    rw [hmap, AlgHom.comp_apply]
    exact hroot i
  have hψ (i) : aeval z (displacementMap k t D i) = algebraMap T L (v i) := by
    simp only [displacementMap, map_add, map_mul, aeval_X, aeval_C, map_inv₀, aeval_map_tower]
    have hn := (map_ne_zero_iff (algebraMap T L) (algebraMap T L).injective).mpr ht
    field_simp [hn]
    linear_combination hr i
  have hJ := affineDisplacementJacobian_degree k t A (d := d+1) (by omega)
    (fun i => (mapDegree (T := T) _).trans_le (affineSlice_degree Y k _ hY (hD i)))
  obtain ⟨hd, hreg⟩ := good_affine_target_nonsingular Y k t A _ hJ _ f q he z hz v hv hψ
  have hchart := root_finite_chart Y k φ hk hd
  have ha (i) : aeval x (affineSlice Y k (D i)) = aeval z (D i) * aeval x (affineChartDen (K := K) k) := by
    rw [affineSlice, eval_clearedSubstitution x z _ _ hchart _ (hD i), pow_one]
  have hu (i) : z (.inl (chartIndex k i)) * aeval x (affineChartDen (K := K) k) =
      aeval x (affineChartDen (K := K) (chartIndex k i)) := hchart (.inl (chartIndex k i))
  have hconstant (j) : aeval (R := T) x (affineChartDen j) = aeval (R := K) x (affineChartDen j) := by
    cases j <;> simp [affineChartDen]
  have roots (i) : aeval x (affineRow k t A v i) = 0 := by
    simp only [affineRow, map_sub, map_add, map_mul, aeval_C, A, aeval_map_tower, ha, hconstant]
    change _ + _ * aeval (R := T) x (affineChartDen (chartIndex k i)) - _ = 0
    rw [hconstant, ← hu]
    linear_combination aeval x (affineChartDen (K := K) k) * hr i
  exact ⟨hd, roots, hreg roots⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchAffineDescent.lean
section

/-! # The equations over the finite advice field

The construction of the cleared rows commutes with scalar extension, so the curve
equations over the constant closure descend to the common finite advice field. The
equations in the affine variables and deformation parameter have total degree at most
the table degree plus two.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I σ K T : Type*} [Field K] [Field T] {m d : ℕ}

/-- Clearing chart numerators is compatible with every field embedding, at the same
prescribed denominator exponent. -/
theorem map_clearedSubstitution (f : K →+* T) (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    (e : ℕ) (p : MvPolynomial I K) :
    map f (clearedSubstitution den num e p) =
      clearedSubstitution (map f den) (fun i => map f (num i)) e (map f p) := by
  classical
  simp only [clearedSubstitution, map_sum, map_mul, map_pow, Finsupp.prod, map_prod, map_C,
    support_map_of_injective p f.injective, coeff_map]

/-- Every advice-field affine row numerator maps to the identical numerator over the
ambient constants. -/
theorem map_affineSlice (f : K →+* T) (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (row : MvPolynomial (Option (Fin m) ⊕ I) K) :
    map f (affineSlice Y k row) = affineSlice (fun i => map f (Y i)) k (map f row) := by
  have hd (j : Option (Fin m)) : map f (affineChartDen j) = affineChartDen j := by
    cases j <;> simp [affineChartDen]
  have hn (j) : map f (affineGraphNums Y k j) = affineGraphNums (fun i => map f (Y i)) k j := by
    cases j <;> simp [affineGraphNums, hd]
  rw [affineSlice, map_clearedSubstitution, hd, funext hn]
  rfl

/-- The actual polynomial equation in the affine parameters and the extra variable `t`. -/
noncomputable def affineEquation (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (v : Fin m → K) (i : Fin m) :
    MvPolynomial (Option (Fin m)) K :=
  rename some (affineSlice Y k (D i)) + X none * rename some (affineChartNum k i - C (v i) * affineChartDen k)

/-- The bivariate parameter system has total degree at most `d + 2` in the original
affine parameters and `t`, including on the chart boundary. -/
theorem affineEquation_degree (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K)
    (hD : ∀ i, (D i).totalDegree ≤ 1) (v : Fin m → K) (i : Fin m) :
    (affineEquation Y k D v i).totalDegree ≤ d+2 := by
  obtain ⟨hd, hn⟩ := affineChart_degrees (K := K) k
  have hrow := affineSlice_degree Y k (D i) hY (hD i)
  have hlin : (affineChartNum k i - C (v i) * affineChartDen k).totalDegree ≤ 1 := by
    apply (totalDegree_sub ..).trans (max_le (hn i) _)
    exact (totalDegree_mul ..).trans (by simpa using hd)
  apply (totalDegree_add ..).trans
  apply max_le
  · exact (totalDegree_rename_le ..).trans (hrow.trans (by omega))
  · exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X none).le
      ((totalDegree_rename_le ..).trans hlin) |>.trans (by omega))

/-- Mapping the coefficient field of the full equation gives the equation built after
extending every table entry, slice and target. -/
theorem map_affineEquation (f : K →+* T) (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (v : Fin m → K) (i : Fin m) :
    map f (affineEquation Y k D v i) = affineEquation (fun i => map f (Y i)) k
      (fun j => map f (D j)) (f ∘ v) i := by
  have hd (j : Option (Fin m)) : map f (affineChartDen j) = affineChartDen j := by
    cases j <;> simp [affineChartDen]
  have hn (j) : map f (affineChartNum k j) = affineChartNum k j := hd (chartIndex k j)
  simp only [affineEquation, map_add, map_mul, map_X, map_rename, map_sub, map_C, map_affineSlice,
    Function.comp_apply, hd, hn]

/-- Replacing the distinguished polynomial variable by the generic field parameter
recovers the cleared row used to prove nonsingularity. -/
theorem specialize_affineEquation (f : K →+* T) (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (v : Fin m → K) (i : Fin m) (t : T) :
    eval₂Hom (C.comp f) (fun o : Option (Fin m) => o.elim (C t) X) (affineEquation Y k D v i) =
      affineRow k t (fun j => map f (affineSlice Y k (D j))) (f ∘ v) i := by
  have ev (p : MvPolynomial (Fin m) K) :
      eval₂Hom (C.comp f) (fun o : Option (Fin m) => o.elim (C t) X) (rename some p) = map f p := by
    rw [coe_eval₂Hom, eval₂_rename]
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp]
  have hd (j : Option (Fin m)) : map f (affineChartDen j) = affineChartDen j := by
    cases j <;> simp [affineChartDen]
  have hn (j) : map f (affineChartNum k j) = affineChartNum k j := hd (chartIndex k j)
  simp only [affineEquation, map_add, map_mul, ev, eval₂Hom_X', Option.elim_none, map_sub,
    map_C, affineRow, Function.comp_apply, hd, hn]
  ring

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchFieldEmbedding.lean
section

/-!
# Embedding the advice-field parameter and its equations

The rational parameter field over a finite advice field embeds in the rational
parameter field over its algebraic closure by sending `t` to `t`. Substitution
of the generic parameter in the branch equations commutes with this embedding.
All polynomial expressions in the finite constants and a regular parameter
are regular for any valuation centered on the geometric component.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Rational functions in the deformation parameter over the indicated coefficient field. -/
abbrev DeformationField (E : Type*) [Field E] := FractionRing (Polynomial E)

/-- Scalar extension of rational functions, fixing the deformation parameter. -/
noncomputable def deformationMap {E K : Type*} [Field E] [Field K] (f : E →+* K) :
    DeformationField E →+* DeformationField K :=
  IsFractionRing.lift (g := (algebraMap (Polynomial K) (DeformationField K)).comp
    (Polynomial.mapRingHom f)) ((IsFractionRing.injective (Polynomial K) (DeformationField K)).comp
    (Polynomial.map_injective f f.injective))

/-- The rational-function embedding acts on polynomials by ordinary coefficient extension. -/
theorem deformationMap_polynomial {E K : Type*} [Field E] [Field K] (f : E →+* K) (p : Polynomial E) :
    deformationMap f (algebraMap (Polynomial E) _ p) =
      algebraMap (Polynomial K) (DeformationField K) (p.map f) := by
  unfold deformationMap
  rw [IsFractionRing.lift_algebraMap]
  rfl

/-- The rational-function embedding agrees with the chosen embedding of constant fields. -/
theorem deformationMap_constant {E K : Type*} [Field E] [Field K] (f : E →+* K) (c : E) :
    deformationMap f (algebraMap E (DeformationField E) c) =
      algebraMap K (DeformationField K) (f c) := by
  rw [IsScalarTower.algebraMap_apply E (Polynomial E) (DeformationField E),
    deformationMap_polynomial, IsScalarTower.algebraMap_apply K (Polynomial K) (DeformationField K)]
  simp

/-- A row in variables `(X,t)` considered as a polynomial in `X` over `E(t)`. -/
noncomputable def genericRow {σ E : Type*} [Field E] :
    MvPolynomial (Option σ) E →+* MvPolynomial σ (DeformationField E) :=
  eval₂Hom (C.comp (algebraMap E (DeformationField E)))
    (fun o => o.elim (C (algebraMap (Polynomial E) (DeformationField E) Polynomial.X)) X)

/-- Mapping a generic row from `E(t)` to `K(t)` gives the identical row formed over `K`. -/
theorem genericRow_map {σ E K : Type*} [Field E] [Field K] (f : E →+* K)
    (p : MvPolynomial (Option σ) E) :
    map (deformationMap f) (genericRow p) = genericRow (map f p) := by
  have e : (map (σ := σ) (deformationMap f)).comp genericRow =
      genericRow.comp (map (σ := Option σ) f) := by
    apply ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, genericRow, eval₂Hom_C, map_C, deformationMap_constant]
    · intro i
      cases i <;> simp [genericRow, deformationMap_polynomial]
  exact RingHom.congr_fun e p

/-- A valuation ring contains the image of every element of a finite constant field. -/
theorem finite_constants_regular {E L : Type*} [Field E] [Finite E] [Field L]
    (f : E →+* L) (V : ValuationSubring L) (a : E) : f a ∈ V := by
  let := f.toAlgebra
  exact (V.valuation_le_one_iff _).mp (FiniteField.valuation_algebraMap_le_one V.valuation a)

/-- Over finite constants it suffices for the parameter to be regular in order to
obtain the inclusion of the entire polynomial parameter ring. -/
theorem polynomial_parameters_regular {E L : Type*} [Field E] [Finite E] [Field L]
    (i : Polynomial E →+* L) (V : ValuationSubring L) (ht : i Polynomial.X ∈ V) :
    ∀ a : Polynomial E, i a ∈ V := by
  intro a
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact V.toSubring.add_mem hp hq
  | monomial n e =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact V.toSubring.mul_mem (finite_constants_regular (i.comp Polynomial.C) V e) (V.toSubring.pow_mem ht _)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchArithmetic.lean
section

/-!
# The arithmetic function field of the constructed branch

Over a finite advice field, restrict the geometric place to the field generated by the
affine parameters and the deformation parameter. Nonsingularity ensures a finite
separable extension. Its normalized place has finite residue field and preserves the
prescribed residues of all coefficient outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

universe u

namespace Branch

open MvPolynomial

/-- Descend the actual simultaneous branch from the ambient constants to its finite
field of equations. The resulting valuation is discrete, has finite residue field,
and specializes all the same outputs. -/
theorem advice_field_branch {E K : Type u} [Field E] [Finite E] [Field K] {I : Type*} {h : ℕ}
    (i : E →+* K) (Y : I → MvPolynomial (Fin h) E) (c : I → E)
    (g : Fin h → MvPolynomial (Fin h) (DeformationField E))
    (M : GeometricBranch (fun j => map i (Y j)) (i ∘ c)
      (fun j => map (deformationMap i) (g j))) :
    ∃ B : GeometricBranch Y c g, Finite (IsLocalRing.ResidueField B.place) := by
  let F := DeformationField E
  let T := DeformationField K
  let emb := (algebraMap T M.L).comp (deformationMap i)
  let : Algebra F M.L := emb.toAlgebra
  have embedPoly (p : Polynomial E) : algebraMap F M.L (algebraMap _ _ p) =
      algebraMap T M.L (algebraMap _ _ (p.map i)) := by
    change emb _ = _
    exact congrArg (algebraMap T M.L) (deformationMap_polynomial i p)
  have coeffs : (algebraMap F M.L).comp (algebraMap E F) = (algebraMap K M.L).comp i := by
    ext e
    change algebraMap T M.L (deformationMap i (algebraMap E F e)) = algebraMap K M.L (i e)
    rw [deformationMap_constant, ← IsScalarTower.algebraMap_apply K T M.L]
  have ev (p : MvPolynomial (Fin h) F) :
      aeval M.x (map (deformationMap i) p) = aeval M.x p := by
    rw [aeval_def, eval₂_map]; rfl
  have hroot (j) : aeval M.x (g j) = 0 := (ev _).symm.trans (M.root j)
  have hJ : (Matrix.of fun j l => aeval M.x (pderiv l (g j))).det ≠ 0 := by
    have eq (j l) : aeval M.x (pderiv l (map (deformationMap i) (g j))) =
        aeval M.x (pderiv l (g j)) := by rw [pderiv_map, ev]
    simpa only [eq] using M.jacobian
  have hv (p : MvPolynomial (Fin h) E) :
      aeval M.x (map (algebraMap E F) p) = aeval M.x (map i p) := by
    rw [aeval_def, aeval_def, eval₂_map, eval₂_map, coeffs]
  obtain ⟨xs, hx, gen, hd, hs, hdisc, hfin, ho⟩ := restricted_branch_over_finite_field
    g M.x hroot hJ M.place (fun p => (embedPoly p) ▸ M.regular (p.map i))
    (by rw [embedPoly]; simpa using M.parameter_zero)
    (fun j => map (algebraMap E F) (Y j)) (algebraMap E F ∘ c) (fun j => by
      rw [hv]
      have e := RingHom.congr_fun coeffs (c j)
      change aeval M.x (map i (Y j)) ∈ M.place ∧
        aeval M.x (map i (Y j)) - (algebraMap F M.L).comp (algebraMap E F) (c j) ∈ M.place.nonunits
      rw [e]
      exact M.outputs j)
  let S := IntermediateField.adjoin F (Set.range M.x)
  let V := M.place.comap S.val.toRingHom
  let : Algebra E S := ((algebraMap F S).comp (algebraMap E F)).toAlgebra
  have tower : IsScalarTower E F S := .of_algebraMap_eq fun _ => rfl
  have ex (p : MvPolynomial (Fin h) F) : S.val (aeval xs p) = aeval M.x p := by
    rw [comp_aeval_apply]; exact congrArg (fun z => aeval z p) hx
  have rootS (j) : aeval xs (g j) = 0 := S.val.injective ((ex _).trans ((hroot j).trans (map_zero _).symm))
  let Jsource :=  Matrix.of fun j l => aeval xs (pderiv l (g j))
  have Jmap : Jsource.map S.val = Matrix.of fun j l => aeval M.x (pderiv l (g j)) := by
    ext j l
    exact ex _
  have hj : Jsource.det ≠ 0 := by
    intro hz
    apply hJ
    rw [← Jmap]
    exact (S.val.map_det Jsource).symm.trans ((congrArg S.val hz).trans (map_zero _))
  have hreg (p : Polynomial E) : algebraMap F S (algebraMap _ _ p) ∈ V := by
    apply ValuationSubring.mem_comap.mpr
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, embedPoly]
    exact M.regular _
  have h0 : algebraMap F S (algebraMap (Polynomial E) F Polynomial.X) ∈ V.nonunits := by
    apply (vanishes_at_comap M.place S.val.toRingHom _).mpr
    change S.val (algebraMap F S _) ∈ M.place.nonunits
    rw [AlgHom.commutes, embedPoly]; simpa using M.parameter_zero
  have out (j) : aeval xs (Y j) ∈ V ∧ aeval xs (Y j) - algebraMap E S (c j) ∈ V.nonunits := by
    have ey : aeval xs (map (algebraMap E F) (Y j)) = aeval xs (Y j) := by
      rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq E F S]; rfl
    rw [IsScalarTower.algebraMap_apply E F S]
    simpa only [ey, Function.comp_apply] using ho j
  let N : GeometricBranch Y c g :=
    { L := S
      x := xs
      generates := gen
      finiteDegree := hd
      separable := hs
      root := rootS
      jacobian := hj
      place := V
      discrete := hdisc
      regular := hreg
      parameter_zero := h0
      outputs := out }
  exact ⟨N, hfin⟩

end Branch

end BorderVNP
end Computability
end OAI

end

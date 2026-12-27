-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedCuts
import OAI.Computability.BorderVNP.CubeFirstMinimum
import Mathlib.RingTheory.Polynomial.Ideal
import OAI.Computability.BorderVNP.BranchArithmetic
import OAI.Computability.BorderVNP.BranchCurveComponentField
import OAI.Computability.BorderVNP.GeneratorNormalization
import OAI.Computability.BorderVNP.ResidueJetChange
import Mathlib.RingTheory.AdjoinRoot
import OAI.Computability.BorderVNP.CrossingCellBoxRecords
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

-- OAI/Computability/BorderVNP/BranchCurveIsolated.lean
section

/-!
# Isolation of a retained point of the weighted special fiber

A finite common zero locus of the chart equations and the special-fiber
cuts implies that every prime of the corresponding fiber is a closed
point. This remains true for any polynomial deformation with the same
constant terms.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- For a deformation of finitely many cuts in an affine presentation, a
character at a retained point is minimal over the special-fiber ideal. -/
theorem isolated_point_of_finite_fiber {K R σ ι : Type*}
    [Field K] [IsAlgClosed K] [Finite σ] [CommRing R] [Algebra K R]
    (ρ : MvPolynomial σ K →+* R) (surj : Function.Surjective ρ)
    (D : ι → MvPolynomial σ K) (δ : ι → Polynomial R)
    (constant : ∀ i, (δ i).eval 0 = ρ (D i))
    (finite : {x ∈ zeroLocus K (RingHom.ker ρ) | ∀ i, eval x (D i) = 0}.Finite)
    (χ : R →ₐ[K] K) (retained : ∀ i, χ (ρ (D i)) = 0) :
    RingHom.ker (Polynomial.aevalTower χ 0) ∈
      (Ideal.span (Set.range δ) ⊔ Ideal.span {Polynomial.X}).minimalPrimes := by
  let m := RingHom.ker (Polynomial.aevalTower χ 0)
  let e := Polynomial.evalRingHom (0 : R)
  have esurj : Function.Surjective e := fun r => ⟨Polynomial.C r, Polynomial.eval_C⟩
  have hcomp : (Polynomial.aevalTower χ 0).toRingHom = χ.toRingHom.comp e := by
    apply Polynomial.ringHom_ext
    · intro r
      change (Polynomial.aevalTower χ 0) (Polynomial.C r) = χ ((Polynomial.C r).eval 0)
      rw [Polynomial.aevalTower_C, Polynomial.eval_C]
    · change (Polynomial.aevalTower χ 0) Polynomial.X = χ (Polynomial.X.eval 0)
      rw [Polynomial.aevalTower_X, Polynomial.eval_X, map_zero]
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective (Polynomial.aevalTower χ 0)
    fun r => ⟨algebraMap K _ r, (Polynomial.aevalTower χ 0).commutes r⟩
  refine ⟨⟨hm.isPrime, sup_le (Ideal.span_le.mpr (Set.range_subset_iff.mpr ?_))
    ((Ideal.span_le.mpr ∘ Set.singleton_subset_iff.mpr) (Polynomial.aevalTower_X χ 0))⟩, ?_⟩
  · intro i
    change (Polynomial.aevalTower χ 0).toRingHom (δ i) = 0
    rw [hcomp]
    change χ ((δ i).eval 0) = 0
    rw [constant, retained]
  · intro Q hQ hQm
    let :=  hQ.1
    have kerle : RingHom.ker e ≤ Q := by
      simpa [e, Polynomial.ker_evalRingHom] using (le_sup_right.trans hQ.2)
    let J := Q.map e
    have : J.IsPrime := Ideal.map_isPrime_of_surjective esurj kerle
    have hd (i : ι) : D i ∈ J.comap ρ := by
      have inc : Ideal.span (Set.range δ) ≤ Q := le_sup_left.trans hQ.2
      have mem : δ i ∈ Q := inc (Ideal.subset_span (Set.mem_range_self i))
      change ρ (D i) ∈ Q.map e
      rw [← constant]
      exact Ideal.mem_map_of_mem e mem
    have : (J.comap ρ).IsMaximal := prime_isMaximal_of_finite_locus (J.comap ρ)
      (finite.subset (fun x hx => ⟨fun p hp => hx p
        (show ρ p ∈ J from (RingHom.mem_ker.mp hp) ▸ J.zero_mem),
        fun i => hx (D i) (hd i)⟩))
    have hJ : ((J.comap ρ).map ρ).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le surj
      (fun _ hx => show _ ∈ J from (RingHom.mem_ker.mp hx) ▸ J.zero_mem)
    have : J.IsMaximal := by simpa only [Ideal.map_comap_of_surjective ρ surj] using hJ
    have hQmax := Ideal.comap_isMaximal_of_surjective e esurj (K := J)
    rw [show J.comap e = Q from (Ideal.comap_map_of_surjective e esurj Q).trans
      (sup_eq_left.mpr kerle)] at hQmax
    exact (hQmax.eq_of_le hm.ne_top hQm).ge

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveGeometric.lean
section

/-!
# The horizontal geometric branch through the prescribed output

The special-fiber point of the sliced parameter graph lifts to a function field
over the parameter line. Its finite-parameter generic point satisfies the
deformed square system with invertible Jacobian, while its discrete valuation
specializes all output coordinates simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

universe u

namespace Branch

open MvPolynomial

variable {K : Type u} [Field K] {I : Type*} {h d : ℕ}

private theorem branch_on_component {A L : Type u} [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    [Algebra (Polynomial K) A] [Algebra (Polynomial K) L] [IsScalarTower (Polynomial K) A L]
    [Algebra (FractionRing (Polynomial K)) L] [IsScalarTower K (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [Infinite K] (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0)
    (D : Fin h → MvPolynomial (Option (Fin h) ⊕ I) K) (hD : ∀ i, (D i).totalDegree ≤ 1)
    (hY : ∀ i, (Y i).totalDegree ≤ d)
    (t : FractionRing (Polynomial K)) (ht : t = algebraMap (Polynomial K) _ Polynomial.X)
    (v : Fin h → K) (f : MvPolynomial (Fin h) (FractionRing (Polynomial K)))
    (hv : eval (algebraMap K _ ∘ v) f ≠ 0)
    (q : MvPolynomial (Option (Fin h) ⊕ I) (FractionRing (Polynomial K)))
    (he : graphChartMap (fun i => map (algebraMap K (FractionRing (Polynomial K))) (Y i)) k
      (aeval (displacementMap k t D) f - affineChartException k t
        (fun i => map (algebraMap K _) (affineSlice Y k (D i))) (h*(2*(d+1))) * q) = 0)
    (π : Polynomial (ChartRing Y k) →ₐ[K] A) (hπ : Function.Surjective π)
    (hparam : π Polynomial.X = algebraMap (Polynomial K) A Polynomial.X)
    (hdeform : ∀ i, π (Polynomial.C ((graphChartAlgHom Y k).rangeRestrict (D i)) + Polynomial.X *
      Polynomial.C (chartRatio Y k (chartIndex k i) - algebraMap K _ (v i))) = 0)
    (point : A →ₐ[K] K) (c : I → K) (hzero : point (π Polynomial.X) = 0)
    (hc : ∀ i, point (π (Polynomial.C (chartOutput Y k i))) = c i) :
    Nonempty (GeometricBranch Y c (affineRow k t
      (fun i => map (algebraMap K _) (affineSlice Y k (D i))) (algebraMap K _ ∘ v))) := by
  let T := FractionRing (Polynomial K)
  let φ := (IsScalarTower.toAlgHom K A L).comp (π.comp (IsScalarTower.toAlgHom K
    (ChartRing Y k) (Polynomial (ChartRing Y k))))
  have hφ (r : ChartRing Y k) : φ r = algebraMap A L (π (Polynomial.C r)) := rfl
  have t_nonzero : t ≠ 0 := by
    rw [ht]
    intro h0
    exact Polynomial.X_ne_zero ((IsFractionRing.injective (Polynomial K) T)
      (h0.trans (map_zero _).symm))
  have hline : algebraMap A L (π Polynomial.X) = algebraMap T L t := by
    rw [hparam, ht, ← IsScalarTower.algebraMap_apply (Polynomial K) A L,
      ← IsScalarTower.algebraMap_apply (Polynomial K) T L]
  have hroot (i : Fin h) : φ ((graphChartAlgHom Y k).rangeRestrict (D i)) + algebraMap T L t *
      (φ (chartRatio Y k (chartIndex k i)) - algebraMap T L ((algebraMap K T ∘ v) i)) = 0 := by
    have eq := congrArg (algebraMap A L) (hdeform i)
    simp only [map_add, map_mul, map_zero] at eq
    rw [← hφ, ← hφ, map_sub, AlgHom.commutes, hline] at eq
    simpa only [Function.comp_apply, ← IsScalarTower.algebraMap_apply K T L] using eq
  obtain ⟨hd, hg, hJ⟩ := affine_slice_component_root Y k hk D hD hY t t_nonzero
    (algebraMap K T ∘ v) f hv q he φ hroot
  have hgen := chart_generates_component Y k hk π hπ φ hφ hd ⟨t, hline⟩
  obtain ⟨hfin, hsep⟩ := finite_separable_of_nonsingular_system _ _ hgen hg hJ
  obtain ⟨V, hdis, reg, hz, res⟩ := chart_place_realizes_outputs Y k hk π hπ hparam φ hφ hd
    point c hzero hc _ hg hJ
  refine ⟨⟨L, chartParameters Y k φ, hgen, hfin, hsep, hg, hJ, V, hdis, fun p => ?_, ?_, res⟩⟩
  · rw [← IsScalarTower.algebraMap_apply (Polynomial K) T L]
    exact reg p
  · rwa [← IsScalarTower.algebraMap_apply (Polynomial K) T L]

private theorem use_chart_component {S : Type u} [CommRing S] [Algebra K S]
    (δ : Fin h → Polynomial S) (χ : S →ₐ[K] K)
    (P : Ideal (Polynomial S)) [P.IsPrime] (hmem : ∀ i, δ i ∈ P)
    (hthrough : P ≤ RingHom.ker (Polynomial.aevalTower χ 0))
    (ha : Function.Injective (Polynomial.aeval (R := K)
      (Ideal.Quotient.mk (R := Polynomial S) P Polynomial.X)))
    {claim : Prop}
    (finish : ∀ (A L : Type u) [CommRing A] [Field L] [Algebra K A] [Algebra K L]
      [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
      [Algebra (Polynomial K) A] [Algebra (Polynomial K) L] [IsScalarTower (Polynomial K) A L]
      [Algebra (FractionRing (Polynomial K)) L] [IsScalarTower K (FractionRing (Polynomial K)) L]
      [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
      (π : Polynomial S →ₐ[K] A), Function.Surjective π →
        π Polynomial.X = algebraMap (Polynomial K) A Polynomial.X →
        (∀ i, π (δ i) = 0) → ∀ point : A →ₐ[K] K, point (π Polynomial.X) = 0 →
          (∀ r : S, point (π (Polynomial.C r)) = χ r) → claim) : claim := by
  let A := ComponentRing (A := Polynomial S) P
  let π : Polynomial S →ₐ[K] A := Ideal.Quotient.mkₐ (A := Polynomial S) K P
  let a : A := π Polynomial.X
  let := (Polynomial.aeval (R := K) a).toRingHom.toAlgebra
  let := (Decision.parameterFractionMap K a ha).toAlgebra
  obtain ⟨hline, hfrac, hbase, _, ht⟩ := component_scalar_towers K a ha
  obtain ⟨point, hzero, hs⟩ := special_point_on_component χ P hthrough
  exact finish A (FractionRing A) π (Ideal.Quotient.mkₐ_surjective K P) ht
    (fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i)) point hzero hs

set_option maxHeartbeats 500000 in
/-- A finite weighted special fiber and a displacement target avoiding the
exceptional polynomial produce a discrete, finite separable branch through
the retained point with all the prescribed output residues. -/
theorem geometric_branch_of_finite_slice [IsAlgClosed K] [Finite I]
    (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0)
    (D : Fin h → MvPolynomial (Option (Fin h) ⊕ I) K) (hD : ∀ i, (D i).totalDegree ≤ 1)
    (hY : ∀ i, (Y i).totalDegree ≤ d)
    (finite : {x ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
      ∀ i, eval x (D i) = 0}.Finite)
    (z : Option (Fin h) → K) (c : I → K)
    (retained : Sum.elim z c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)))
    (cuts : ∀ i, eval (Sum.elim z c) (D i) = 0)
    (v : Fin h → K) (f : MvPolynomial (Fin h) (FractionRing (Polynomial K)))
    (hv : eval (algebraMap K _ ∘ v) f ≠ 0)
    (q : MvPolynomial (Option (Fin h) ⊕ I) (FractionRing (Polynomial K))) :
    let T := FractionRing (Polynomial K)
    let t := algebraMap (Polynomial K) T Polynomial.X
    let A := fun i => map (algebraMap K T) (affineSlice Y k (D i))
    graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval (displacementMap k t D) f - affineChartException k t A (h*(2*(d+1))) * q) = 0 →
    Nonempty (GeometricBranch Y c (affineRow k t A (algebraMap K T ∘ v))) := by
  classical
  intro T t _ he
  let S : Type u := ChartRing Y k
  let ρ : MvPolynomial (Option (Fin h) ⊕ I) K →ₐ[K] S := (graphChartAlgHom Y k).rangeRestrict
  let δ (i : Fin h) := Polynomial.C (ρ (D i)) + Polynomial.X *
    Polynomial.C (chartRatio Y k (chartIndex k i) - algebraMap K S (v i))
  let eqns := Finset.univ.image δ
  have eqs : (eqns : Set _) = Set.range δ := by simp [eqns]
  obtain ⟨χ, hχr, hχo⟩ := graph_point_character Y k z c retained
  have ev : χ.comp ρ = aeval (R := K) (Sum.elim z c) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X]
    cases i with
    | inl j => exact hχr j
    | inr j => exact hχo j
  have hcut (i : Fin h) : χ (ρ (D i)) = 0 := by
    change (χ.comp ρ) (D i) = 0
    rw [ev]
    exact cuts i
  have ker : RingHom.ker ρ.toRingHom = RingHom.ker (graphChartMap Y k) :=
    (AlgHom.ker_rangeRestrict (graphChartAlgHom Y k)).trans (congrArg RingHom.ker
      (graphChartAlgHom_toRingHom Y k))
  let m := RingHom.ker (Polynomial.aevalTower χ 0)
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective (Polynomial.aevalTower χ 0)
    fun r => ⟨algebraMap K _ r, (Polynomial.aevalTower χ 0).commutes r⟩
  have isolated : m ∈ (Ideal.span (eqns : Set _) ⊔ Ideal.span {Polynomial.X}).minimalPrimes := by
    rw [eqs]
    refine isolated_point_of_finite_fiber ρ.toRingHom (graphChartAlgHom Y k).rangeRestrict_surjective
      D δ (fun i => by
        simp only [δ, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X, zero_mul, add_zero]
        rfl) ?_ χ hcut
    rwa [ker]
  have count : eqns.card ≤ Nat.card (Fin h) := by
    simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using (Finset.card_image_le
      (f := δ) (s := Finset.univ))
  obtain ⟨P, hP, hPm, _, hdom⟩ := exists_chart_curve Y k hk eqns count m isolated
  have : P.IsPrime := hP.isPrime
  apply use_chart_component (S := S) δ χ P (fun i => hP.le (Ideal.subset_span
    (eqs ▸ Set.mem_range_self i))) hPm.le hdom
  intro A L _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ ht eqn point hzero hs
  exact branch_on_component (A := A) (L := L) Y k hk D hD hY t rfl v f hv q he
    π hπ ht eqn point c hzero (fun i => (hs _).trans (hχo i))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueLaurentJet.lean
section

/-! # Frobenius coordinates and truncated Taylor evaluation

Grouping all integer exponents modulo q = pᵘ gives a basis of κ((s)) over
its q-th powers. The truncated Taylor evaluation sends s to s + δ and keeps
all q-th powers fixed, for δᵠ = 0. This includes series with poles at s = 0.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries

variable {K : Type*} [Field K] (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The Laurent uniformizer s. -/
noncomputable def parameter (K : Type*) [Field K] : LaurentSeries K := single 1 1

private theorem parameter_pow (r : ℕ) : parameter K ^ r = single (r : ℤ) 1 := by
  simp [parameter, single_pow]

/-- The q-th roots of the coefficients in a fixed exponent class r modulo q. -/
noncomputable def sectionSeries (r : ℕ) (D : LaurentSeries K) : LaurentSeries K :=
  cartier p u (single (((p ^ u : ℕ) : ℤ) - 1 - r) 1 * D)

/-- Laurent coefficient formula for a Frobenius coordinate. -/
theorem sectionSeries_coeff (r : ℕ) (D : LaurentSeries K) (k : ℤ) :
    (sectionSeries p u r D).coeff k =
      (iterateFrobeniusEquiv K p u).symm (D.coeff ((p ^ u : ℕ) * k + r)) := by
  rw [sectionSeries, cartier_coeff, coeff_single_mul, one_mul]
  congr 2
  ring

private theorem sectionSeries_add (r : ℕ) (D E : LaurentSeries K) :
    sectionSeries p u r (D + E) = sectionSeries p u r D + sectionSeries p u r E := by
  ext k
  simp only [sectionSeries_coeff, coeff_add, map_add]

private theorem sectionSeries_zero (r : ℕ) : sectionSeries p u r (0 : LaurentSeries K) = 0 := by
  ext k
  simp only [sectionSeries_coeff, coeff_zero, map_zero]

omit [ExpChar K p] [PerfectRing K p] in
private theorem section_term_coeff (r : ℕ) (U : LaurentSeries K) (k : ℤ) :
    (parameter K ^ r * U ^ p ^ u).coeff k = (U ^ p ^ u).coeff (k - r) := by
  rw [parameter_pow, coeff_single_mul, one_mul]

omit [PerfectRing K p] in
private theorem section_term_other (r : ℕ) (U : LaurentSeries K) (k : ℤ)
    (hr : r < p ^ u) (hk : k % (p ^ u : ℕ) ≠ r) :
    (parameter K ^ r * U ^ p ^ u).coeff k = 0 := by
  rw [section_term_coeff]
  apply coeff_pow_frobenius_of_not_dvd
  rintro ⟨a, ha⟩
  apply hk
  rw [show k = r + (p ^ u : ℕ) * a by omega, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hr)]

/-- Unique reconstruction of a Laurent series from all its q Frobenius coordinates. -/
theorem sum_sections (D : LaurentSeries K) :
    ∑ r ∈ Finset.range (p ^ u), parameter K ^ r * sectionSeries p u r D ^ p ^ u = D := by
  ext k
  let q : ℤ := (p ^ u : ℕ)
  have hq : 0 < q := by dsimp [q]; exact_mod_cast expChar_pow_pos K p u
  let r := (k % q).toNat
  have hr : (r : ℤ) = k % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  have hr' : r < p ^ u := by
    exact_mod_cast (show (r : ℤ) < ((p ^ u : ℕ) : ℤ) from hr.trans_lt (Int.emod_lt_of_pos _ hq))
  rw [coeff_sum, Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr')]
  · rw [section_term_coeff, hr]
    have hkr : q * (k / q) + k % q = k := Int.mul_ediv_add_emod k q
    rw [show k - k % q = q * (k / q) by omega, coeff_pow_frobenius_mul, sectionSeries_coeff,
      hr, hkr]
    exact (iterateFrobeniusEquiv K p u).apply_symm_apply _
  · intro b hb hbr
    apply section_term_other p u b _ k (Finset.mem_range.mp hb)
    rw [← hr]
    exact_mod_cast hbr.symm

private theorem section_coordinate (r i : ℕ) (hr : r < p ^ u) (hi : i < p ^ u)
    (U : LaurentSeries K) :
    sectionSeries p u i (parameter K ^ r * U ^ p ^ u) = if i = r then U else 0 := by
  ext k
  rw [sectionSeries_coeff]
  by_cases h : i = r
  · subst i
    rw [ite_eq_left rfl, section_term_coeff, add_sub_cancel_right, coeff_pow_frobenius_mul]
    exact (iterateFrobeniusEquiv K p u).symm_apply_apply _
  · rw [ite_eq_right h, section_term_other p u r U _ hr, map_zero, coeff_zero]
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (by exact_mod_cast hi)]
    exact_mod_cast h

/-- The last Frobenius coordinate is exactly the Cartier operator on differentials. -/
theorem section_last (D : LaurentSeries K) :
    sectionSeries p u (p ^ u - 1) D = cartier p u D := by
  ext k
  rw [sectionSeries_coeff, cartier_coeff, Nat.cast_sub (expChar_pow_pos K p u), Nat.cast_one]
  congr 2
  ring


variable {R : Type*} [CommRing R]

/-- Evaluation of the Frobenius expansion at v in a coefficient algebra. -/
noncomputable def jetAdd (f : LaurentSeries K →+* R) (v : R) : LaurentSeries K →+ R where
  toFun D := ∑ r ∈ Finset.range (p ^ u), v ^ r * f (sectionSeries p u r D ^ p ^ u)
  map_zero' := by simp [sectionSeries_zero, zero_pow (expChar_pow_pos K p u).ne']
  map_add' D E := by
    have : ExpChar (LaurentSeries K) p :=
      expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
    simp only [sectionSeries_add, add_pow_expChar_pow, map_add, mul_add, Finset.sum_add_distrib]

private theorem jetAdd_term (f : LaurentSeries K →+* R) (v : R)
    (r : ℕ) (hr : r < p ^ u) (U : LaurentSeries K) :
    jetAdd p u f v (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) := by
  change ∑ i ∈ Finset.range _, _ = _
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
  · rw [section_coordinate p u r r hr hr, ite_eq_left rfl]
  · intro i hi hir
    rw [section_coordinate p u r i hr (Finset.mem_range.mp hi), ite_eq_right hir,
      zero_pow (expChar_pow_pos K p u).ne', map_zero, mul_zero]

private theorem jetAdd_term_any (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) (r : ℕ) (U : LaurentSeries K) :
    jetAdd p u f v (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) := by
  let q := p ^ u
  let a := r / q
  let b := r % q
  have hr : b + q * a = r := Nat.mod_add_div _ _
  have hrem : b < q := Nat.mod_lt _ (expChar_pow_pos K p u)
  have rewriteTerm : parameter K ^ r * U ^ q =
      parameter K ^ b * (parameter K ^ a * U) ^ q := by
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.mul_comm a q, hr]
  rw [rewriteTerm, jetAdd_term p u f v b hrem, mul_pow, map_mul, ← mul_assoc, ← pow_mul,
    Nat.mul_comm a q, pow_mul, map_pow, ← hv, ← pow_mul, ← pow_add, hr]

/-- Frobenius coordinates define a ring homomorphism whenever the new parameter has
the same q-th power as the original one. -/
noncomputable def jetHom (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) : LaurentSeries K →+* R where
  __ := jetAdd p u f v
  map_one' := by
    change jetAdd p u f v 1 = 1
    simpa only [pow_zero, one_mul, one_pow, map_one] using
      jetAdd_term p u f v 0 (expChar_pow_pos K p u) 1
  map_mul' D E := by
    change jetAdd p u f v (D * E) = jetAdd p u f v D * jetAdd p u f v E
    let q := p ^ u
    let term (i : ℕ) (U : LaurentSeries K) := parameter K ^ i * U ^ q
    have hterm (i j : ℕ) (U V : LaurentSeries K) :
        jetAdd p u f v (term i U * term j V) =
          jetAdd p u f v (term i U) * jetAdd p u f v (term j V) := by
      change jetAdd p u f v (parameter K ^ i * U ^ q * (parameter K ^ j * V ^ q)) = _
      rw [mul_mul_mul_comm, ← pow_add, ← mul_pow, jetAdd_term_any p u f v hv]
      change v ^ (i + j) * f ((U * V) ^ q) =
        jetAdd p u f v (parameter K ^ i * U ^ q) * jetAdd p u f v (parameter K ^ j * V ^ q)
      rw [jetAdd_term_any p u f v hv, jetAdd_term_any p u f v hv, pow_add, mul_pow,
        map_mul, mul_mul_mul_comm]
    conv => lhs; rw [← sum_sections p u D, ← sum_sections p u E]
    conv => rhs; rw [← sum_sections p u D, ← sum_sections p u E]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm j i _ _

/-- On a monomial times a q-th power, the jet substitutes v for s and leaves the
q-th power in the coefficient ring. -/
theorem jetHom_term (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) (r : ℕ) (U : LaurentSeries K) :
    jetHom p u f v hv (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) :=
  jetAdd_term_any p u f v hv r U

/-- Evaluating s + δ for a nilpotent infinitesimal δ of order at most q. -/
noncomputable def taylorJet [ExpChar R p] (f : LaurentSeries K →+* R) (δ : R)
    (hδ : δ ^ p ^ u = 0) : LaurentSeries K →+* R :=
  jetHom p u f (f (parameter K) + δ) <| by rw [add_pow_expChar_pow, hδ, add_zero, map_pow]


/-- Polynomial of degree less than q representing the truncated Taylor expansion. -/
noncomputable def jetPolynomial (D : LaurentSeries K) : Polynomial (LaurentSeries K) :=
  ∑ r ∈ Finset.range (p ^ u),
    Polynomial.C (sectionSeries p u r D ^ p ^ u) * (Polynomial.X + Polynomial.C (parameter K)) ^ r

/-- The Taylor representative of a single Frobenius-basis term. -/
theorem jetPolynomial_term (r : ℕ) (hr : r < p ^ u) (U : LaurentSeries K) :
    jetPolynomial p u (parameter K ^ r * U ^ p ^ u) =
      Polynomial.C (U ^ p ^ u) * (Polynomial.X + Polynomial.C (parameter K)) ^ r := by
  rw [jetPolynomial, Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
  · rw [section_coordinate p u r r hr hr, ite_eq_left rfl]
  · intro i hi hir
    rw [section_coordinate p u r i hr (Finset.mem_range.mp hi), ite_eq_right hir,
      zero_pow (expChar_pow_pos K p u).ne', map_zero, zero_mul]

/-- Evaluating the representative at a nilpotent element gives the Taylor homomorphism. -/
theorem eval_jetPolynomial [ExpChar R p] (f : LaurentSeries K →+* R) (δ : R)
    (hδ : δ ^ p ^ u = 0) (D : LaurentSeries K) :
    (jetPolynomial p u D).eval₂ f δ = taylorJet p u f δ hδ D := by
  change (jetPolynomial p u D).eval₂ f δ =
    ∑ r ∈ Finset.range (p ^ u), (f (parameter K) + δ) ^ r * f (sectionSeries p u r D ^ p ^ u)
  simp only [jetPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm, mul_comm]

/-- The coefficient of the last surviving Taylor term, u^(q−1), is the q-th power
of the Laurent coefficient series of the Cartier differential. -/
theorem jetPolynomial_top_coeff (D : LaurentSeries K) :
    (jetPolynomial p u D).coeff (p ^ u - 1) = cartier p u D ^ p ^ u := by
  classical
  have hq := expChar_pow_pos K p u
  rw [jetPolynomial, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem (p ^ u - 1) (Finset.mem_range.mpr (by omega))]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, section_last]
    simp
  · intro i hi hne
    have hlt : i < p ^ u - 1 := by have := Finset.mem_range.mp hi; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hlt]
    simp

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueLaurentDerivative.lean
section

/-! # The branch derivative in the Taylor jet

The Laurent derivative of each q-th power vanishes. The finite Frobenius
expansion then identifies the jet of the branch derivative with the formal
derivative of the jet in its nilpotent variable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries

variable {K : Type*} [Field K] (p u : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- The derivative with respect to the Laurent parameter has coefficient
(k+1) a_{k+1} at k, also for negative k. -/
theorem laurentDerivative_coeff (D : LaurentSeries K) (k : ℤ) :
    (LaurentSeries.derivative K D).coeff k = ((k + 1 : ℤ) : K) * D.coeff (k + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private theorem parameterTerm_coeff (r : ℕ) (V : LaurentSeries K) (k : ℤ) :
    (parameter K ^ r * V).coeff k = V.coeff (k - r) := by
  rw [parameter, single_pow, coeff_single_mul]
  simp

omit [PerfectRing K p] in
/-- The derivative differentiates the power of s and kills every q-th power. -/
theorem laurentDerivative_term (hu : 0 < u) (r : ℕ) (U : LaurentSeries K) :
    LaurentSeries.derivative K (parameter K ^ r * U ^ p ^ u) =
      r • (parameter K ^ (r - 1) * U ^ p ^ u) := by
  ext k
  rw [laurentDerivative_coeff, parameterTerm_coeff, coeff_smul, nsmul_eq_mul, parameterTerm_coeff]
  by_cases h : ((p ^ u : ℕ) : ℤ) ∣ k + 1 - r
  · obtain ⟨j, hj⟩ := h
    have hz : ((k + 1 : ℤ) : K) = (r : K) := by
      have hcast := congrArg (fun x : ℤ => (x : K)) hj
      push_cast at hcast ⊢
      rw [CharP.cast_eq_zero K p, zero_pow hu.ne', zero_mul] at hcast
      exact sub_eq_zero.mp hcast
    rw [hz]
    by_cases hr : r = 0
    · simp [hr]
    · rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one, show k + 1 - r = k - (r - 1) by ring]
  · rw [coeff_pow_frobenius_of_not_dvd p u _ _ h, mul_zero]
    by_cases hr : r = 0
    · simp [hr]
    · rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one, show k - (r - 1) = k + 1 - r by ring,
        coeff_pow_frobenius_of_not_dvd p u _ _ h, mul_zero]

variable {R : Type*} [CommRing R] [ExpChar R p]

/-- Differentiating the polynomial representative before substitution agrees with
substituting in the Laurent derivative, for any nilpotent perturbation of order q. -/
theorem eval_jetPolynomial_derivative (hu : 0 < u) (f : LaurentSeries K →+* R)
    (δ : R) (hδ : δ ^ p ^ u = 0) (D : LaurentSeries K) :
    (jetPolynomial p u D).derivative.eval₂ f δ =
      taylorJet p u f δ hδ (LaurentSeries.derivative K D) := by
  rw [jetPolynomial, Polynomial.derivative_sum, Polynomial.eval₂_finsetSum]
  conv_rhs => rw [← sum_sections p u D]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_add_C_pow, laurentDerivative_term p u hu,
    map_nsmul, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
  rw [Polynomial.eval₂_C]
  change f (_ ^ p ^ u) * (f r * (δ + f (parameter K)) ^ (r - 1)) =
    r • jetHom p u f (f (parameter K) + δ) _ (parameter K ^ (r - 1) * _ ^ p ^ u)
  rw [jetHom_term, nsmul_eq_mul, map_natCast, add_comm]
  ring

/-- The value of a Taylor jet at zero is the given Laurent series. -/
theorem taylorJet_zero (f : LaurentSeries K →+* R) (D : LaurentSeries K) :
    taylorJet p u f 0 (zero_pow (expChar_pow_pos K p u).ne') D = f D := by
  change ∑ r ∈ Finset.range _, (f (parameter K) + 0) ^ r * f (sectionSeries p u r D ^ p ^ u) = _
  simpa only [map_sum, map_mul, map_pow, add_zero] using congrArg f (sum_sections p u D)

/-- The coefficient of degree one in the jet gives the Laurent derivative. -/
theorem jetPolynomial_coeff_one (hu : 0 < u) (D : LaurentSeries K) :
    (jetPolynomial p u D).coeff 1 = LaurentSeries.derivative K D := by
  have : ExpChar (LaurentSeries K) p :=
    expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
  have h := eval_jetPolynomial_derivative p u hu (RingHom.id (LaurentSeries K)) 0
    (zero_pow (expChar_pow_pos K p u).ne') D
  rw [taylorJet_zero] at h
  simpa [← Polynomial.eval₂_at_apply, Polynomial.coeff_derivative] using h

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueBranchJet.lean
section

/-!
# Truncated jets in a branch parameter

The top coefficient of the quotient by `U^p` reads the one-variable Cartier
operator. Replacing `U` by the increment of another Laurent parameter and
multiplying by its differential changes this functional by its Frobenius
Jacobian. This applies to ramified parameters whenever their derivative is
nonzero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.BranchJet

open Polynomial
open scoped LaurentSeries

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- The univariate truncated jet algebra at the branch. -/
abbrev Ring (K : Type*) [Field K] (p : ℕ) := AdjoinRoot ((X : (LaurentSeries K)[X]) ^ p)

private noncomputable abbrev modulus := (X : (LaurentSeries K)[X]) ^ p

/-- The nilpotent increment of the branch uniformizer. -/
noncomputable def increment : Ring K p := AdjoinRoot.root (modulus p)

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] in
/-- The defining power of the increment vanishes. -/
theorem increment_pow : (increment (K := K) p) ^ p = 0 := by
  rw [increment, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_zero]

omit [CharP K p] [PerfectRing K p] in
private theorem of_injective : Function.Injective (AdjoinRoot.of (modulus (K := K) p)) :=
  AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow _) (by
    rw [degree_X_pow]; exact_mod_cast (Fact.out : p.Prime).pos)

/-- The Laurent completion has the characteristic of its coefficient field. -/
scoped instance laurentChar : CharP (LaurentSeries K) p :=
  charP_of_injective_ringHom HahnSeries.C_injective p

/-- Truncation of the positive-order jet preserves the characteristic. -/
scoped instance jetChar : CharP (Ring K p) p :=
  charP_of_injective_ringHom (of_injective p) p

/-- Taylor substitution at the nilpotent increment of the uniformizer. -/
noncomputable def jet : LaurentSeries K →+* Ring K p :=
  taylorJet p 1 (AdjoinRoot.of (modulus p)) (increment p) (by simpa using increment_pow (K := K) p)

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] in
/-- Coefficient of degree `p−1` on the quotient. -/
noncomputable def top : Ring K p →ₗ[LaurentSeries K] LaurentSeries K :=
  (Polynomial.lcoeff _ (p-1)).comp (AdjoinRoot.modByMonicHom (monic_X_pow _))

omit [CharP K p] [PerfectRing K p] in
/-- Multiples of the truncating monomial have zero top coefficient. -/
theorem top_mk (f : (LaurentSeries K)[X]) :
    top p (AdjoinRoot.mk (modulus p) f) = f.coeff (p-1) := by
  change (f %ₘ (X ^ p)).coeff (p-1) = _
  rw [modByMonic_eq_sub_mul_div, coeff_sub, coeff_X_pow_mul', ite_eq_right, sub_zero]
  have := (Fact.out : p.Prime).pos
  omega

/-- The jet equals the class of its Taylor polynomial representative. -/
theorem jet_eq_mk (D : LaurentSeries K) :
    jet p D = AdjoinRoot.mk (modulus p) (jetPolynomial p 1 D) := by
  rw [jet, ← eval_jetPolynomial, ← AdjoinRoot.aeval_eq, aeval_def]
  rfl

/-- Taking the top coefficient of a branch Taylor jet is Frobenius of Cartier. -/
theorem top_jet (D : LaurentSeries K) : top p (jet p D) = cartier p 1 D ^ p := by
  rw [jet_eq_mk, top_mk]
  simpa using jetPolynomial_top_coeff p 1 D

/-- Taylor substitution fixes Frobenius powers of Laurent functions. -/
theorem jet_pow (D : LaurentSeries K) :
    jet p (D ^ p) = algebraMap (LaurentSeries K) (Ring K p) (D ^ p) := by
  unfold jet taylorJet
  simpa using jetHom_term p 1 (AdjoinRoot.of (modulus (K := K) p))
    ((AdjoinRoot.of (modulus p)) (parameter K) + increment p)
    (by rw [pow_one, add_pow_char, increment_pow, add_zero, map_pow]) 0 D

/-- Taylor substitution fixes every element from a perfect coefficient field. -/
theorem jet_comp_of_perfect {E : Type*} [Field E] [ExpChar E p] [PerfectRing E p]
    (φ : E →+* LaurentSeries K) :
    (jet p).comp φ = (algebraMap _ (Ring K p)).comp φ := by
  ext c
  obtain ⟨b, hb⟩ := surjective_frobenius E p c
  change b ^ p = c at hb
  rw [← hb]
  simp only [RingHom.comp_apply, map_pow]
  exact (map_pow (jet p) (φ b) p).symm.trans ((jet_pow p (φ b)).trans (map_pow _ _ _))

/-- The Frobenius power of the Jacobian can leave the branch jet before taking
the top coefficient. This is the scalar manipulation in the chart formula. -/
theorem jacobian_weight (J A t' : LaurentSeries K) (hJ : J ≠ 0) :
    (t'^p)⁻¹ * top p (jet p (J^(p-1)) * jet p A * jet p t') =
      ((J / t') * cartier p 1 (A * (t'/J)))^p := by
  have hpow : J ^ p = J ^ (p-1) * J := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have h : J ^ (p-1) * A * t' = J ^ p * (A * (t'/J)) := by
    rw [hpow]
    field_simp
  rw [← map_mul, ← map_mul, h, map_mul, jet_pow, ← Algebra.smul_def, map_smul,
    smul_eq_mul, top_jet, mul_pow, div_pow, div_eq_mul_inv]
  ring

/-- The increment of any Laurent function is killed by the same Frobenius power. -/
theorem jet_sub_pow (D : LaurentSeries K) :
    (jet p D - algebraMap _ (Ring K p) D)^p = 0 := by
  rw [sub_pow_char, ← map_pow, ← map_pow, jet_pow, sub_self]

/-- A change of parameter on the differential jet scales the top coefficient by
the Frobenius of the new parameter's derivative. -/
theorem top_increment_derivative (t : LaurentSeries K) (r : ℕ) :
    top p ((jet p t - algebraMap _ (Ring K p) t)^r *
      jet p (LaurentSeries.derivative K t)) =
    if r = p - 1 then (LaurentSeries.derivative K t)^p else 0 := by
  let T := jetPolynomial p 1 t - C t
  have hzero : T.coeff 0 = 0 := by
    have h := eval_jetPolynomial p 1 (RingHom.id (LaurentSeries K)) 0
      (by simp [zero_pow (Fact.out : p.Prime).ne_zero]) t
    rw [taylorJet_zero] at h
    change (jetPolynomial p 1 t - C t).coeff 0 = 0
    rw [coeff_sub, coeff_C_zero, sub_eq_zero, coeff_zero_eq_eval_zero]
    exact h
  have hone : T.coeff 1 = LaurentSeries.derivative K t := by
    change (jetPolynomial p 1 t - C t).coeff 1 = _
    rw [coeff_sub, coeff_C, ite_eq_right (by decide), sub_zero, jetPolynomial_coeff_one p 1 (by decide)]
  have hj : jet p t - algebraMap _ (Ring K p) t = AdjoinRoot.mk (modulus p) T := by
    dsimp only [T]
    rw [jet_eq_mk, map_sub, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  have hder : jet p (LaurentSeries.derivative K t) = AdjoinRoot.mk (modulus p) T.derivative := by
    rw [jet, ← eval_jetPolynomial_derivative p 1 (by decide), ← AdjoinRoot.aeval_eq, aeval_def]
    simp [T, AdjoinRoot.algebraMap_eq, increment]
  rw [hj, hder, ← map_pow, ← map_mul, top_mk]
  have h := top_jet_change p ((X : (LaurentSeries K)[X]) ^ r) T hzero
  simpa [hone, coeff_X_pow, ite_mul, eq_comm] using h

end Residue.BranchJet

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueCoordinateJets.lean
section

/-!
# Coordinates on the two successive jet algebras

The parameter directions are truncated over the univariate branch jet.
Translating the parameter directions by their branch increments and changing
the last coordinate from the uniformizer to `t` gives the normalized
coefficient functional of the ambient chart.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.CoordinateJets

open BranchJet JetRing
open scoped BigOperators

noncomputable section

variable {κ σ : Type*} [Field κ] [Fintype σ] (p : ℕ) [Fact p.Prime]
  [CharP κ p] [PerfectRing κ p]

/-- The parameter jet algebra over the jet in the branch uniformizer. -/
abbrev Combined (σ κ : Type*) [Field κ] (p : ℕ) :=
  JetRing.Carrier σ (BranchJet.Ring κ p) (p-1)

/-- The parameter and time increments under the Taylor substitution. -/
def delta (x : σ → LaurentSeries κ) (t : LaurentSeries κ) : Option σ → Combined σ κ p
  | none => algebraMap (BranchJet.Ring κ p) _ (jet p t - algebraMap _ _ t)
  | some i => algebraMap (BranchJet.Ring κ p) _ (jet p (x i) - algebraMap _ _ (x i)) +
      coord (p-1) i

/-- The normalized top coefficient in the two successive jet rings. -/
def chartTop (t : LaurentSeries κ) : Combined σ κ p →ₗ[LaurentSeries κ] LaurentSeries κ :=
  ((LaurentSeries.derivative κ t)^p)⁻¹ •
    ((BranchJet.top p).comp <| (LinearMap.mulRight _ (jet p (LaurentSeries.derivative κ t))).comp <|
      (JetRing.top (ι := σ) (B := BranchJet.Ring κ p) (p-1)).restrictScalars (LaurentSeries κ))

/-- The chart top functional is one on the top monomial and zero on the other
reduced monomials, including when the time function is ramified. -/
theorem chartTop_monomial (x : σ → LaurentSeries κ) (t : LaurentSeries κ)
    (ht : LaurentSeries.derivative κ t ≠ 0) (b : Option σ → ℕ) (hb : ∀ i, b i ≤ p-1) :
    chartTop p t (∏ i, delta p x t i ^ b i) = if b = (fun _ => p-1) then 1 else 0 := by
  classical
  let z (i : σ) := jet p (x i) - algebraMap _ (BranchJet.Ring κ p) (x i)
  have htX := jet_top_translate (p-1) (JetRing.top (ι := σ) (B := BranchJet.Ring κ p) (p-1))
    z (coord (p-1)) (fun b _ => top_monomial (p-1) b) (fun i => b (some i)) (fun i => hb _)
  rw [Fintype.prod_option]
  change ((LaurentSeries.derivative κ t)^p)⁻¹ *
    BranchJet.top p (JetRing.top (p-1)
      ((algebraMap (BranchJet.Ring κ p) _ (jet p t - algebraMap _ _ t)) ^ b none *
        ∏ i, (algebraMap (BranchJet.Ring κ p) _ (z i) + coord (p-1) i)^b (some i)) *
        jet p (LaurentSeries.derivative κ t)) = _
  rw [← map_pow (algebraMap (BranchJet.Ring κ p) (Combined σ κ p)), ← Algebra.smul_def,
    map_smul, smul_eq_mul, htX]
  split_ifs with hx ha
  · rw [mul_one, top_increment_derivative, ite_eq_left (congrFun ha none), inv_mul_cancel₀
      (pow_ne_zero _ ht)]
  · have hn : b none ≠ p - 1 := by
      intro hn
      exact ha (funext fun i => by cases i with
        | none => exact hn
        | some j => exact congrFun hx j)
    rw [mul_one, top_increment_derivative, ite_eq_right hn, mul_zero]
  · rename_i ha
    exact False.elim (hx (by rw [ha]))
  · simp

omit [Fintype σ] in
/-- Every translated increment is nilpotent of the truncation order. -/
theorem delta_pow [ExpChar (Combined σ κ p) p] (x : σ → LaurentSeries κ) (t : LaurentSeries κ)
    (i : Option σ) : delta p x t i ^ p = 0 := by
  cases i with
  | none => rw [delta, ← map_pow, jet_sub_pow, map_zero]
  | some i =>
    rw [delta, add_pow_expChar, ← map_pow, jet_sub_pow, map_zero, zero_add]
    have := coord_pow (B := BranchJet.Ring κ p) (p-1) i
    rwa [Nat.sub_add_cancel (Fact.out : p.Prime).pos] at this

end
end Residue.CoordinateJets

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueApproximation.lean
section

/-! # Laurent-polynomial approximation at the finite branch

Section 10.2 replaces a rational function in the parameters by a polynomial
in the parameters, `t`, and `t⁻¹`, preserving a prescribed residue. We can
clear an arbitrary denominator directly. If `ord(t) = e` and `ord(b) = v`,
then `b^e t^(-v)` has order zero. Its leading coefficient lies in a finite
field, so a fixed positive power has leading coefficient one. A finite
geometric sum now approximates `b⁻¹` to any prescribed precision.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries

variable {κ : Type*} [Field κ]

private theorem order_inv {x : LaurentSeries κ} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have h := order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, order_one] at h
  omega

private theorem order_zpow {x : LaurentSeries κ} (hx : x ≠ 0) (n : ℤ) :
    (x ^ n).order = n * x.order := by
  cases n with
  | ofNat n => simp [order_pow]
  | negSucc n => rw [zpow_negSucc, order_inv (pow_ne_zero _ hx), order_pow, Int.negSucc_eq]; simp; ring

private theorem leading_pow (x : LaurentSeries κ) (n : ℕ) :
    (x ^ n).leadingCoeff = x.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, leadingCoeff_mul, ih, pow_succ]

private theorem zpow_mem {S : Subring (LaurentSeries κ)} {t : LaurentSeries κ}
    (ht : t ∈ S) (hti : t⁻¹ ∈ S) (n : ℤ) : t ^ n ∈ S := by
  cases n with
  | ofNat n => exact S.pow_mem ht n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact S.pow_mem hti _

/-- Every nonzero denominator times a Laurent-polynomial multiplier can be
made congruent to one in the residue field. -/
theorem exists_normalized_denominator [Fintype κ] (S : Subring (LaurentSeries κ))
    {t b : LaurentSeries κ} (ht : t ∈ S) (hti : t⁻¹ ∈ S) (hv : 0 < t.order)
    (hb : b ∈ S) (hb0 : b ≠ 0) : ∃ c ∈ S, 0 < (1 - b * c).orderTop := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at hv
  let j := t.order.toNat - 1
  let k := Fintype.card κ - 2
  have hj : (j + 1 : ℕ) = t.order.toNat := by dsimp [j]; omega
  have hk : k + 1 = Fintype.card κ - 1 := by
    dsimp [k]; have := Fintype.one_lt_card (α := κ); omega
  let v := b ^ j * t ^ (-b.order)
  let u := b * v
  have hm : v ∈ S := S.mul_mem (S.pow_mem hb _) (zpow_mem ht hti _)
  have hu : u ∈ S := S.mul_mem hb hm
  have hv0 : v ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) (zpow_ne_zero _ ht0)
  have hu0 : u ≠ 0 := mul_ne_zero hb0 hv0
  have horder : u.order = 0 := by
    change (b * (b ^ j * t ^ (-b.order))).order = 0
    rw [order_mul hb0 hv0, order_mul (pow_ne_zero _ hb0) (zpow_ne_zero _ ht0), order_pow,
      order_zpow ht0, nsmul_eq_mul]
    have hcast : (j : ℤ) + 1 = t.order := by omega
    rw [← hcast]; ring
  refine ⟨v * u ^ k, S.mul_mem hm (S.pow_mem hu _), ?_⟩
  have he : b * (v * u ^ k) = u ^ (k + 1) := by rw [← mul_assoc, pow_succ']
  rw [he, ← neg_sub, orderTop_neg, orderTop_self_sub_one_pos_iff,
    ← order_eq_orderTop_of_ne_zero (pow_ne_zero _ hu0), order_pow, horder, nsmul_zero,
    leading_pow, hk]
  exact ⟨rfl, FiniteField.pow_card_sub_one_eq_one _ (leadingCoeff_eq_zero.not.mpr hu0)⟩

/-- Approximate a quotient by an element of the Laurent-polynomial ring at
an arbitrary prescribed order, allowing the difference to be exactly zero. -/
theorem approximate_quotient [Fintype κ] (S : Subring (LaurentSeries κ))
    {t a b : LaurentSeries κ} (ht : t ∈ S) (hti : t⁻¹ ∈ S) (hv : 0 < t.order)
    (ha : a ∈ S) (hb : b ∈ S) (N : ℤ) : ∃ f ∈ S, (N : WithTop ℤ) ≤ (a / b - f).orderTop := by
  by_cases hx : a / b = 0
  · exact ⟨0, S.zero_mem, by simp [hx]⟩
  have hb0 : b ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨c, hc, hres⟩ := exists_normalized_denominator S ht hti hv hb hb0
  let d := 1 - b * c
  let n := (N - (a / b).order).toNat + 1
  let G := ∑ i ∈ Finset.range n, d ^ i
  have hd : d ∈ S := S.sub_mem S.one_mem (S.mul_mem hb hc)
  have hg : G ∈ S := S.sum_mem fun i _ => S.pow_mem hd i
  refine ⟨a * c * G, S.mul_mem (S.mul_mem ha hc) hg, ?_⟩
  have hg' : G * (b * c) = 1 - d ^ n := by simpa [G, d] using geom_sum_mul_neg d n
  have he : a / b - a * c * G = a / b * d ^ n := by
    field_simp [hb0]; linear_combination -a * hg'
  rw [he]
  by_cases hd0 : d = 0
  · simp [hd0, n]
  · have hdpos : 0 < d.order := by
      change 0 < d.orderTop at hres
      rwa [← order_eq_orderTop_of_ne_zero hd0, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hres
    rw [← order_eq_orderTop_of_ne_zero (mul_ne_zero hx (pow_ne_zero _ hd0)), WithTop.coe_le_coe,
      order_mul hx (pow_ne_zero _ hd0), order_pow, nsmul_eq_mul]
    have hn : N - (a / b).order ≤ (n : ℤ) := by dsimp [n]; omega
    exact (by nlinarith [(show 0 ≤ (n : ℤ) by positivity),
      mul_nonneg (show 0 ≤ (n : ℤ) by positivity) (show 0 ≤ d.order - 1 by omega)])

/-- Evaluation of the two named Laurent variables, `t` and `t⁻¹`, alongside the
coordinate functions of the chosen branch. -/
noncomputable def branchCoordinates {ι : Type*} (x : ι → LaurentSeries κ) (t : LaurentSeries κ) :
    ι ⊕ Bool → LaurentSeries κ := Sum.elim x (fun b => if b then t else t⁻¹)

/-- Rational functions in the coordinates can be replaced by explicit polynomials
in `x`, `t` and `t⁻¹` without changing their residue against a given differential. -/
theorem exists_residue_polynomial [Fintype κ] {E ι : Type*} [Field E] [Algebra E (LaurentSeries κ)]
    (x : ι → LaurentSeries κ) {t z : LaurentSeries κ} (ht : 0 < t.order)
    (hz : z ∈ IntermediateField.adjoin E (Set.range (branchCoordinates x t))) (η : LaurentSeries κ) :
    ∃ f : MvPolynomial (ι ⊕ Bool) E,
      res (MvPolynomial.aeval (branchCoordinates x t) f * η) = res (z * η) := by
  let y := branchCoordinates x t
  let A := Algebra.adjoin E (Set.range y)
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  have h1 : t ∈ A := Algebra.subset_adjoin ⟨Sum.inr true, rfl⟩
  have h2 : t⁻¹ ∈ A := Algebra.subset_adjoin ⟨Sum.inr false, rfl⟩
  obtain ⟨v, hmem, hv⟩ := approximate_quotient A.toSubring h1 h2 ht ha hb (-η.order)
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (ι ⊕ Bool) E, MvPolynomial.aeval y f = v := by
    have hv' : v ∈ (MvPolynomial.aeval (R := E) y).range := by
      rw [MvPolynomial.aeval_range]; exact hmem
    exact hv'
  refine ⟨f, ?_⟩
  change res (MvPolynomial.aeval y f * η) = _
  rw [hf]
  by_cases he : η = 0
  · simp [he]
  by_cases h : a / b - v = 0
  · rw [sub_eq_zero.mp h]
  have hval : -η.order ≤ (a / b - v).order := by
    rwa [← order_eq_orderTop_of_ne_zero h, WithTop.coe_le_coe] at hv
  have hdiff : res ((a / b - v) * η) = 0 :=
    coeff_eq_zero_of_lt_order (by rw [order_mul h he]; omega)
  symm
  simpa only [res, sub_mul, coeff_sub, sub_eq_zero] using hdiff

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueApproximationPlace.lean
section

/-! # A polynomial test of absolute residue one

At the chosen branch, multiply a lift of a suitable residue by an integral
power of its uniformizer. Against a nonzero test differential this attains
any prescribed residue. Laurent-polynomial approximation of the resulting
rational function preserves the residue and supplies the test of Section 10.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries IsLocalRing
open scoped PowerSeries

private theorem res_shift_regular {κ : Type*} [Field κ] (η : LaurentSeries κ) (w : κ⟦X⟧) :
    res (single (-1 - η.order) (1 : κ) * ofPowerSeries ℤ κ w * η) =
      PowerSeries.coeff 0 w * η.leadingCoeff := by
  let v := η.order
  have he : single (-1 - v) (1 : κ) * ofPowerSeries ℤ κ w * η =
      single (-1 : ℤ) 1 * ofPowerSeries ℤ κ (w * η.powerSeriesPart) := by
    calc
      _ = single (-1 - v) (1 : κ) * ofPowerSeries ℤ κ w *
            (single v 1 * ofPowerSeries ℤ κ η.powerSeriesPart) := by
              rw [LaurentSeries.single_order_mul_powerSeriesPart]
      _ = (single (-1 - v) (1 : κ) * single v 1) *
            (ofPowerSeries ℤ κ w * ofPowerSeries ℤ κ η.powerSeriesPart) := by ring
      _ = _ := by rw [single_mul_single, sub_add_cancel, one_mul, map_mul]
  rw [he, res, coeff_single_mul, sub_self, one_mul,
    show (0 : ℤ) = ↑(0 : ℕ) by rfl, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero, leadingCoeff_eq]

variable {O K E ι : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Field K] [Algebra O K] [IsFractionRing O K]
  [Field E] [Algebra E K]

/-- Any residue is attained against a nonzero differential by a function
in the original function field of the branch. -/
theorem exists_function_residue (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0)
    (c : ResidueField O) : ∃ z : K, res (branchLaurentExpansion p π hπ K z * η) = c := by
  obtain ⟨w, hw⟩ := residue_surjective (c / η.leadingCoeff)
  let ρ := branchLaurentExpansion p π hπ K
  have hvar : ρ (algebraMap O K π) = single 1 1 := by
    change branchLaurentExpansion p π hπ K _ = _
    rw [branchLaurentExpansion_regular, branchExpansion_uniformizer]
    exact ofPowerSeries_X
  refine ⟨algebraMap O K π ^ (-1 - η.order) * algebraMap O K w, ?_⟩
  change res (ρ (_ * _) * _) = _
  rw [map_mul, map_zpow₀, hvar, ← RatFunc.single_zpow,
    show ρ (algebraMap O K w) = ofPowerSeries ℤ _ (branchExpansion p π hπ w) from
      branchLaurentExpansion_regular p π hπ K w,
    res_shift_regular, coeff_zero_branchExpansion, hw, div_mul_cancel₀ _ (leadingCoeff_eq_zero.not.mpr hη)]

/-- Canonical prime-field structure on the residue field of the branch. -/
@[instance_reducible] noncomputable def branchPrimeAlgebra : Algebra (ZMod p) (ResidueField O) := ZMod.algebra _ _

attribute [local instance] branchPrimeAlgebra

/-- Over the function field `E(t,x)`, an actual polynomial in `x,t,t⁻¹` attains
absolute trace one against any nonzero differential at the chosen finite place. -/
theorem exists_trace_one_polynomial (x : ι → K) (t : K)
    (hgen : IntermediateField.adjoin E (insert t (Set.range x)) = ⊤)
    (ht : 0 < (branchLaurentExpansion p π hπ K t).order)
    (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0) :
    let ρ := branchLaurentExpansion p π hπ K
    ∃ f : MvPolynomial (ι ⊕ Bool) E, tracedRes p
      (MvPolynomial.eval₂ (ρ.comp (algebraMap E K)) (branchCoordinates (ρ ∘ x) (ρ t)) f * η) = 1 := by
  classical
  let κ := ResidueField O
  let := Fintype.ofFinite κ
  let ρ := branchLaurentExpansion p π hπ K
  let : Algebra E (LaurentSeries κ) := (ρ.comp (algebraMap E K)).toAlgebra
  let φ : K →ₐ[E] LaurentSeries κ := ⟨ρ, fun _ => rfl⟩
  let A := IntermediateField.adjoin E (Set.range (branchCoordinates (ρ ∘ x) (ρ t)))
  have hincl : (⊤ : IntermediateField E K) ≤ A.comap φ := by
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro y (hy | ⟨i, rfl⟩)
    · subst y; exact IntermediateField.subset_adjoin E _ ⟨Sum.inr true, rfl⟩
    · exact IntermediateField.subset_adjoin E _ ⟨Sum.inl i, rfl⟩
  obtain ⟨c, hc⟩ := Algebra.trace_surjective (ZMod p) κ 1
  obtain ⟨z, hz⟩ := exists_function_residue (K := K) p π hπ η hη c
  have hmem : ρ z ∈ A := hincl (show z ∈ (⊤ : IntermediateField E K) from trivial)
  obtain ⟨f, hf⟩ := exists_residue_polynomial (E := E) (ρ ∘ x) ht hmem η
  refine ⟨f, ?_⟩
  change Algebra.trace (ZMod p) κ (res (MvPolynomial.aeval (branchCoordinates (ρ ∘ x) (ρ t)) f * η)) = 1
  rw [hf, hz, hc]

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueApproximationMixed.lean
section

/-! # The nonzero test in the mixed chart algebra

Combine the two nonnegative time exponents of a polynomial in `x,t,t⁻¹` into
a single signed exponent. This expresses the residue-one test in the chart
algebra on which the ambient Cartier coefficient extractor acts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open MvPolynomial HahnSeries IsLocalRing

variable {ι E B : Type*} [Field E] [Field B]

/-- The two time-variable exponents enter the actual Laurent exponent with opposite signs. -/
def signedTimeExponent : ((ι ⊕ Bool) →₀ ℕ) →+ ((ι → ℕ) × ℤ) where
  toFun m := (fun i => m (.inl i), (m (.inr true) : ℤ) - m (.inr false))
  map_zero' := by simp; rfl
  map_add' m n := by ext i <;> simp; ring

/-- Send the two time indeterminates to the same parameter and its inverse. -/
noncomputable def toMixedTest : MvPolynomial (ι ⊕ Bool) E →+* Mixed ι E :=
  AddMonoidAlgebra.mapDomainRingHom E signedTimeExponent

/-- Evaluation after identifying the two time variables agrees with ordinary
polynomial evaluation at the selected tuple. -/
theorem eval_toMixedTest [Fintype ι] (φ : E →+* B) (x : ι → B) (t : Bˣ)
    (f : MvPolynomial (ι ⊕ Bool) E) : mixedEval φ x t (toMixedTest f) =
      eval₂ φ (Sum.elim x (fun b => if b then (t : B) else (t : B)⁻¹)) f := by
  classical
  have h : (mixedEval φ x t).comp toMixedTest =
      eval₂Hom φ (Sum.elim x (fun b => if b then (t : B) else (t : B)⁻¹)) := by
    apply ringHom_ext
    · intro c
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain signedTimeExponent (.single 0 c)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      simp [signedTimeExponent]
    · intro j
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain signedTimeExponent
        (.single (Finsupp.single j 1) 1)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      rcases j with (i | b)
      · simp [signedTimeExponent, Finsupp.single_apply, apply_ite]
      · cases b <;> simp [signedTimeExponent]
  exact DFunLike.congr_fun h f

variable {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Field K] [Algebra O K] [IsFractionRing O K] [Algebra E K]

attribute [local instance] branchPrimeAlgebra

/-- Section 10.2's actual mixed Laurent test, before the high Cartier power
compresses its support to the prescribed box. -/
theorem exists_trace_one_mixed [Fintype ι] (x : ι → K) (t : Kˣ)
    (hgen : IntermediateField.adjoin E (insert (t : K) (Set.range x)) = ⊤)
    (ht : 0 < (branchLaurentExpansion p π hπ K (t : K)).order)
    (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0) :
    let ρ := branchLaurentExpansion p π hπ K
    ∃ f : Mixed ι E, tracedRes p (mixedEval (ρ.comp (algebraMap E K))
      (ρ ∘ x) (Units.map ρ.toMonoidHom t) f * η) = 1 := by
  obtain ⟨f, hf⟩ := exists_trace_one_polynomial p π hπ x (t : K) hgen ht η hη
  exact ⟨toMixedTest f, by rw [eval_toMixedTest]; exact hf⟩

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueApproximationParameter.lean
section

/-! # Passing from `E(t)(x)` to the mixed residue test

The curve equations construct the root field over the fraction field of
`E[t]`. The mixed test uses the same field generated over `E` by `t` and the
root coordinates. This file verifies that passage and uses the actual
vanishing of `t` in the discrete valuation ring to produce the test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open IsLocalRing
open scoped Polynomial

variable {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Algebra E[X] K]
  [IsScalarTower E E[X] K] [Algebra (FractionRing E[X]) K] [IsScalarTower E[X] (FractionRing E[X]) K]

/-- Generators over the rational function field together with its parameter generate over `E`. -/
theorem parameter_adjoin_eq_top (x : ι → K)
    (hgen : IntermediateField.adjoin (FractionRing E[X]) (Set.range x) = ⊤) :
    IntermediateField.adjoin E (insert (algebraMap E[X] K Polynomial.X) (Set.range x)) = ⊤ := by
  let A := IntermediateField.adjoin E (insert (algebraMap E[X] K Polynomial.X) (Set.range x))
  have ht : algebraMap E[X] K Polynomial.X ∈ A := IntermediateField.subset_adjoin _ _ (by simp)
  have hpoly (g : E[X]) : algebraMap E[X] K g ∈ A := by
    induction g using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact A.add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact A.mul_mem (by rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]; exact A.algebraMap_mem a)
        (A.toSubring.pow_mem ht n)
  have hrat (w : FractionRing E[X]) : algebraMap _ K w ∈ A := by
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective E[X] w
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact A.div_mem (hpoly _) (hpoly _)
  let A' : IntermediateField (FractionRing E[X]) K := { A.toSubfield with algebraMap_mem' := hrat }
  have htop : ⊤ ≤ A' := by
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin E _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  exact top_unique fun z _ => htop (show z ∈ (⊤ : IntermediateField (FractionRing E[X]) K) from trivial)

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Algebra O K] [IsFractionRing O K]

attribute [local instance] branchPrimeAlgebra

/-- Trace-one mixed Laurent test for the parameter used by the actual algebraic root equations. -/
theorem parameter_trace_one_mixed [Fintype ι] (x : ι → K)
    (hgen : IntermediateField.adjoin (FractionRing E[X]) (Set.range x) = ⊤)
    (t : Kˣ) (ht : (t : K) = algebraMap E[X] K Polynomial.X)
    (u : O) (hu : algebraMap O K u = (t : K)) (hz : residue O u = 0)
    (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0) :
    let ρ := branchLaurentExpansion p π hπ K
    ∃ f : Mixed ι E, tracedRes p (mixedEval (ρ.comp (algebraMap E K)) (ρ ∘ x)
      (Units.map ρ.toMonoidHom t) f * η) = 1 := by
  apply exists_trace_one_mixed p π hπ x t _ _ η hη
  · rw [ht]; exact parameter_adjoin_eq_top x hgen
  · rw [← hu]
    exact branchLaurentExpansion_pos p π hπ K u (fun h => t.ne_zero (hu.symm.trans (h ▸ map_zero _))) hz

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingRate.lean
section

/-!
# Rate of the orthogonal-wire construction

Section 4 takes `m = ⌊c₁ log₂ n⌋` bits per wire and
`D = ⌊c₀ √m⌋` directions.  These estimates include both floor errors and
compare the resulting threshold (4.2) with the conclusion of the stretch lemma.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

/-- Width of a single antipodal wire at input length `n`. -/
noncomputable def width (c₁ : ℝ) (n : ℕ) : ℕ := ⌊c₁ * Real.logb 2 n⌋₊

/-- Number of orthogonal directions at the given wire width. -/
noncomputable def directions (c₀ : ℝ) (m : ℕ) : ℕ := ⌊c₀ * Real.sqrt m⌋₊

private theorem times_sqrt_sqrt {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    x * Real.sqrt (a * Real.sqrt x) = Real.sqrt a * x ^ (5 / 4 : ℝ) := by
  rw [Real.sqrt_mul ha, Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx]
  rw [show (5 / 4 : ℝ) = 1 + (1 / 2) * (1 / 2) by norm_num]
  rcases eq_or_lt_of_le hx with rfl | h
  · norm_num
  · rw [Real.rpow_add h, Real.rpow_one]
    ring

private theorem nat_floor_ge_half {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith

/-- Both floors cost at most a factor of two eventually. The implied constants
in `m √D = Θ((log₂ n)^(5/4))` depend only on the two numerical parameters. -/
theorem width_sqrt_directions {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop,
      Real.sqrt (c₀ / 2) * (c₁ / 2) ^ (5 / 4 : ℝ) * (Real.logb 2 n) ^ (5 / 4 : ℝ) ≤
        width c₁ n * Real.sqrt (directions c₀ (width c₁ n)) ∧
      width c₁ n * Real.sqrt (directions c₀ (width c₁ n)) ≤
        Real.sqrt c₀ * c₁ ^ (5 / 4 : ℝ) * (Real.logb 2 n) ^ (5 / 4 : ℝ) := by
  have hl : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hwidth := hl.const_mul_atTop h₁
  filter_upwards [hwidth.eventually_ge_atTop (max 2 (2 * (2 / c₀) ^ 2)),
    hl.eventually_ge_atTop 0] with n hn hx
  let x := Real.logb 2 n
  let m : ℝ := width c₁ n
  have hm : c₁ * x / 2 ≤ m := nat_floor_ge_half ((le_max_left ..).trans hn)
  have hm' : m ≤ c₁ * x := Nat.floor_le (mul_nonneg h₁.le hx)
  have hbig : (2 / c₀) ^ 2 ≤ m := by
    have h := (le_max_right ..).trans hn
    linarith
  have hD : 2 ≤ c₀ * Real.sqrt m := by
    have h := Real.sqrt_le_sqrt hbig
    rw [Real.sqrt_sq (by positivity : 0 ≤ 2 / c₀)] at h
    simpa [mul_comm] using (div_le_iff₀ h₀).mp h
  have hDlo : c₀ / 2 * Real.sqrt m ≤ (directions c₀ (width c₁ n) : ℝ) := by
    simpa [directions, m, div_mul_eq_mul_div] using nat_floor_ge_half hD
  have hDhi : (directions c₀ (width c₁ n) : ℝ) ≤ c₀ * Real.sqrt m :=
    Nat.floor_le (mul_nonneg h₀.le (Real.sqrt_nonneg _))
  have hmlo : (c₁ / 2) * x ≤ m := by linarith
  have hmnn : 0 ≤ m := Nat.cast_nonneg _
  constructor
  · calc
      _ = Real.sqrt (c₀ / 2) * ((c₁ / 2) * x) ^ (5 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ c₁ / 2) hx]; ring
      _ ≤ Real.sqrt (c₀ / 2) * m ^ (5 / 4 : ℝ) := by gcongr
      _ = m * Real.sqrt ((c₀ / 2) * Real.sqrt m) := (times_sqrt_sqrt (by positivity) hmnn).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDlo) hmnn
  · calc
      _ ≤ m * Real.sqrt (c₀ * Real.sqrt m) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDhi) hmnn
      _ = Real.sqrt c₀ * m ^ (5 / 4 : ℝ) := times_sqrt_sqrt h₀.le hmnn
      _ ≤ Real.sqrt c₀ * (c₁ * x) ^ (5 / 4 : ℝ) := by gcongr
      _ = _ := by rw [Real.mul_rpow h₁.le hx]; ring

/-- A positive stretched-exponential exponent eventually dominates every
fixed multiple of the exponent in (4.2), even when the stretch depends on
the characteristic or the selected identity. -/
theorem log_rate_lt_power {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a * (Real.logb 2 n) ^ (5 / 4 : ℝ) < (n : ℝ) ^ ε := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := (max a 0 + 1) / (Real.log 2) ^ (5 / 4 : ℝ)
  have hC : 0 < C := div_pos (by positivity) (Real.rpow_pos_of_pos h₂ _)
  have hO := ((isLittleO_log_rpow_rpow_atTop (5 / 4 : ℝ) hε).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < 1 / (2 * C) by positivity)
  filter_upwards [hO, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hlog := Real.log_nonneg h1
  change ‖Real.log n ^ (5 / 4 : ℝ)‖ ≤ (1 / (2 * C)) * ‖(n : ℝ) ^ ε‖ at hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hn
  have h := mul_le_mul_of_nonneg_left hn hC.le
  have hh : C * (1 / (2 * C)) = 1 / 2 := by field_simp
  rw [← mul_assoc, hh] at h
  have hnpos := Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) ε
  calc
    _ ≤ (max a 0 + 1) * (Real.logb 2 n) ^ (5 / 4 : ℝ) := by
      exact mul_le_mul_of_nonneg_right ((le_max_left a 0).trans (le_add_of_nonneg_right zero_le_one))
        (Real.rpow_nonneg (Real.logb_nonneg (by norm_num) h1) _)
    _ = C * Real.log n ^ (5 / 4 : ℝ) := by
      rw [Real.logb, Real.div_rpow hlog h₂.le]; dsimp [C]; ring
    _ < _ := by linarith

/-- A single exceptional large length that yields a stretch estimate rules
out infinitely many exceptional lengths. This is the quantifier step on page 14. -/
theorem eventually_large_of_stretch {s : ℕ → ℝ} {a : ℝ}
    (stretch : (∃ᶠ n : ℕ in atTop, s n < 2 ^ (a * (Real.logb 2 n) ^ (5 / 4 : ℝ))) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ s n) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (a * (Real.logb 2 n) ^ (5 / 4 : ℝ)) ≤ s n := by
  by_contra h
  have hbad : ∃ᶠ n : ℕ in atTop, s n < 2 ^ (a * (Real.logb 2 n) ^ (5 / 4 : ℝ)) := by
    simpa only [Filter.Frequently, not_lt] using h
  obtain ⟨ε, hε, hstretch⟩ := stretch hbad
  apply h
  filter_upwards [hstretch, log_rate_lt_power hε a] with n hs hn
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hn.le).trans hs

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingSplitRate.lean
section

/-!
# Size of a balanced cut after homogeneous projection

The first homogeneous extraction in §4.3 uses at most `2 (n+1)² s` gates. Selecting
the set-multilinear coefficients gives cut width at most `ℓ(ℓq+2(n+1)²s+1)`. The
polynomial overhead is absorbed in the difference between the exponents in (4.2) and
(4.3). Reserving one input position for each of the `ℓq` one-hot bits ensures that
both `ℓ` and `q` are at most `n` when they are positive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

/-- Explicit number of labels sufficient for one rank wire after taking degree `n`
and projecting to a form with `ℓ` parties and `q` alternatives per party. -/
def splitWidth (n ℓ q s : ℕ) : ℕ := ℓ * (ℓ * q + 2 * (n+1)^2 * s + 1)

private theorem splitWidth_le {n ℓ q s : ℕ} {B : ℝ} (hn : 4 ≤ n) (hℓ : ℓ ≤ n) (hq : q ≤ n)
    (hs : s ≤ B) (hB : 1 ≤ B) : (splitWidth n ℓ q s : ℝ) ≤ (n : ℝ)^5 * B := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ' : (ℓ : ℝ) ≤ n := by exact_mod_cast hℓ
  have hq' : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hsq : ((n : ℝ)+1)^2 ≤ ((n : ℝ)*2)^2 := by gcongr; linarith
  have hsmall : 1 ≤ (n : ℝ)^2 * B := one_le_mul_of_one_le_of_one_le (by nlinarith) hB
  have hwidth : (ℓ : ℝ) * q ≤ (n : ℝ)^2 * B :=
    (mul_le_mul hℓ' hq' (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      (by rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg _) hB)
  have hcomponent : 2 * ((n : ℝ)+1)^2 * s ≤ 8 * (n : ℝ)^2 * B := by
    calc
      _ ≤ 2 * ((n : ℝ)*2)^2 * B := by gcongr
      _ = _ := by ring
  rw [splitWidth]
  push_cast
  calc
    _ ≤ (n : ℝ) * (10 * ((n : ℝ)^2 * B)) := by
      apply mul_le_mul hℓ' _ (by positivity) (Nat.cast_nonneg _)
      linarith
    _ ≤ (n : ℝ) * ((n : ℝ)^2 * ((n : ℝ)^2 * B)) := by
      gcongr
      nlinarith
    _ = _ := by ring

private theorem log_overhead {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop, 500 * Real.logb 2 n ≤
      width c₁ n * Real.sqrt (directions c₀ (width c₁ n)) := by
  let A := Real.sqrt (c₀ / 2) * (c₁ / 2) ^ (5 / 4 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hl : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp hl
  filter_upwards [width_sqrt_directions h₀ h₁, hl.eventually_gt_atTop 0,
    hpow.eventually_ge_atTop (500 / A)] with n hw hlpos hp
  let x := Real.logb 2 n
  have hfactor : 500 ≤ A * x ^ (1/4 : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hA).mp hp
  calc
    500 * x ≤ (A * x ^ (1/4 : ℝ)) * x := mul_le_mul_of_nonneg_right hfactor hlpos.le
    _ = A * x ^ (5/4 : ℝ) := by
      rw [show (5/4 : ℝ) = 1/4 + 1 by norm_num, Real.rpow_add hlpos, Real.rpow_one, mul_assoc]
    _ ≤ _ := hw.1

/-- With `c₂ = 1/100` in (4.2), the common rank width is bounded by
`2 ^ (0.02 m √D)` for all sufficiently large lengths, simultaneously for every side. -/
theorem eventually_splitWidth_le {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ q s : ℕ, ℓ ≤ n → q ≤ n →
      let W := (width c₁ n : ℝ) * Real.sqrt (directions c₀ (width c₁ n))
      (s : ℝ) ≤ (2 : ℝ) ^ (W/100) → (splitWidth n ℓ q s : ℝ) ≤ (2 : ℝ) ^ (W/50) := by
  filter_upwards [log_overhead h₀ h₁, eventually_ge_atTop (4 : ℕ)] with n hlog hn
  intro ℓ q s hℓ hq W hs
  have hB : (1 : ℝ) ≤ 2 ^ (W/100) := Real.one_le_rpow (by norm_num) (by dsimp [W]; positivity)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : (n : ℝ)^5 = (2 : ℝ)^(5 * Real.logb 2 n) := by
    rw [mul_comm (5 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hpos]
    norm_num
  calc
    _ ≤ (n : ℝ)^5 * 2 ^ (W/100) := splitWidth_le hn hℓ hq hs hB
    _ ≤ (2 : ℝ)^(W/100) * 2 ^ (W/100) := by
      rw [hx]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp [W]
      linarith only [hlog]
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

end Crossing

end BorderVNP
end Computability
end OAI

end

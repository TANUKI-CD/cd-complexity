-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ResidueCoefficientField
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Ideal.Height
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import Mathlib.RingTheory.Polynomial.Ideal
import OAI.Computability.BorderVNP.CubeCableChoice
import OAI.Computability.BorderVNP.ModelExtension
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import OAI.Computability.BorderVNP.ParseBatchBitSum
import Mathlib.Tactic.Ring
import OAI.Computability.BorderVNP.GeneratorNormalization
import OAI.Computability.VPVNP.LinearNormalizationDirection

-- OAI/Computability/BorderVNP/ResidueUniformizer.lean
section

/-! # The uniformizer expansion of a complete branch

Evaluating a power series modulo each power of the maximal ideal only reads
a finite truncation. The compatible evaluations assemble in the complete
ring. Successively subtracting the lift of each residue and dividing by the
uniformizer proves that every element has such an expansion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped PowerSeries

variable {R k : Type*} [CommRing R] [CommRing k]
  (I : Ideal R) (σ : k →+* R) (s : R)

private theorem eval_congr (hs : s ∈ I) {n : ℕ} {a b : Polynomial k}
    (h : ∀ i < n, a.coeff i = b.coeff i) :
    Ideal.Quotient.mk (I ^ n) (a.eval₂ σ s) = Ideal.Quotient.mk (I ^ n) (b.eval₂ σ s) := by
  obtain ⟨c, hc⟩ : (Polynomial.X : Polynomial k) ^ n ∣ a - b :=
    Polynomial.X_pow_dvd_iff.mpr fun i hi => by rw [Polynomial.coeff_sub, h i hi, sub_self]
  apply Ideal.Quotient.eq.mpr
  rw [← Polynomial.eval₂_sub, hc, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  exact (I ^ n).mul_mem_right _ (Ideal.pow_mem_pow hs n)

private noncomputable def residueTrunc (hs : s ∈ I) (n : ℕ) : k⟦X⟧ →+* R ⧸ I ^ n where
  toFun f := Ideal.Quotient.mk (I ^ n) ((PowerSeries.trunc n f).eval₂ σ s)
  map_zero' := by simp
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk _), ← Polynomial.eval₂_one σ s]
    apply eval_congr I σ s hs
    intro i hi
    simp [PowerSeries.coeff_trunc, hi, PowerSeries.coeff_one, Polynomial.coeff_one]
  map_add' f g := by simp
  map_mul' f g := by
    rw [← map_mul, ← Polynomial.eval₂_mul]
    apply eval_congr I σ s hs
    intro i hi
    rw [PowerSeries.coeff_trunc, ite_eq_left hi]
    simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hi

private theorem compatibleTrunc (hs : s ∈ I) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow I hmn).comp (residueTrunc I σ s hs n) =
      residueTrunc I σ s hs m := by
  ext f
  change Ideal.Quotient.mk (I ^ m) ((PowerSeries.trunc n f).eval₂ σ s) = _
  apply eval_congr I σ s hs
  intro i hi
  simp [PowerSeries.coeff_trunc, hi, hi.trans_le hmn]

/-- Evaluate a series by evaluating its compatible truncations in the adically complete ring. -/
noncomputable def uniformizerEval [IsAdicComplete I R] (hs : s ∈ I) : k⟦X⟧ →+* R :=
  IsAdicComplete.liftRingHom I (residueTrunc I σ s hs) (compatibleTrunc I σ s hs)

/-- Reduction modulo a power of the uniformizer reads the corresponding finite polynomial. -/
theorem uniformizerEval_mod [IsAdicComplete I R] (hs : s ∈ I) (n : ℕ) (f : k⟦X⟧) :
    Ideal.Quotient.mk (I ^ n) (uniformizerEval I σ s hs f) =
      Ideal.Quotient.mk (I ^ n) ((f.trunc n).eval₂ σ s) :=
  IsAdicComplete.mk_liftRingHom I _ _ n f

/-- Uniformizer evaluation extends ordinary evaluation of polynomials. -/
theorem uniformizerEval_polynomial [IsAdicComplete I R] (hs : s ∈ I) (f : Polynomial k) :
    uniformizerEval I σ s hs (f : k⟦X⟧) = f.eval₂ σ s := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  have h : Ideal.Quotient.mk (I ^ n) (uniformizerEval I σ s hs (f : k⟦X⟧)) =
      Ideal.Quotient.mk (I ^ n) (f.eval₂ σ s) := by
    rw [uniformizerEval_mod]
    apply eval_congr I σ s hs
    intro i hi
    simp [PowerSeries.coeff_trunc, hi]
  simpa using! h

/-- The series variable evaluates to the prescribed uniformizer. -/
theorem uniformizerEval_X [IsAdicComplete I R] (hs : s ∈ I) :
    uniformizerEval I σ s hs PowerSeries.X = s := by
  simpa using uniformizerEval_polynomial I σ s hs (Polynomial.X : Polynomial k)

section CoefficientField

variable (rep : (R ⧸ I) →+* R) (hrep : ∀ a, Ideal.Quotient.mk I (rep a) = a)

include hrep

private theorem existsTail (hsI : I = Ideal.span {s}) (x : R) :
    ∃ y, x = rep (Ideal.Quotient.mk I x) + s * y := by
  have hx : x - rep (Ideal.Quotient.mk I x) ∈ I := Ideal.Quotient.eq.mp (hrep _).symm
  have hd : s ∣ x - rep (Ideal.Quotient.mk I x) :=
    Ideal.mem_span_singleton.mp (Eq.mp (congrArg (fun J : Ideal R => _ ∈ J) hsI) hx)
  obtain ⟨y, hy⟩ := hd
  exact ⟨y, by rw [← hy]; abel⟩

private noncomputable def tail (hsI : I = Ideal.span {s}) (x : R) : R :=
  (existsTail I s rep hrep hsI x).choose

private theorem tail_step (hsI : I = Ideal.span {s}) (x : R) :
    x = rep (Ideal.Quotient.mk I x) + s * tail I s rep hrep hsI x :=
  (existsTail I s rep hrep hsI x).choose_spec

/-- Reading a residue and dividing the remainder by the uniformizer yields every coefficient. -/
theorem uniformizerEval_surjective [IsAdicComplete I R] (hs : s ∈ I)
    (hsI : I = Ideal.span {s}) : Function.Surjective (uniformizerEval I rep s hs) := by
  intro x
  let peel := tail I s rep hrep hsI
  let f : (R ⧸ I)⟦X⟧ := PowerSeries.mk fun i => Ideal.Quotient.mk I (peel^[i] x)
  have expand (n : ℕ) : x = (f.trunc n).eval₂ rep s + s ^ n * peel^[n] x := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        x = (f.trunc n).eval₂ rep s + s ^ n * peel^[n] x := ih
        _ = (f.trunc n).eval₂ rep s + s ^ n *
              (rep (Ideal.Quotient.mk I (peel^[n] x)) + s * peel (peel^[n] x)) :=
          congrArg (fun z => (f.trunc n).eval₂ rep s + s ^ n * z) (tail_step I s rep hrep hsI _)
        _ = _ := by simp [PowerSeries.trunc_succ, f, Function.iterate_succ_apply', pow_succ]; ring
  refine ⟨f, (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_⟩
  have h : Ideal.Quotient.mk (I ^ n) (uniformizerEval I rep s hs f) = Ideal.Quotient.mk (I ^ n) x := by
    rw [uniformizerEval_mod]
    apply Ideal.Quotient.eq.mpr
    have hx : (f.trunc n).eval₂ rep s - x = -(s ^ n * peel^[n] x) := by
      linear_combination -(expand n)
    rw [hx]
    exact (I ^ n).neg_mem ((I ^ n).mul_mem_right _ (Ideal.pow_mem_pow hs n))
  simpa using! h

/-- In a domain with nonzero uniformizer, the first nonzero coefficient survives evaluation. -/
theorem uniformizerEval_injective [IsAdicComplete I R] [IsDomain R] (hs : s ∈ I)
    (hs0 : s ≠ 0) : Function.Injective (uniformizerEval I rep s hs) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra h
  have hx := congrArg (uniformizerEval I rep s hs) (PowerSeries.X_pow_order_mul_divXPowOrder (f := f))
  rw [map_mul, map_pow, uniformizerEval_X, hf] at hx
  have hz := (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hs0)
  have h0 := uniformizerEval_mod I rep s hs 1 (PowerSeries.divXPowOrder f)
  simp only [hz, map_zero, PowerSeries.trunc_one_left, Polynomial.eval₂_C] at h0
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp h0.symm
  rw [pow_one] at hm
  have hr := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [hrep] at hr
  apply h
  apply PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hr

/-- A complete equal-characteristic ring with principal maximal ideal has the
power series presentation used for the completed branch. -/
noncomputable def uniformizerSeriesEquiv [IsAdicComplete I R] [IsDomain R] (hs : s ∈ I)
    (hs0 : s ≠ 0) (hsI : I = Ideal.span {s}) : (R ⧸ I)⟦X⟧ ≃+* R :=
  RingEquiv.ofBijective (uniformizerEval I rep s hs)
    ⟨uniformizerEval_injective I s rep hrep hs hs0, uniformizerEval_surjective I s rep hrep hs hsI⟩

end CoefficientField

section Branch

open IsLocalRing

variable [IsDomain R] [IsDiscreteValuationRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
  [CharP (ResidueField R) p] [Fintype (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

/-- A choice of uniformizer identifies the complete valuation ring of the
branch with power series over its residue field. -/
noncomputable def completedBranchSeries (π : R) (hπ : Irreducible π) :
    (ResidueField R)⟦X⟧ ≃+* R := by
  letI : CharP (R ⧸ maximalIdeal R) p := inferInstanceAs (CharP (ResidueField R) p)
  letI : PerfectRing (R ⧸ maximalIdeal R) p := inferInstanceAs (PerfectRing (ResidueField R) p)
  exact uniformizerSeriesEquiv (maximalIdeal R) π (coefficientSection (maximalIdeal R) p)
    (reduction_coefficientSection (maximalIdeal R) p) hπ.not_isUnit hπ.ne_zero hπ.maximalIdeal_eq

/-- The fraction field of the completed branch is the Laurent series field κ((s)). -/
noncomputable def completedBranchLaurent (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]
    (π : R) (hπ : Irreducible π) : LaurentSeries (ResidueField R) ≃+* L :=
  IsFractionRing.ringEquivOfRingEquiv (completedBranchSeries p π hπ)

/-- The Laurent variable corresponds to the selected uniformizer. -/
theorem completedBranchLaurent_uniformizer (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]
    (π : R) (hπ : Irreducible π) :
    completedBranchLaurent p L π hπ (algebraMap _ _ (PowerSeries.X : (ResidueField R)⟦X⟧)) =
      algebraMap R L π := by
  change IsFractionRing.ringEquivOfRingEquiv _ _ = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  apply congrArg (algebraMap R L)
  exact uniformizerEval_X (maximalIdeal R) _ _ _

end Branch

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueCompletion.lean
section

/-! # Laurent expansion of functions on a discrete branch

Given the discrete valuation ring of a branch, pass to its actual adic completion.
The residue field is preserved by completion. Its coefficient section and the
uniformizer expansion identify the completed ring with power series. This yields
an embedding of the original function field in Laurent series over the original
residue field, taking every regular function to a series with the given residue.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped PowerSeries
open IsLocalRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Completion in powers of the maximal ideal of the branch. -/
abbrev BranchCompletion (O : Type*) [CommRing O] [IsLocalRing O] :=
  AdicCompletion (maximalIdeal O) O

/-- Embedding the branch valuation ring in its completion is injective. -/
theorem toBranchCompletion_injective : Function.Injective (algebraMap O (BranchCompletion O)) := by
  have := IsHausdorff.of_isDomain (maximalIdeal O) (maximalIdeal.isMaximal O).ne_top
  exact AdicCompletion.of_injective _ _

private theorem trunc_residue {R k : Type*} [CommRing R] [CommRing k] (I : Ideal R)
    [IsAdicComplete I R] (rep : k →+* R) (s : R) (hs : s ∈ I) (f : k⟦X⟧) :
    Ideal.Quotient.mk I (uniformizerEval I rep s hs f) =
      Ideal.Quotient.mk I (rep (PowerSeries.coeff 0 f)) := by
  have h := uniformizerEval_mod I rep s hs 1 f
  simp only [PowerSeries.trunc_one_left, Polynomial.eval₂_C] at h
  have hm := Ideal.Quotient.eq.mp h
  rw [pow_one] at hm
  exact Ideal.Quotient.eq.mpr hm

variable (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p]
  [Finite (ResidueField O)] (π : O) (hπ : Irreducible π)

include p hπ

/-- Completion preserves the residue field and sends the series variable to the uniformizer. -/
theorem exists_completionSeries :
    ∃ e : (ResidueField O)⟦X⟧ ≃+* BranchCompletion O,
      e PowerSeries.X = algebraMap O _ π ∧
      ∀ f, residue (BranchCompletion O) (e f) =
        ResidueField.map (algebraMap O _) (PowerSeries.coeff 0 f) := by
  let A := BranchCompletion O
  let I := maximalIdeal A
  let emb := algebraMap O A
  let r : ResidueField O ≃+* ResidueField A :=
    RingEquiv.ofBijective (ResidueField.map emb) (AdicCompletion.residueField_map_bijective O)
  let : CharP A p := charP_of_injective_ringHom (f := emb) toBranchCompletion_injective p
  let : CharP (ResidueField A) p := charP_of_injective_ringHom r.injective p
  let : Finite (ResidueField A) := Finite.of_surjective r r.surjective
  let : CharP (A ⧸ I) p := inferInstanceAs (CharP (ResidueField A) p)
  let : PerfectRing (A ⧸ I) p := inferInstanceAs (PerfectRing (ResidueField A) p)
  let rep := coefficientSection I p
  have hr := reduction_coefficientSection I p
  have gen : I = Ideal.span {emb π} := by
    calc
      I = (maximalIdeal O).map emb := AdicCompletion.maximalIdeal_eq_map
      _ = (Ideal.span {π}).map emb := congrArg (Ideal.map emb) hπ.maximalIdeal_eq
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  have hs : emb π ∈ I := gen ▸ Ideal.mem_span_singleton_self _
  let F := uniformizerEval I rep (emb π) hs
  have inj : Function.Injective F := by
    let := Ideal.Quotient.field I
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra h
    have he := congrArg F (PowerSeries.X_pow_order_mul_divXPowOrder (f := f))
    have hX : F PowerSeries.X = emb π := uniformizerEval_X _ _ _ _
    rw [map_mul, map_pow, hX, hf] at he
    have hzero := ((PowerSeries.isUnit_divided_by_X_pow_order h).map F).mul_left_eq_zero.mp he
    rw [← map_pow, ← map_zero emb] at hzero
    exact pow_ne_zero _ hπ.ne_zero (toBranchCompletion_injective hzero)
  let e := RingEquiv.ofBijective F ⟨inj, uniformizerEval_surjective I _ rep hr hs gen⟩
  let ρ := RingEquiv.ofBijective (PowerSeries.map r.toRingHom)
    ⟨PowerSeries.map_injective _ r.injective, PowerSeries.map_surjective _ r.surjective⟩
  refine ⟨ρ.trans e, ?_, ?_⟩
  · change F (PowerSeries.map r.toRingHom PowerSeries.X) = emb π
    rw [PowerSeries.map_X]
    exact uniformizerEval_X _ _ _ _
  · intro f
    change Ideal.Quotient.mk I (F (PowerSeries.map r.toRingHom f)) = r (PowerSeries.coeff 0 f)
    exact (trunc_residue I rep _ hs _).trans (hr _)

/-- Power-series presentation of the actual completion of the valuation ring. -/
noncomputable def completionSeries : (ResidueField O)⟦X⟧ ≃+* BranchCompletion O :=
  (exists_completionSeries p π hπ).choose

/-- Taylor expansion of a regular element, obtained from its image in the completion. -/
noncomputable def branchExpansion : O →+* (ResidueField O)⟦X⟧ :=
  (completionSeries p π hπ).symm.toRingHom.comp (algebraMap O _)

/-- No regular function disappears in its expansion. -/
theorem branchExpansion_injective : Function.Injective (branchExpansion p π hπ) :=
  (completionSeries p π hπ).symm.injective.comp toBranchCompletion_injective

/-- The constant term of a regular function's expansion is its residue. -/
theorem coeff_zero_branchExpansion (x : O) :
    PowerSeries.coeff 0 (branchExpansion p π hπ x) = residue O x := by
  apply (ResidueField.map (algebraMap O (BranchCompletion O))).injective
  rw [← (exists_completionSeries p π hπ).choose_spec.2, ResidueField.map_residue]
  change residue _ ((completionSeries p π hπ) ((completionSeries p π hπ).symm _)) = _
  rw [RingEquiv.apply_symm_apply]

/-- The chosen uniformizer expands as the series variable. -/
theorem branchExpansion_uniformizer : branchExpansion p π hπ π = PowerSeries.X :=
  (completionSeries p π hπ).injective <|
    ((completionSeries p π hπ).apply_symm_apply _).trans (exists_completionSeries p π hπ).choose_spec.1.symm

/-- Laurent expansion of an arbitrary rational function on the branch. -/
noncomputable def branchLaurentExpansion (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] :
    K →+* LaurentSeries (ResidueField O) := IsFractionRing.map (branchExpansion_injective p π hπ)

/-- On the valuation ring the Laurent expansion agrees with its power-series expansion. -/
theorem branchLaurentExpansion_regular (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    (x : O) : branchLaurentExpansion p π hπ K (algebraMap O K x) =
      algebraMap _ _ (branchExpansion p π hπ x) :=
  IsLocalization.map_eq (M := nonZeroDivisors O) (T := nonZeroDivisors (ResidueField O)⟦X⟧)
    (g := branchExpansion p π hπ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (branchExpansion_injective p π hπ)) x

/-- The original function-field uniformizer expands as the monomial `s`. -/
theorem branchLaurentExpansion_uniformizer (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] :
    branchLaurentExpansion p π hπ K (algebraMap O K π) = HahnSeries.single (1 : ℤ) 1 := by
  rw [branchLaurentExpansion_regular, branchExpansion_uniformizer]
  exact HahnSeries.ofPowerSeries_X

/-- A nonzero function vanishing at the point has strictly positive order
in the Laurent expansion at the chosen uniformizer. -/
theorem branchLaurentExpansion_pos (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    (r : O) (hr : r ≠ 0) (hz : residue O r = 0) :
    0 < (branchLaurentExpansion p π hπ K (algebraMap O K r)).order := by
  let f := branchExpansion p π hπ r
  have hzero : PowerSeries.coeff 0 f = 0 := (coeff_zero_branchExpansion p π hπ r).trans hz
  have hf : f ≠ 0 := (map_ne_zero_iff _ (branchExpansion_injective p π hπ)).mpr hr
  rw [branchLaurentExpansion_regular]
  change 0 < (HahnSeries.ofPowerSeries ℤ _ f).order
  let y := HahnSeries.ofPowerSeries ℤ _ f
  have hy : y ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hf
  by_contra! hn
  have hcoeff : y.coeff y.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hy
  rcases lt_or_eq_of_le hn with hlt | heq
  · exact hcoeff ((PowerSeries.coeff_coe f y.order).trans (ite_eq_left hlt))
  · rw [heq] at hcoeff
    exact hcoeff ((LaurentSeries.coeff_coe_powerSeries f 0).trans hzero)

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchJacobian.lean
section

/-!
# The separable deformation in Proposition 9.2

The slice equations are deformed by adding `t (zᵢ - vᵢ)`. Over the function field of the
parameter chart this adds a scalar matrix to the Jacobian, so its determinant is monic
in the independent variable `t`, including in positive characteristic. On the chart
where the denominator is nonzero, clearing it preserves nonsingularity at a common zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Matrix of the parameter partial derivatives of a square system evaluated at a point. -/
noncomputable def jacobianAt (f : ι → MvPolynomial ι K) (z : ι → K) : Matrix ι ι K :=
  Matrix.of fun i j => eval z (pderiv j (f i))

/-- The deformed polynomial equations in (9.1) at parameter value `t`. -/
noncomputable def deformed (f : ι → MvPolynomial ι K) (v : ι → K) (t : K) :
    ι → MvPolynomial ι K :=
  fun i => f i + C t * (X i - C (v i))

/-- The deformation adds `tI` to the Jacobian of the undeformed slices. -/
theorem jacobianAt_deformed (f : ι → MvPolynomial ι K) (v z : ι → K) (t : K) :
    jacobianAt (deformed f v t) z = Matrix.scalar ι t + jacobianAt f z := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [jacobianAt, deformed, Matrix.scalar, add_comm]
  · simp [jacobianAt, deformed, Matrix.scalar, hij]

/-- The determinant of the Jacobian pencil `tI + A` is a monic polynomial of degree
the number of parameters. This applies directly with `K` the function field and `A`
the matrix of the rational-chart derivatives. -/
theorem determinant_pencil (A : Matrix ι ι K) :
    ∃ p : Polynomial K, p.Monic ∧ p.natDegree = Fintype.card ι ∧
      ∀ t, p.eval t = (Matrix.scalar ι t + A).det := by
  refine ⟨(-A).charpoly, Matrix.charpoly_monic _, Matrix.charpoly_natDegree_eq_dim _, ?_⟩
  intro t
  rw [Matrix.eval_charpoly, sub_neg_eq_add]

/-- In the generic deformation the polynomial determinant itself is nonzero.
No separability hypothesis on the original slices is required. -/
theorem determinant_generic_ne_zero (A : Matrix ι ι K) :
    (Matrix.scalar ι (Polynomial.X : Polynomial K) +
      (Polynomial.C : K →+* Polynomial K).mapMatrix A).det ≠ 0 := by
  convert (-A).charpoly_monic.ne_zero using 1
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.map_neg Polynomial.C (map_neg Polynomial.C) A]

omit [Fintype ι] [DecidableEq ι] in
/-- Multiplication by a common chart denominator scales each Jacobian row by its
value at a common zero. -/
theorem jacobianAt_cleared (f : ι → MvPolynomial ι K) (den : MvPolynomial ι K)
    (z : ι → K) (hz : ∀ i, eval z (f i) = 0) :
    jacobianAt (fun i => den * f i) z = eval z den • jacobianAt f z := by
  ext i j
  simp [jacobianAt, hz]

/-- At a common zero in the chart, clearing the denominator preserves invertibility
of the Jacobian in both directions. -/
theorem determinant_cleared_ne_zero_iff (f : ι → MvPolynomial ι K) (den : MvPolynomial ι K)
    (z : ι → K) (hz : ∀ i, eval z (f i) = 0) (hd : eval z den ≠ 0) :
    (jacobianAt (fun i => den * f i) z).det ≠ 0 ↔ (jacobianAt f z).det ≠ 0 := by
  rw [jacobianAt_cleared f den z hz, Matrix.det_smul, mul_ne_zero_iff]
  simp [hd]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchJacobianDegree.lean
section

/-! # Clearing the Jacobian determinant on a rational chart

On the finite-parameter locus of Proposition 9.2 write every slice as `numᵢ / den`.
Clearing the derivative matrix gives a polynomial exceptional equation of degree
at most `2 h d` when the numerators and denominator have degree at most `d`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K L ι σ : Type*} [Field K] [Field L] [Algebra K L]

/-- Partial differentiation does not increase total degree in any characteristic. -/
theorem pderiv_degree (i : σ) (p : MvPolynomial σ K) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le ..).trans ((Finsupp.degree_mono ?_).trans (le_totalDegree ha))
  exact tsub_le_self

variable [Fintype ι] [DecidableEq ι]

/-- Polynomial numerator of the deformed derivative matrix before taking its determinant. -/
noncomputable def jacobianNumerator (t : K) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) : Matrix ι ι (MvPolynomial ι K) :=
  Matrix.scalar ι (C t * den^2) + Matrix.of fun i j => den * pderiv j (num i) - num i * pderiv j den

/-- The quotient-rule derivative matrix evaluated at the chart coordinates. -/
noncomputable def rationalJacobianAt (z : ι → L) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) : Matrix ι ι L :=
  Matrix.of fun i j => (aeval z den * aeval z (pderiv j (num i)) -
      aeval z (num i) * aeval z (pderiv j den)) / (aeval z den)^2

omit [Fintype ι] in
private theorem coordinate_derivative (z : ι → L) (D : Derivation K L L) (j : ι)
    (hD : ∀ i, D (z i) = if i = j then 1 else 0) (p : MvPolynomial ι K) :
    D (aeval z p) = aeval z (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    by_cases hi : i = j
    · subst i
      simp [D.leibniz, hp, hD, smul_eq_mul, mul_comm, add_comm]
    · simp [pderiv_X_of_ne hi, D.leibniz, hp, hD, hi, smul_eq_mul, mul_comm]

omit [Fintype ι] in
/-- The displayed quotient-rule matrix gives the actual coordinate derivations, for
every extension carrying these derivations, including in positive characteristic. -/
theorem derivation_rationalJacobianAt (z : ι → L) (D : Derivation K L L) (j : ι)
    (hD : ∀ i, D (z i) = if i = j then 1 else 0) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) (i : ι) :
    D (aeval z (num i) / aeval z den) = rationalJacobianAt z den num i j := by
  rw [D.leibniz_div]
  simp only [smul_eq_mul, coordinate_derivative z D j hD, rationalJacobianAt,
    Matrix.of_apply, div_eq_mul_inv, inv_pow]
  ring

/-- Polynomial total degree of the cleared exceptional determinant in the chart variables. -/
theorem jacobianNumerator_det_degree (t : K) (den : MvPolynomial ι K) (num : ι → MvPolynomial ι K)
    {d : ℕ} (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d) :
    (jacobianNumerator t den num).det.totalDegree ≤ Fintype.card ι * (2*d) := by
  have hdd (j) : (pderiv j den).totalDegree ≤ d := (pderiv_degree j _).trans hd
  have hnd (i j) : (pderiv j (num i)).totalDegree ≤ d := (pderiv_degree j _).trans (hn i)
  have hentry (i j : ι) : (jacobianNumerator t den num i j).totalDegree ≤ 2*d := by
    apply (totalDegree_add ..).trans
    apply max_le
    · by_cases h : i = j
      · subst j
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
        apply (totalDegree_mul ..).trans
        rw [totalDegree_C, zero_add]
        exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hd)
      · simp [Matrix.scalar, h]
    · apply (totalDegree_sub ..).trans
      rw [two_mul]
      exact max_le ((totalDegree_mul ..).trans (Nat.add_le_add hd (hnd i j)))
        ((totalDegree_mul ..).trans (Nat.add_le_add (hn i) (hdd j)))
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_smul_le ..).trans
  refine (totalDegree_finsetProd ..).trans ?_
  exact (Finset.sum_le_sum (fun i _ => hentry (π i) i)).trans_eq (by simp)

/-- Evaluation of the cleared determinant agrees with the deformed rational Jacobian
up to the stated nonzero denominator power on the finite-parameter locus. -/
theorem aeval_jacobianNumerator_det (z : ι → L) (t : K) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) (hd : aeval z den ≠ 0) :
    aeval z (jacobianNumerator t den num).det =
      (aeval z den ^ 2) ^ Fintype.card ι *
        (Matrix.scalar ι (algebraMap K L t) + rationalJacobianAt z den num).det := by
  rw [(aeval z).map_det, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [jacobianNumerator, rationalJacobianAt, Matrix.scalar, mul_add, mul_comm]
    rw [mul_comm ((aeval z den)^2), div_mul_cancel₀ _ (pow_ne_zero _ hd)]
  · simp [jacobianNumerator, rationalJacobianAt, Matrix.scalar, hij, mul_comm]
    rw [mul_comm ((aeval z den)^2), div_mul_cancel₀ _ (pow_ne_zero _ hd)]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchJacobianGeneric.lean
section

/-! # Generic nonvanishing of the cleared Jacobian equation

Pass from the constant field to its rational function field in the deformation
parameter. Specializing only the chart coordinates at a point off the denominator
leaves the monic determinant pencil. Thus the polynomial exceptional function used
in §9.2 is nonzero over the generic parameter field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K T ι : Type*} [Field K] [Field T] [Algebra K T]
variable [Fintype ι] [DecidableEq ι]

omit [Algebra K T] in
private theorem map_rationalJacobianAt (inc : K →+* T) (z : ι → K) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) :
    inc.mapMatrix (rationalJacobianAt z den num) =
      rationalJacobianAt (inc ∘ z) (map inc den) (fun i => map inc (num i)) := by
  ext i j
  change inc (_ / _) = _ / _
  simp only [map_div₀, map_sub, map_mul, map_pow, aeval_eq_eval, map_eval, pderiv_map]

omit [Algebra K T] in
/-- The monic determinant pencil remains nonzero after an injective evaluation of the parameter ring. -/
theorem determinant_generic_scalar (inc : K →+* T) (lift : Polynomial K →+* T)
    (hi : Function.Injective lift) (hc : ∀ k, lift (Polynomial.C k) = inc k) (A : Matrix ι ι K) :
    (Matrix.scalar ι (lift Polynomial.X) + inc.mapMatrix A).det ≠ 0 := by
  have he : lift.mapMatrix (Matrix.scalar ι Polynomial.X +
      (Polynomial.C : K →+* Polynomial K).mapMatrix A) =
      Matrix.scalar ι (lift Polynomial.X) + inc.mapMatrix A := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.scalar, hc]
    · simp [Matrix.scalar, hij, hc]
  rw [← he, ← RingHom.map_det]
  exact (map_ne_zero_iff lift hi).mpr (determinant_generic_ne_zero A)

/-- Over the rational deformation-parameter field the cleared Jacobian determinant is a
nonzero formal polynomial, for every square rational system with nonzero denominator. -/
theorem generic_jacobianNumerator_ne_zero [Infinite K] [Algebra (Polynomial K) T]
    [IsScalarTower K (Polynomial K) T] [IsFractionRing (Polynomial K) T]
    (den : MvPolynomial ι K) (num : ι → MvPolynomial ι K) (hd : den ≠ 0) :
    (jacobianNumerator (algebraMap (Polynomial K) T Polynomial.X)
      (map (algebraMap K T) den) (fun i => map (algebraMap K T) (num i))).det ≠ 0 := by
  have hz : ∃ z : ι → K, eval z den ≠ 0 := by
    by_contra! h
    exact hd (MvPolynomial.funext fun z => by simpa using h z)
  obtain ⟨z, hz⟩ := hz
  let inc := algebraMap K T
  let lift := algebraMap (Polynomial K) T
  have hd' : aeval (inc ∘ z) (map inc den) ≠ 0 := by
    rw [aeval_eq_eval, ← map_eval]
    exact (map_ne_zero_iff inc inc.injective).mpr hz
  have hc (a : K) : lift (Polynomial.C a) = inc a :=
    (IsScalarTower.algebraMap_apply K (Polynomial K) T a).symm
  have hdet := determinant_generic_scalar inc lift (IsFractionRing.injective _ _) hc
    (rationalJacobianAt z den num)
  rw [map_rationalJacobianAt inc z den num] at hdet
  intro he
  have hh := aeval_jacobianNumerator_det (inc ∘ z) (lift Polynomial.X) (map inc den)
    (fun i => map inc (num i)) hd'
  rw [he, map_zero] at hh
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hd')) hdet hh.symm

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DecisionDeformationCuts.lean
section

/-! # Cutting out an isolated point with one equation per dimension

In the coordinate ring of an affine variety over an extension of an infinite
field, the linear combinations may be chosen over the smaller field. At each
cut we avoid all positive-dimensional components through the given point.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open scoped BigOperators

variable {K R O : Type*} [Field K] [Infinite K] [CommRing R] [Algebra K R]
  [IsNoetherianRing R] [Fintype O]

/-- Evaluate a ground-field linear combination of the equations in the coordinate ring. -/
def cutCombination (H : O → R) (a : O → K) : R := ∑ j, a j • H j

private theorem combination_avoids (H : O → R) {J m : Ideal R}
    (isolated : m ∈ (Ideal.span (Set.range H)).minimalPrimes) :
    ∃ a : O → K, ∀ P ∈ J.minimalPrimes, P < m → cutCombination H a ∉ P := by
  classical
  let bad := {P : Ideal R | P ∈ J.minimalPrimes ∧ P < m}
  have : Finite bad := ((Ideal.finite_minimalPrimes_of_isNoetherianRing R J).subset
    fun _ h => h.1 : bad.Finite).to_subtype
  let forbidden (P : bad) : Submodule K (O → K) :=
    { carrier := {a | cutCombination H a ∈ P.val}
      zero_mem' := by simp [cutCombination]
      add_mem' := by
        intro a b ha hb
        change cutCombination H (a + b) ∈ P.val
        simpa [cutCombination, add_smul, Finset.sum_add_distrib] using P.val.add_mem ha hb
      smul_mem' := by
        intro c a ha
        change cutCombination H (c • a) ∈ P.val
        rw [show cutCombination H (c • a) = c • cutCombination H a by
          simp [cutCombination, Finset.smul_sum, mul_smul]]
        exact P.val.smul_of_tower_mem c ha }
  have proper (P : bad) : forbidden P ≠ ⊤ := by
    intro e
    have le : Ideal.span (Set.range H) ≤ P.val := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      let δ : O → K := Pi.single (M := fun _ : O => K) j (1 : K)
      have hδ : δ ∈ forbidden P := e ▸ Submodule.mem_top
      change cutCombination H δ ∈ P.val at hδ
      simpa [cutCombination, δ, Pi.single_apply, ite_smul] using hδ
    exact P.property.2.not_ge (isolated.2 ⟨P.property.1.isPrime, le⟩ P.property.2.le)
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top forbidden proper
  exact ⟨a, fun P hP hlt => ha ⟨P, hP, hlt⟩⟩

private theorem cut_height_induction (H : O → R) {m : Ideal R}
    (isolated : m ∈ (Ideal.span (Set.range H)).minimalPrimes) (k : ℕ) :
    ∃ a : Fin k → O → K, let J := Ideal.span (Set.range (fun i => cutCombination H (a i)))
      J ≤ m ∧ ∀ P ∈ J.minimalPrimes, P < m → (k : ℕ∞) ≤ P.height := by
  classical
  induction k with
  | zero =>
    exact ⟨Fin.elim0, Ideal.span_le.mpr (by rintro _ ⟨i, _⟩; exact Fin.elim0 i),
      fun _ _ _ => zero_le⟩
  | succ k ih =>
    obtain ⟨a, hJ, hheight⟩ := ih
    let J := Ideal.span (Set.range (fun i => cutCombination H (a i)))
    obtain ⟨c, hc⟩ := combination_avoids (K := K) (J := J) H isolated
    let a' : Fin (k+1) → O → K := Fin.cons (α := fun _ => O → K) c a
    let J' := Ideal.span (Set.range (fun i => cutCombination H (a' i)))
    have hJJ : J ≤ J' := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨i.succ, by simp [a']⟩
    have hcJ : cutCombination H c ∈ J' := Ideal.subset_span ⟨0, by simp [a']⟩
    refine ⟨a', ?_, ?_⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact m.sum_mem fun j _ => m.smul_of_tower_mem _ (isolated.le (Ideal.subset_span ⟨j, rfl⟩))
    · intro P hP hPm
      have : P.IsPrime := hP.isPrime
      obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (hJJ.trans hP.le)
      have : Q.IsPrime := hQ.isPrime
      have hQm := hQP.trans_lt hPm
      have hlt : Q < P := lt_of_le_of_ne hQP fun e => hc Q hQ hQm (e ▸ hP.le hcJ)
      simpa only [Nat.cast_succ] using (add_le_add_left (hheight Q hQ hQm) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

/-- A point isolated by a system remains isolated by precisely `d` linear
combinations of that system when its maximal ideal has height `d`. The
coefficients are in the ground field even if the equations are over an extension. -/
theorem isolate_by_linear_combinations (H : O → R) (m : Ideal R) {d : ℕ}
    (height : m.height = d) (isolated : m ∈ (Ideal.span (Set.range H)).minimalPrimes) :
    ∃ a : Fin d → O → K,
      m ∈ (Ideal.span (Set.range (fun i => cutCombination H (a i)))).minimalPrimes := by
  obtain ⟨a, hle, hheight⟩ := cut_height_induction (K := K) H isolated d
  have : m.IsPrime := isolated.isPrime
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le hle
  have : P.IsPrime := hP.isPrime
  have he : P = m := by
    by_contra hne
    have hlt := lt_of_le_of_ne hPm hne
    have low := hheight P hP hlt
    have high := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have contra : (d : ℕ∞) + 1 ≤ d := (add_le_add_left low 1).trans (height ▸ high)
    exact (by exact_mod_cast Nat.not_succ_le_self d : ¬ (d : ℕ∞) + 1 ≤ d) contra
  exact ⟨a, he ▸ hP⟩

end Decision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DecisionDeformationCurve.lean
section

/-! # A curve above the isolated zero in the special fiber

For the affine coordinate ring, adjoin the deformation parameter and replace
each cut by its sum with the parameter times a perturbation. No genericity of
the perturbations is needed for the existence of the horizontal component.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open Polynomial

variable {R ι : Type*} [CommRing R]

/-- The equation `G + t ℓ` in the coordinate ring of the variety times the affine line. -/
noncomputable def perturbEquation (G ℓ : R) : Polynomial R := C G + X * C ℓ

private theorem isolated_special_fiber {G ℓ : ι → R} {m : Ideal R}
    (isolated : m ∈ (Ideal.span (Set.range G)).minimalPrimes) :
    m.comap constantCoeff ∈
      (Ideal.span (Set.range (fun i => perturbEquation (G i) (ℓ i))) ⊔
        Ideal.span {(X : Polynomial R)}).minimalPrimes := by
  let f : Polynomial R →+* R := constantCoeff
  let I := Ideal.span (Set.range (fun i => perturbEquation (G i) (ℓ i)))
  have surj : Function.Surjective f := constantCoeff_surjective
  have : m.IsPrime := isolated.isPrime
  have him : I.map f = Ideal.span (Set.range G) := by
    rw [Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [f, perturbEquation]
  have hker : RingHom.ker f = Ideal.span {X} := ker_constantCoeff
  refine ⟨⟨Ideal.comap_isPrime f m, sup_le (Ideal.map_le_iff_le_comap.mp ?_) ?_⟩, ?_⟩
  · exact him ▸ isolated.le
  · rw [← hker]
    exact Ideal.comap_mono bot_le
  · intro Q hQ hQm
    have : Q.IsPrime := hQ.1
    have hkQ : RingHom.ker f ≤ Q := hker ▸ le_sup_right.trans hQ.2
    have hQim := Ideal.map_isPrime_of_surjective surj hkQ
    have hsub : Ideal.span (Set.range G) ≤ Q.map f := him ▸ Ideal.map_mono (le_sup_left.trans hQ.2)
    have hlim : Q.map f ≤ m := Ideal.map_le_iff_le_comap.mpr hQm
    have hinv := Ideal.comap_mono (f := f) (isolated.2 ⟨hQim, hsub⟩ hlim)
    rwa [Ideal.comap_map_of_surjective f surj, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr hkQ] at hinv

/-- With one equation per dimension, every choice of affine perturbations has
a dominant irreducible curve through the specified isolated zero. -/
theorem deformation_curve {E A : Type*} [Field E] [CommRing A] [Algebra E A]
    [Algebra.FiniteType E A] {d : ℕ} (G ℓ : Fin d → A) (m : Ideal A) [m.IsMaximal]
    (height : m.height = d) (isolated : m ∈ (Ideal.span (Set.range G)).minimalPrimes) :
    ∃ P ∈ (Ideal.span (Set.range (fun i => perturbEquation (G i) (ℓ i)))).minimalPrimes,
      P < m.comap constantCoeff ∧ ringKrullDim (Polynomial A ⧸ P) = 1 ∧
      Function.Injective (Polynomial.aeval (R := E) (Ideal.Quotient.mk P X)) := by
  classical
  let eqns := Finset.univ.image (fun i => perturbEquation (G i) (ℓ i))
  have he : (eqns : Set (Polynomial A)) = Set.range (fun i => perturbEquation (G i) (ℓ i)) := by
    simp [eqns]
  let M := m.comap (constantCoeff : Polynomial A →+* A)
  have : M.IsMaximal := Ideal.comap_isMaximal_of_surjective constantCoeff constantCoeff_surjective
  have : M.LiesOver m := ⟨by ext x; change x ∈ m ↔ constantCoeff (C x) ∈ m; simp⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing E A
  have : Algebra.FiniteType E (Polynomial A) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have hheight : (eqns.card : ℕ∞) < M.height := by
    rw [Polynomial.height_eq_height_add_one m M, height]
    have hcount : eqns.card ≤ d := (Finset.card_image_le).trans_eq (Fintype.card_fin d)
    exact_mod_cast Nat.lt_succ_of_le hcount
  obtain ⟨P, hP, hM, hd, hdom⟩ := Branch.exists_affine_curve (K := E) eqns X M
    (he ▸ isolated_special_fiber (ℓ := ℓ) isolated) hheight
  exact ⟨P, he ▸ hP, hM, hd, hdom⟩

end Decision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeDeclaration.lean
section

/-!
# Uniqueness of the pair-length declaration

Given the selectors in Section 8.2, the label-pair row of each packet or singleton
depends on the chosen grouping coordinate. Its contributions to all coordinate cuts
are independent of that choice. Summing rows therefore recovers the same global cut
vector for every proposed grouping, forcing the least minimizing coordinate and then
each individual row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

variable {E R : Type*} [Fintype E] [Fintype R] [DecidableEq R] {n : ℕ}

/-- Pair subtotals with rows defined by the proposed coordinate. The row type
can, in particular, be the unordered pairs of alphabet symbols including repetitions. -/
def subtotals (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (i : Fin (n+1)) (r : R) (j : Fin (n+1)) :=
  ∑ e : E, if row i e = r then cross e j else 0

/-- Every packet and singleton contributes to exactly one row. -/
theorem sum_subtotals (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (i j : Fin (n+1)) : ∑ r : R, subtotals row cross i r j = ∑ e, cross e j := by
  unfold subtotals
  rw [Finset.sum_comm]
  simp

/-- A passing declaration satisfies every local row check and the public least-minimizer rule. -/
def passes (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (decl : Fin (n+1) × (R → Fin (n+1) → ℕ)) : Prop :=
  (∀ r j, decl.2 r j = subtotals row cross decl.1 r j) ∧
    decl.1 = firstMinimum (fun j ↦ ∑ r, decl.2 r j)

/-- Each tuple of valid selectors has exactly one passing coordinate and length declaration. -/
theorem existsUnique_declaration (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ) :
    ∃! decl, passes row cross decl := by
  let i := firstMinimum (fun j ↦ ∑ e, cross e j)
  refine ⟨(i,subtotals row cross i), ⟨fun _ _ ↦ rfl, ?_⟩, ?_⟩
  · simp only [sum_subtotals,i]
  · rintro ⟨k,rows⟩ ⟨hrows,hk⟩
    change (∀ r j, rows r j = subtotals row cross k r j) at hrows
    change k = firstMinimum (fun j ↦ ∑ r, rows r j) at hk
    simp_rw [hrows,sum_subtotals] at hk
    exact Prod.ext hk (by ext r j; exact (hrows r j).trans (by rw [hk]))

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ModelBaseChange.lean
section

/-!
# Extending scalars in the geometric border model

The equations of the degree-component circuit image extend over an infinite field by
specializing a generic scalar at each scalar label. Conversely, an equation with coefficients
in the larger field restricts to equations over the base by taking linear coordinates of its
coefficients. Consequently the geometric gate bound is invariant under every field extension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {K E σ : Type*} [Field K] [Field E] [Algebra K E]

private theorem specialization {k e a σ : Type*} [Field k] [Field a] {d m : ℕ}
    (g : VPVNP.Circuit (MvPolynomial e k) σ m) (t : MvPolynomial (DegreeMonomial σ d) k)
    (f : MvPolynomial e k →+* a) :
    eval₂ (f.comp C) (coeffVector d (g.mapConstants f).polynomial) t =
      f (eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t) := by
  rw [hom_eval₂, VPVNP.Circuit.map_polynomial]
  congr 1

/-- An equation holding on the degree component of every size-bounded circuit over an
infinite base field holds over an arbitrary extension field, at the same gate count. -/
theorem circuitImage_equation_baseChange [Infinite K] {d s : ℕ}
    (t : MvPolynomial (DegreeMonomial σ d) K)
    (ht : ∀ x ∈ circuitImage K σ d s, eval x t = 0) :
    ∀ x ∈ circuitImage E σ d s, eval x (map (algebraMap K E) t) = 0 := by
  rintro _ ⟨m, hm, c, rfl⟩
  let g := c.mapConstants (X : E → MvPolynomial E K)
  let u := eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t
  have hu : u = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero, ← specialization g t (eval a)]
    have ha : (eval a).comp C = RingHom.id K := by ext x; simp
    simpa only [ha, eval₂_id] using ht _ ⟨m, hm, g.mapConstants (eval a), rfl⟩
  let f := (aeval (id : E → E) : MvPolynomial E K →ₐ[K] E).toRingHom
  have hc : g.mapConstants f = c := by
    rw [VPVNP.Circuit.mapConstants_comp]
    apply VPVNP.Circuit.mapConstants_self
    intro x _
    simp [f]
  have hf : f.comp C = algebraMap K E := by ext a; simp [f]
  rw [eval_map, ← hf, ← hc, specialization]
  change f u = 0
  rw [hu, map_zero]

/-- Degree-component border membership over an infinite field descends from the extended
circuit image. This direction extends the equations by specializing generic scalar inputs. -/
theorem geometricApprox_of_baseChange [Infinite K] {d s : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s (map (algebraMap K E) p)) : geometricApprox d s p := by
  intro t ht
  have he := h (map (algebraMap K E) t) (circuitImage_equation_baseChange t ht)
  rw [coeffVector_map, ← map_eval] at he
  exact (algebraMap K E).injective (he.trans (map_zero _).symm)

/-- Ground points have the same degree-component image-closure membership over any extension
of an infinite field. Both the equations and the circuit scalar labels may be extended. -/
theorem geometricApprox_map_iff [Infinite K] (d s : ℕ) (p : MvPolynomial σ K) :
    geometricApprox d s (map (algebraMap K E) p) ↔ geometricApprox d s p := by
  refine ⟨geometricApprox_of_baseChange, fun h => ?_⟩
  unfold geometricApprox
  rw [coeffVector_map]
  apply map_mem_imageClosure _ h
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants (algebraMap K E), by rw [c.map_polynomial, coeffVector_map]⟩

/-- For any base field, comparing geometric approximations passes to an embedding of its
algebraic closure into an algebraic closure of the extension. -/
theorem borderApprox_map_iff (d s : ℕ) (p : MvPolynomial σ K) :
    BorderApprox d s (map (algebraMap K E) p) ↔ BorderApprox d s p := by
  let : Algebra K (AlgebraicClosure E) :=
    ((algebraMap E (AlgebraicClosure E)).comp (algebraMap K E)).toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure E) := i.toRingHom.toAlgebra
  have hcomp : (algebraMap (AlgebraicClosure K) (AlgebraicClosure E)).comp
      (algebraMap K (AlgebraicClosure K)) =
      (algebraMap E (AlgebraicClosure E)).comp (algebraMap K E) := by
    ext x
    exact i.commutes x
  simpa only [BorderApprox, map_map, hcomp] using
    (geometricApprox_map_iff (E := AlgebraicClosure E) d s (map (algebraMap K (AlgebraicClosure K)) p))

/-- The geometric border size of a polynomial is invariant under extension of the scalar
field. -/
theorem borderSize_map (d : ℕ) (p : MvPolynomial σ K) :
    borderSize d (map (algebraMap K E) p) = borderSize d p := by
  apply Nat.le_antisymm
  · exact borderSize_le_iff.mpr ((borderApprox_map_iff _ _ _).mpr (borderSize_spec _ _))
  · exact borderSize_le_iff.mpr ((borderApprox_map_iff _ _ _).mp (borderSize_spec _ _))

/-- The geometric border size of an integer polynomial depends on the characteristic
alone. In positive characteristic it is the value over the prime field, and in characteristic
zero it is the value over the rationals. -/
theorem borderSize_intCast_eq {K F σ : Type*} [Field K] [Field F] (q d : ℕ)
    [CharP K q] [CharP F q] (p : MvPolynomial σ ℤ) :
    borderSize d (map (Int.castRingHom K) p) = borderSize d (map (Int.castRingHom F) p) := by
  have through (k : Type) [Field k] [Algebra k K] [Algebra k F] :
      borderSize d (map (Int.castRingHom K) p) = borderSize d (map (Int.castRingHom F) p) := by
    have hK : (algebraMap k K).comp (Int.castRingHom k) = Int.castRingHom K := Subsingleton.elim ..
    have hF : (algebraMap k F).comp (Int.castRingHom k) = Int.castRingHom F := Subsingleton.elim ..
    simpa only [map_map, hK, hF] using (borderSize_map (E := K) d (map (Int.castRingHom k) p)).trans
      (borderSize_map (E := F) d (map (Int.castRingHom k) p)).symm
  rcases CharP.char_is_prime_or_zero K q with hp | rfl
  · let : Fact q.Prime := ⟨hp⟩
    let := ZMod.algebra K q
    let := ZMod.algebra F q
    exact through (ZMod q)
  · let := CharP.charP_to_charZero K
    let := CharP.charP_to_charZero F
    exact through ℚ

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveGraphCoordinates.lean
section

/-!
# Recovering finite parameters from a point on the graph chart

The zeroth homogeneous chart ratio is nonzero on the finite-parameter
locus. Dividing the other ratios by it recovers parameters whose polynomial
outputs are the chart outputs. The identities hold under arbitrary field
specialization, including the generic point of a component of (9.1).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {σ ι K L : Type*} [Field K] [Field L] [Algebra K L]
variable (Y : ι → MvPolynomial σ K) (k : Option σ)

/-- The chart coordinate algebra inside the generic parameter field. -/
noncomputable abbrev ChartRing : Subalgebra K (ParameterField σ K) := (graphChartAlgHom Y k).range

/-- The `j`th homogeneous ratio viewed as an element of the coordinate algebra. -/
noncomputable def chartRatio (j : Option σ) : ChartRing Y k :=
  (graphChartAlgHom Y k).rangeRestrict (X (.inl j))

/-- One output coefficient viewed as an element of the coordinate algebra. -/
noncomputable def chartOutput (i : ι) : ChartRing Y k :=
  (graphChartAlgHom Y k).rangeRestrict (X (.inr i))

private theorem ratio_val (j : Option σ) :
    (chartRatio Y k j).val = homogeneousParameters σ K j / homogeneousParameters σ K k :=
  aeval_X _ _

private theorem output_val (i : ι) :
    (chartOutput Y k i).val = algebraMap _ (ParameterField σ K) (Y i) := by
  calc
    (chartOutput Y k i).val = genericTable Y (X i) := aeval_X _ _
    _ = _ := congrArg (algebraMap _ _) (eval₂Hom_X' C Y i)

/-- The affine parameters on the chart overlap, with values in any extension field. -/
noncomputable def chartParameters (φ : ChartRing Y k →ₐ[K] L) (i : σ) : L :=
  φ (chartRatio Y k (some i)) / φ (chartRatio Y k none)

private theorem clear_chart_denominator (φ : ChartRing Y k →ₐ[K] L)
    (hd : φ (chartRatio Y k none) ≠ 0) (p : MvPolynomial σ K) :
    ∃ (n : ℕ) (r : ChartRing Y k),
      r.val = algebraMap _ _ p * (chartRatio Y k none).val ^ n ∧
      φ r = aeval (chartParameters Y k φ) p * φ (chartRatio Y k none) ^ n := by
  let d := chartRatio Y k none
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, algebraMap K (ChartRing Y k) a, ?_, ?_⟩
    · simp only [pow_zero, mul_one]
      rfl
    · rw [aeval_C, AlgHom.commutes, pow_zero, mul_one]
  | add p q hp hq =>
    obtain ⟨n, r, hr, er⟩ := hp
    obtain ⟨m, s, hs, es⟩ := hq
    refine ⟨n+m, r * d^m + s * d^n, ?_, ?_⟩
    · simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, hr, hs, map_add,
        pow_add, d]
      ring
    · simp only [map_add, map_mul, map_pow, er, es, pow_add, d]
      ring
  | mul_X p i hp =>
    obtain ⟨n, r, hr, er⟩ := hp
    refine ⟨n+1, r * chartRatio Y k (some i), ?_, ?_⟩
    · simp only [Subalgebra.coe_mul, hr, ratio_val, homogeneousParameters, Option.elim, map_mul,
        pow_succ, div_eq_mul_inv]
      ring
    · simp only [map_mul, er, aeval_X, chartParameters, pow_succ, div_eq_mul_inv]
      rw [show φ (chartRatio Y k none) ^ n * φ (chartRatio Y k none) =
        φ (chartRatio Y k none) * φ (chartRatio Y k none) ^ n by ring]
      field_simp

/-- Specialization on the finite-parameter chart preserves every output
coefficient of the original polynomial table. -/
theorem chartOutput_specializes (φ : ChartRing Y k →ₐ[K] L)
    (hd : φ (chartRatio Y k none) ≠ 0) (i : ι) :
    φ (chartOutput Y k i) = aeval (chartParameters Y k φ) (Y i) := by
  obtain ⟨n, r, hr, er⟩ := clear_chart_denominator Y k φ hd (Y i)
  have h : r = chartOutput Y k i * chartRatio Y k none ^ n := by
    apply Subtype.ext
    rw [hr, Subalgebra.coe_mul, Subalgebra.coe_pow, output_val]
  rw [h, map_mul, map_pow] at er
  exact mul_right_cancel₀ (pow_ne_zero _ hd) er

/-- Every specialized chart coordinate is in the field generated by the
recovered affine parameters. -/
theorem chart_image_in_field (hk : homogeneousParameters σ K k ≠ 0)
    (φ : ChartRing Y k →ₐ[K] L) (hd : φ (chartRatio Y k none) ≠ 0)
    (T : IntermediateField K L) (hx : ∀ i, chartParameters Y k φ i ∈ T) :
    ∀ r : ChartRing Y k, φ r ∈ T := by
  have key : chartRatio Y k k = 1 := Subtype.ext ((ratio_val Y k k).trans (div_self hk))
  have hden : φ (chartRatio Y k none) ∈ T := by
    cases k with
    | none => rw [key, map_one]; exact T.one_mem
    | some l =>
      have h := T.inv_mem (hx l)
      simpa [chartParameters, key] using h
  have ratio (j : Option σ) : φ (chartRatio Y k j) ∈ T := by
    cases j with
    | none => exact hden
    | some i =>
      have h := T.mul_mem (hx i) hden
      simpa [chartParameters, div_mul_cancel₀ _ hd] using h
  have values (p : MvPolynomial σ K) : aeval (chartParameters Y k φ) p ∈ T := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact T.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact T.mul_mem hp (hx i)
  intro r
  obtain ⟨p, rfl⟩ := (graphChartAlgHom Y k).rangeRestrict_surjective r
  induction p using MvPolynomial.induction_on with
  | C a =>
    change φ ((graphChartAlgHom Y k).rangeRestrict (algebraMap K _ a)) ∈ T
    rw [AlgHom.commutes, AlgHom.commutes]
    exact T.algebraMap_mem a
  | add p q hp hq => rw [map_add, map_add]; exact T.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    apply T.mul_mem hp
    cases i with
    | inl j => exact ratio j
    | inr j =>
      change φ (chartOutput Y k j) ∈ T
      rw [chartOutput_specializes Y k φ hd]
      exact values (Y j)

/-- On a component of the deformed graph, the recovered parameters generate
the whole function field over the parameter field. The quotient map `π`
represents the component and its variable `X` represents the deformation
parameter. -/
theorem chart_generates_component {A E : Type*} [CommRing A] [Field E]
    [Algebra K E] [Algebra K A] [Algebra E L] [IsScalarTower K E L]
    [Algebra A L] [IsFractionRing A L] (hk : homogeneousParameters σ K k ≠ 0)
    (π : Polynomial (ChartRing Y k) →ₐ[K] A) (hπ : Function.Surjective π)
    (φ : ChartRing Y k →ₐ[K] L) (hφ : ∀ r, φ r = algebraMap A L (π (Polynomial.C r)))
    (hd : φ (chartRatio Y k none) ≠ 0)
    (ht : ∃ t : E, algebraMap A L (π Polynomial.X) = algebraMap E L t) :
    IntermediateField.adjoin E (Set.range (chartParameters Y k φ)) = ⊤ := by
  let T := IntermediateField.adjoin E (Set.range (chartParameters Y k φ))
  have hR := chart_image_in_field Y k hk φ hd (T.restrictScalars K)
    (fun i => IntermediateField.subset_adjoin E _ ⟨i, rfl⟩)
  obtain ⟨t, ht⟩ := ht
  have hA (a : A) : algebraMap A L a ∈ T := by
    obtain ⟨p, rfl⟩ := hπ a
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact T.add_mem hp hq
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, ← hφ, ht]
      exact T.mul_mem (hR r) (pow_mem (T.algebraMap_mem t) n)
  apply top_unique
  intro a _
  obtain ⟨p, q, _, e⟩ := IsFractionRing.div_surjective A a
  exact e ▸ T.div_mem (hA p) (hA q)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveGraphPlace.lean
section

/-!
# The residue point on the sliced graph

A point of the graph fiber defines a character on the chart's coordinate
ring, even at a parameter at infinity. It gives a point over zero on every
component through it. A generic finite-parameter solution of a nonsingular
square system on this component then realizes the simultaneous residues of
the prescribed outputs in one discrete valuation ring.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {σ ι K : Type*} [Field K]
variable (Y : ι → MvPolynomial σ K) (k : Option σ)

/-- A point of the graph zero locus gives a character of the actual chart algebra. -/
theorem graph_point_character (z : Option σ → K) (c : ι → K)
    (h : Sum.elim z c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))) :
    ∃ point : ChartRing Y k →ₐ[K] K,
      (∀ j, point (chartRatio Y k j) = z j) ∧ (∀ i, point (chartOutput Y k i) = c i) := by
  let f := graphChartAlgHom Y k
  let e := Ideal.quotientKerEquivRange f
  let a := aeval (R := K) (Sum.elim z c)
  have vanishes : ∀ p ∈ RingHom.ker f, a p = 0 := by
    intro p hp
    apply h p
    rwa [← graphChartAlgHom_toRingHom]
  let v := (Ideal.Quotient.liftₐ (RingHom.ker f) a vanishes).comp e.symm.toAlgHom
  have ev (p : MvPolynomial (Option σ ⊕ ι) K) : v (f.rangeRestrict p) = a p := by
    have eq : e (Ideal.Quotient.mk _ p) = f.rangeRestrict p := rfl
    rw [← eq]
    change (Ideal.Quotient.liftₐ _ a vanishes) (e.symm (e _)) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  exact ⟨v, fun j => (ev (X (.inl j))).trans (aeval_X _ _),
    fun i => (ev (X (.inr i))).trans (aeval_X _ _)⟩

/-- A component through the retained special-fiber point has the induced
character, with its parameter specializing to zero. -/
theorem special_point_on_component {S : Type*} [CommRing S] [Algebra K S]
    (v : S →ₐ[K] K) (P : Ideal (Polynomial S))
    (hP : P ≤ RingHom.ker (Polynomial.aevalTower v 0)) :
    ∃ point : ComponentRing (A := Polynomial S) P →ₐ[K] K,
      point (Ideal.Quotient.mk P Polynomial.X) = 0 ∧
        ∀ r : S, point (Ideal.Quotient.mk P (Polynomial.C r)) = v r := by
  let p := Polynomial.aevalTower v 0
  refine ⟨Ideal.Quotient.liftₐ P p (fun _ h => hP h), ?_, fun r => ?_⟩
  · exact Polynomial.aevalTower_X v 0
  · exact Polynomial.aevalTower_C v 0 r

/-- The generic parameters of a component of the deformed graph realize the
boundary values of the original output table. This conclusion allows arbitrary
poles in the individual parameters. -/
theorem chart_place_realizes_outputs {A L : Type*} [CommRing A]
    [Field L] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    [IsFractionRing A L] [Algebra (Polynomial K) A] [Algebra (Polynomial K) L]
    [IsScalarTower (Polynomial K) A L] [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower K (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [Fintype σ] [DecidableEq σ] (hk : homogeneousParameters σ K k ≠ 0)
    (π : Polynomial (ChartRing Y k) →ₐ[K] A) (hπ : Function.Surjective π)
    (ht : π Polynomial.X = algebraMap (Polynomial K) A Polynomial.X)
    (φ : ChartRing Y k →ₐ[K] L) (hφ : ∀ r, φ r = algebraMap A L (π (Polynomial.C r)))
    (hd : φ (chartRatio Y k none) ≠ 0) (point : A →ₐ[K] K) (c : ι → K)
    (h0 : point (π Polynomial.X) = 0)
    (houtput : ∀ i, point (π (Polynomial.C (chartOutput Y k i))) = c i)
    (g : σ → MvPolynomial σ (FractionRing (Polynomial K)))
    (hroot : ∀ i, aeval (chartParameters Y k φ) (g i) = 0)
    (hjac : (Matrix.of fun i j => aeval (chartParameters Y k φ) (pderiv j (g i))).det ≠ 0) :
    ∃ (V : ValuationSubring L), IsDiscreteValuationRing V ∧
      (∀ p : Polynomial K, algebraMap (Polynomial K) L p ∈ V) ∧
      algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits ∧
      ∀ i, aeval (chartParameters Y k φ) (Y i) ∈ V ∧
        aeval (chartParameters Y k φ) (Y i) - algebraMap K L (c i) ∈ V.nonunits := by
  have hgen := chart_generates_component Y k hk π hπ φ hφ hd
    (E := FractionRing (Polynomial K))
    ⟨algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X, by
      rw [ht, ← IsScalarTower.algebraMap_apply (Polynomial K) A L,
        ← IsScalarTower.algebraMap_apply (Polynomial K) (FractionRing (Polynomial K)) L]⟩
  obtain ⟨V, reg, hdis, hz, hres⟩ := place_at_special_point point (ht ▸ h0)
    g _ hgen hroot hjac
  have hregular (p : Polynomial K) : algebraMap (Polynomial K) L p ∈ V := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) A L]
    exact reg _
  refine ⟨V, hdis, hregular, hz, fun i => ?_⟩
  let a := π (Polynomial.C (chartOutput Y k i))
  have ey : aeval (chartParameters Y k φ) (Y i) = algebraMap A L a :=
    (chartOutput_specializes Y k φ hd i).symm.trans (hφ _)
  rw [ey]
  refine ⟨reg a, ?_⟩
  rw [← houtput i, IsScalarTower.algebraMap_apply K A L]
  have e := hres a
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff] at e
  exact V.coe_mem_nonunits_iff.mpr e

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ModelSubstitute.lean
section

/-!
# Shared circuit substitution

If one arithmetic program supplies all the input polynomials of a second program, the
two gate lists can be concatenated. A wire used several times always selects the same
gate in the first list. The bound is the sum of the two sizes, regardless of fan-out.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP MvPolynomial

variable {R σ τ : Type*} {m n : ℕ}

private def spliceRef (a : σ → Ref R τ m) : Ref R σ n → Ref R τ (m + n)
  | .const r => .const r
  | .var i => (a i).reindex (Fin.castAdd n)
  | .gate i => .gate (Fin.natAdd m i)

private def spliceProgram (P : Program R τ m) (a : σ → Ref R τ m) :
    {n : ℕ} → Program R σ n → Program R τ (m + n)
  | _, .nil => P
  | _, .snoc Q op i j => .snoc (spliceProgram P a Q) op (spliceRef a i) (spliceRef a j)

private theorem splice_left {A : Type*} [Ring A] (P : Program R τ m) (a : σ → Ref R τ m)
    (Q : Program R σ n) (s : R → A) (x : τ → A) :
    (spliceProgram P a Q).run s x ∘ Fin.castAdd n = P.run s x := by
  funext i
  induction Q with
  | nil => rfl
  | snoc Q op l r ih =>
    simp only [Function.comp_apply, spliceProgram, Program.run, ← Fin.castSucc_castAdd,
      Fin.lastCases_castSucc]
    exact ih

private theorem read_splice {A : Type*} (a : σ → Ref R τ m) (r : Ref R σ n)
    (s : R → A) (x : τ → A) (w : Fin (m + n) → A) :
    (spliceRef a r).read s x w =
      r.read s (fun i => (a i).read s x (w ∘ Fin.castAdd n)) (w ∘ Fin.natAdd m) := by
  cases r with
  | var i => cases h : a i <;> simp [spliceRef, Ref.reindex, h, Ref.read]
  | const | gate => rfl

private theorem splice_right {A : Type*} [Ring A] (P : Program R τ m) (a : σ → Ref R τ m)
    (Q : Program R σ n) (s : R → A) (x : τ → A) :
    (spliceProgram P a Q).run s x ∘ Fin.natAdd m =
      Q.run s (fun i => (a i).read s x (P.run s x)) := by
  induction Q with
  | nil => funext i; exact i.elim0
  | snoc Q op l r ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, spliceProgram, Program.run, Fin.natAdd_last,
        Fin.lastCases_last, read_splice, splice_left, ih]
      exact Fin.lastCases_last
    · simpa only [Function.comp_apply, spliceProgram, Program.run, Fin.natAdd_castSucc,
        Fin.lastCases_castSucc] using congrFun ih j

/-- Substituting outputs of one common arithmetic program costs its gate count only once. -/
theorem circuitSize_aeval_shared [CommRing R] (P : Program R τ m) (a : σ → Ref R τ m)
    (p : MvPolynomial σ R) :
    circuitSize (aeval (fun i => (⟨P, a i⟩ : Circuit R τ m).polynomial) p) ≤
      m + circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  let D : Circuit R τ (m + circuitSize p) :=
    ⟨spliceProgram P a c.program, spliceRef a c.output⟩
  have hD : D.polynomial = c.eval C (fun i => (⟨P, a i⟩ : Circuit R τ m).polynomial) := by
    simp only [D, Circuit.polynomial, Circuit.eval, read_splice, splice_left, splice_right]
  have eval_subst (A : σ → MvPolynomial τ R) : aeval A c.polynomial = c.eval C A := by
    change (aeval A).toRingHom (c.eval C X) = _
    rw [Circuit.eval_hom]
    congr 1 <;> funext i <;> simp
  conv_lhs => rw [← hc, eval_subst, ← hD]
  exact circuitSize_le_of_circuit D

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeFirstMinimum.lean
section

/-! # The exact public tie rule for finite coordinate and team scans

The public scan orders finite indices numerically and changes the incumbent
only for a strict improvement. The returned index is smaller than every other
index with the same minimum value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

variable {β : Type*} [LinearOrder β] {n : ℕ}

/-- Characterization of the index returned by the public first-minimum scan,
including ties and a singleton search range. -/
theorem firstMinimum_eq_iff (f : Fin (n+1) → β) (i : Fin (n+1)) :
    firstMinimum f = i ↔ (∀ j, f i ≤ f j) ∧ ∀ j, f j ≤ f i → i ≤ j := by
  have hsome : (List.finRange (n+1)).argmin f ≠ none := by
    intro hn
    have hm := List.mem_finRange i
    rw [List.argmin_eq_none.mp hn] at hm
    contradiction
  have he : firstMinimum f = i ↔ (List.finRange (n+1)).argmin f = some i := by
    unfold firstMinimum
    cases h : (List.finRange (n+1)).argmin f <;> simp_all
  rw [he, List.argmin_eq_some_iff]
  simp only [List.mem_finRange, List.idxOf_finRange, true_implies, true_and]
  rfl

/-- Checking strict improvements before the advertised index and ordinary
minimality afterwards is equivalent to checking the exact first minimizer. -/
theorem firstMinimum_eq_iff_scan (f : Fin (n+1) → β) (i : Fin (n+1)) :
    firstMinimum f = i ↔ (∀ j < i, f i < f j) ∧ ∀ j, i < j → f i ≤ f j := by
  rw [firstMinimum_eq_iff]
  constructor
  · rintro ⟨h,hfirst⟩
    exact ⟨fun j hj => lt_of_not_ge fun hz => hj.not_ge (hfirst j hz), fun j _ => h j⟩
  · rintro ⟨hleft,hright⟩
    constructor
    · intro j
      rcases lt_trichotomy j i with h|rfl|h
      · exact (hleft j h).le
      · rfl
      · exact hright j h
    · intro j hj
      exact le_of_not_gt fun h => (hleft j h).not_ge hj

end Cube

end BorderVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.RankProfileHistogram
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionGenerator
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

-- OAI/LinearAlgebra/SpectralBooks/CopyLabelDegeneration.lean
section

/-! # Degeneration for copying a label shared by two sites

The common-label specialization with two original recipients and one new
recipient acts on an arbitrary tensor carrying that same label at the two
original recipients. Each coefficient of the old tensor multiplies the
corresponding auxiliary coordinate throughout the degeneration.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw
noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [Field K] [Infinite K]

/-- The copied tensor times a returned independent wire occurs in the
fixed-format Zariski closure of restrictions from the original tensor times
a diagonal of dimension `4 * (q - 1) + 1`. -/
theorem copyOutput_mem_closure {q : ℕ} (T : Raw.{0} I K) (σ : Fin 3 → I)
    (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ x, T.coeff x ≠ 0 → hA (x (σ 0)) = hB (x (σ 1))) :
    (T.copyOutput σ hA).coeff ∈ affineZariskiClosure
      {S | Crossing.IsRestriction S
        (T.mul ((diagonal (Fin 3) K (Fin (4 * (q - 1) + 1))).group σ)).coeff} := by
  let Y := T.copyOutput σ hA
  let old (y : ∀ i, Y.Leg i) (i : I) := (y i).1
  let aux (y : ∀ i, Y.Leg i) (r : Fin 3) := (y (σ r)).2 ⟨r, rfl⟩
  let read (y : ∀ i, Y.Leg i) : IncrementCoordinate q 1 0 :=
    ⟨hA (old y (σ 0)), aux y 0, aux y 2, fun _ => hB (old y (σ 1)),
      fun _ => aux y 1, Fin.elim0⟩
  let pol (y : ∀ i, Y.Leg i) : MvPolynomial (IncrementCoordinate q 1 0) K :=
    MvPolynomial.C (T.coeff (old y)) * MvPolynomial.X (read y)
  have eval (Z : IncrementCoordinate q 1 0 → K) (y : ∀ i, Y.Leg i) :
      MvPolynomial.eval Z (pol y) = T.coeff (old y) * Z (read y) := by simp [pol]
  have shared (y : ∀ i, Y.Leg i) (hy : T.coeff (old y) ≠ 0) : (read y).shared := by
    exact ⟨fun _ => (hmatch (old y) hy).symm, fun j => j.elim0⟩
  have target : (T.copyOutput σ hA).coeff =
      fun y => MvPolynomial.eval (commonLabelTarget K) (pol y) := by
    funext y
    rw [eval]
    change T.coeff (old y) * (if aux y 0 = aux y 1 ∧ aux y 2 = hA (old y (σ 0)) then 1 else 0) =
      T.coeff (old y) * _
    by_cases hy : T.coeff (old y) = 0
    · simp [hy]
    · simp [commonLabelTarget, shared y hy, read, (eq_comm (a := aux y 0) (b := aux y 1)), and_comm]
  rw [target]
  apply mapsTo_affineZariskiClosure_of_polynomial pol _
    (commonLabelTarget_mem_closure K q 1 0)
  rintro Z ⟨U, V, G, hZ⟩
  let L := 4 * (q - 1) + 1
  let M : (r : Fin 3) → T.Leg (σ r) → Fin q → Fin L → K := Fin.cons
    (fun t a l => U (hA t) a l) (Fin.cons (fun t b l => V 0 (hB t) b l)
      (Fin.cons (fun _ g l => G g l) (fun j => j.elim0)))
  have h := restrict_controlled_diagonal σ T (fun _ => Fin q) L M
  change Crossing.IsRestriction _ _
  suffices hcoeff : (fun y => MvPolynomial.eval Z (pol y)) =
      (controlledDiagonal σ T (fun _ => Fin q) L M).coeff by
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun y => (congrFun hcoeff y).trans (hN y)⟩
  funext y
  rw [eval, hZ]
  by_cases hy : T.coeff (old y) = 0
  · change T.coeff (old y) * _ = T.coeff (old y) * _
    simp [hy]
  · simp only [shared y hy, ↓reduceIte]
    apply congrArg (T.coeff (old y) * ·)
    apply Finset.sum_congr rfl
    intro l _
    simp [Fin.prod_univ_succ, M, read, old, aux, mul_assoc]

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectrumSeparation.lean
section

/-! # Separating distinct semiring evaluations

A rational threshold between the two values of a separating tensor can be
expressed using natural-number constants in the semiring. Adding one to
each side makes both tensors strictly positive at every normalized point.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal
section

private theorem exists_nat_threshold {x y : ℝ≥0} (h : x < y) :
    ∃ n m : ℕ, x * n < m ∧ (m : ℝ≥0) < y * n := by
  have hxy : (x : ℝ) < (y : ℝ) := h
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((y : ℝ) - x))
  have hgap := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hn
  let m := ⌊(x : ℝ) * n⌋₊ + 1
  have hl : (x : ℝ) * n < m := by
    simpa [m] using Nat.lt_floor_add_one ((x : ℝ) * n)
  have hr : (m : ℝ) < (y : ℝ) * n := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ (x : ℝ) * n by positivity), hgap]
  exact ⟨n, m, by exact_mod_cast hl, by exact_mod_cast hr⟩

private theorem opposing_of_lt {S : Type*} [Semiring S] (f g : S →+* ℝ≥0)
    {x : S} (h : f x < g x) :
    ∃ B C : S, f B < f C ∧ g C < g B ∧ ∀ e : S →+* ℝ≥0, 0 < e B ∧ 0 < e C := by
  obtain ⟨n, m, hf, hg⟩ := exists_nat_threshold h
  refine ⟨x * n + 1, (m : S) + 1, ?_, ?_, ?_⟩
  · simpa using hf
  · simpa using hg
  · intro e
    simp only [map_add, map_mul, map_natCast, map_one]
    exact ⟨by positivity, by positivity⟩

/-- Two different normalized semiring homomorphisms order some pair of
tensors oppositely, with both evaluations positive everywhere. -/
theorem exists_opposing_evaluations {S : Type*} [Semiring S] (f g : S →+* ℝ≥0)
    (hne : f ≠ g) :
    ∃ B C : S, f B < f C ∧ g C < g B ∧ ∀ e : S →+* ℝ≥0, 0 < e B ∧ 0 < e C := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ g x := by
    by_contra! hall
    exact hne (RingHom.ext hall)
  rcases lt_or_gt_of_ne hx with hf | hg
  · exact opposing_of_lt f g hf
  · obtain ⟨B, C, h₁, h₂, hp⟩ := opposing_of_lt g f hg
    exact ⟨C, B, h₂, h₁, fun e => (hp e).symm⟩

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TensorDiagonalCopies.lean
section

/-! # Sums of restrictions of a fixed tensor -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe v
variable {I K : Type*} [Fintype I] [CommSemiring K]

/-- A sum of local restrictions of a fixed tensor is a restriction of its product
with the common-label diagonal on the summand indices. -/
theorem restricts_diagonal_mul_of_coefficients {α : Type v} [Fintype α] {X Y : Raw.{v} I K}
    (h : ∃ M : ∀ (_ : α) i, X.Leg i → Y.Leg i → K, ∀ x,
      X.coeff x = ∑ a, ∑ y, Y.coeff y * ∏ i, M a i (x i) (y i)) :
    X.Restricts ((diagonal I K α).mul Y) := by
  classical
  obtain ⟨M, hM⟩ := h
  refine ⟨fun i x y => M y.1 i x y.2, fun x => ?_⟩
  rw [hM x]
  symm
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => α) Y.Leg
  calc
    _ = ∑ p : (I → α) × (∀ i, Y.Leg i),
        (diagonal I K α).coeff p.1 * Y.coeff p.2 * ∏ i, M (p.1 i) i (x i) (p.2 i) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [diagonal, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, y]; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact Finset.sum_comm

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TensorFiniteDescent.lean
section

/-! # Descending tensor restriction along finite scalar extensions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
open scoped Classical
variable {I K L : Type*} [Fintype I] [Field K] [Field L] [Algebra K L]

/-- Expand a product of extension-field matrix entries in a fixed ground-field
basis and project its output back to the ground field. -/
private theorem retract_prod {D : Type*} [Fintype D] (b : Module.Basis D K L)
    (P : L →ₗ[K] K) (m : I → L) :
    P (∏ i, m i) = ∑ j : I → D, P (∏ i, b (j i)) * ∏ i, b.repr (m i) (j i) := by
  classical
  have hm (i : I) : m i = ∑ j, algebraMap K L (b.repr (m i) j) * b j := by
    simpa only [Algebra.smul_def] using (b.sum_repr (m i)).symm
  conv_lhs => arg 2; arg 2; ext i; rw [hm i]
  rw [Fintype.prod_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib, ← map_prod, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Multiplying by a ground scalar before retraction multiplies the output by
the same scalar. -/
private theorem retract_mul (P : L →ₗ[K] K) (a : K) (b : L) :
    P (algebraMap K L a * b) = a * P b := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- A restriction over a degree-`d` extension expands in a basis into at
most `d ^ card I` restrictions over the ground field. -/
private theorem descend_coefficients [Nonempty I] [FiniteDimensional K L]
    {X Y : Raw.{v} I K}
    (h : (X.mapScalars (algebraMap K L)).Restricts (Y.mapScalars (algebraMap K L))) :
    let D := Fin (Module.finrank K L)
    ∃ M : ∀ (_ : I → D) i, X.Leg i → Y.Leg i → K, ∀ x, X.coeff x =
      ∑ j : I → D, ∑ y, Y.coeff y * ∏ i, M j i (x i) (y i) := by
  classical
  let D := Fin (Module.finrank K L)
  let b := Module.finBasis K L
  obtain ⟨P, hP⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective K L))
  obtain ⟨N, hN⟩ := h
  let t := Classical.arbitrary I
  let M (j : I → D) (i : I) (x : X.Leg i) (y : Y.Leg i) :=
    (if t = i then P (∏ k, b (j k)) else 1) * b.repr (N i x y) (j i)
  refine ⟨M, fun x => ?_⟩
  have hx := LinearMap.congr_fun hP (X.coeff x)
  change P (algebraMap K L (X.coeff x)) = X.coeff x at hx
  have heq := hN x
  change algebraMap K L (X.coeff x) =
    ∑ y, algebraMap K L (Y.coeff y) * ∏ i, N i (x i) (y i) at heq
  rw [← hx, heq, map_sum]
  have hterm (y : ∀ i, Y.Leg i) := retract_prod b P (fun i => N i (x i) (y i))
  simp_rw [retract_mul, hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro y _
  simp only [M, Finset.prod_mul_distrib, Fintype.prod_ite_eq]

/-- A restriction after a finite field extension descends at a uniform
cost of at most the extension degree to the number of sites. -/
theorem le_nat_mul_of_finite_baseChange [Nonempty I] [FiniteDimensional K L]
    {X Y : TensorClass.{v} I K}
    (h : mapScalars (algebraMap K L) X ≤ mapScalars (algebraMap K L) Y) :
    X ≤ ((Module.finrank K L ^ Fintype.card I : ℕ) : TensorClass.{v} I K) * Y := by
  classical
  induction X using Quotient.inductionOn with | _ X
  induction Y using Quotient.inductionOn with | _ Y
  change (X.mapScalars (algebraMap K L)).Restricts (Y.mapScalars (algebraMap K L)) at h
  obtain ⟨M, hM⟩ := descend_coefficients h
  let W := I → Fin (Module.finrank K L)
  let A := ULift.{v} (Fin (Fintype.card W))
  let e : A ≃ W := Equiv.ulift.trans (Fintype.equivFin W).symm
  have hc : X.Restricts ((Raw.diagonal I K A).mul Y) := by
    apply Raw.restricts_diagonal_mul_of_coefficients
    refine ⟨fun a => M (e a), fun x => ?_⟩
    rw [hM]
    exact (e.sum_comp _).symm
  change ofRaw X ≤ _ * ofRaw Y
  simpa only [ofRaw_mul, ofRaw_diagonal_eq_natCast, A, W, Fintype.card_ulift,
    Fintype.card_fin, Fintype.card_fun] using ofRaw_le_iff.mpr hc

/-- Every ground spectral point respects restrictions between ground tensors
established over a finite extension. The degree cost is independent of the
power, and therefore disappears after taking roots. -/
theorem spectral_le_of_finite_baseChange [Nonempty I] [FiniteDimensional K L]
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X Y : TensorClass.{v} I K}
    (h : mapScalars (algebraMap K L) X ≤ mapScalars (algebraMap K L) Y) :
    φ.val X ≤ φ.val Y := by
  let ψ := normalizedSpectrum.toRingHom φ
  let C := Module.finrank K L ^ Fintype.card I
  have hpow (n : ℕ) : mapScalars (algebraMap K L) (X ^ n) ≤ mapScalars (algebraMap K L) (Y ^ n) := by
    simp only [map_pow]
    induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ] using mul_mono ih h
  apply nnreal_le_of_pow_le_polynomial_mul_pow C
  intro n hn
  have hh : ψ (X ^ n) ≤ ψ ((C : TensorClass.{v} I K) * Y ^ n) :=
    φ.property.2.2.2.2 _ _ (le_nat_mul_of_finite_baseChange (hpow n))
  rw [map_mul, map_pow, map_pow, map_natCast] at hh
  have hC : C ≤ (n + 1) ^ C :=
    C.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SubadditiveSpectralBound.lean
section

/-!
# Ordinary sums at the diagonal exponent

A multiplicative subadditive evaluation bounded by `n^p` on the positive
naturals satisfies the corresponding finite-sum bound with coefficient
`L^p`. In each power of the sum there are polynomially many exponent profiles.
Each multinomial coefficient costs at most `(L^p)^m`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset
open scoped NNReal

variable {A ι : Type*} [CommSemiring A] [Fintype ι] [Nonempty ι]
variable (v : A →* ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
  (hadd : ∀ x y, v (x + y) ≤ v x + v y)
  (hnat : ∀ n : ℕ, 0 < n → v (n : A) ≤ (n : ℝ≥0) ^ p)

omit [Nonempty ι] in
include hp hnat in
private theorem spectralMonomial_le (x : ι → A) {B : ℝ≥0} (hx : ∀ i, v (x i) ≤ B)
    {m : ℕ} {k : ι → ℕ} (hdeg : ∑ i, k i = m)
    (hcoeff : Nat.multinomial univ k ≤ Fintype.card ι ^ m) :
    v ((Nat.multinomial univ k : A) * ∏ i, (x i) ^ k i) ≤
      ((Fintype.card ι : ℝ≥0) ^ p * B) ^ m := by
  have hc := hnat _ (Nat.multinomial_pos univ k)
  have hcoef' : (Nat.multinomial univ k : ℝ≥0) ≤ (Fintype.card ι : ℝ≥0) ^ m := by
    exact_mod_cast hcoeff
  have hpow : ((Fintype.card ι : ℝ≥0) ^ m) ^ p = ((Fintype.card ι : ℝ≥0) ^ p)^m := by
    rw [← NNReal.rpow_natCast_mul, mul_comm (m : ℝ) p, NNReal.rpow_mul_natCast]
  have hprod : ∏ i, (v (x i)) ^ k i ≤ B ^ m := calc
    _ ≤ ∏ i, B ^ k i := Finset.prod_le_prod fun i _ => by gcongr; exact hx i
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [map_mul, map_prod, map_pow, mul_pow]
  exact mul_le_mul' (hc.trans ((NNReal.rpow_le_rpow hcoef' hp).trans_eq hpow)) hprod

include hp hadd hnat in
/-- A multiplicative subadditive evaluation pays at most the diagonal price
times the greatest summand value in every nonempty finite sum. -/
theorem subadditiveSpectral_sum_le (x : ι → A) {B : ℝ≥0} (hx : ∀ i, v (x i) ≤ B) :
    v (∑ i, x i) ≤ (Fintype.card ι : ℝ≥0) ^ p * B := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card ι)
  intro m _
  let profiles := (univ : Finset ι).piAntidiag m
  let term (k : ι → ℕ) := (Nat.multinomial univ k : A) * ∏ i, (x i)^k i
  have hcard : (profiles.card : ℝ≥0) ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι := by
    exact_mod_cast degreeProfiles_card_le (ι := ι) m
  calc
    v (∑ i, x i) ^ m = v (∑ k ∈ profiles, term k) := by
      rw [← map_pow, Finset.sum_pow_eq_sum_piAntidiag]
    _ ≤ ∑ k ∈ profiles, v (term k) :=
      Finset.le_sum_nonempty_of_subadditive v hadd (degreeProfiles_nonempty (ι := ι) m) term
    _ ≤ ∑ _k ∈ profiles, ((Fintype.card ι : ℝ≥0) ^ p * B) ^ m := by
      apply Finset.sum_le_sum
      intro k hk
      exact spectralMonomial_le v hp hnat x hx (Finset.mem_piAntidiag.mp hk).1
        (multinomial_le_wordCount hk)
    _ = (profiles.card : ℝ≥0) * ((Fintype.card ι : ℝ≥0) ^ p * B) ^ m := by simp
    _ ≤ _ := by gcongr

include hp hadd hnat in
/-- The binary case of the exact finite-sum bound. -/
theorem subadditiveSpectral_add_le (a b : A) :
    v (a + b) ≤ (2 : ℝ≥0) ^ p * max (v a) (v b) := by
  have h := subadditiveSpectral_sum_le v hp hadd hnat ![a, b] (B := max (v a) (v b)) (by
    intro i
    fin_cases i <;> simp)
  simpa [Fin.sum_univ_two] using h

include hp hadd hnat in
/-- Taking logarithms selects a positive summand at the diagonal price
`p * log₂ L`, including the case of a vanishing diagonal exponent. -/
theorem subadditiveSpectral_exists_logb_summand (x : ι → A) (hs : 0 < v (∑ i, x i)) :
    ∃ i, 0 < v (x i) ∧ Real.logb 2 (v (∑ j, x j)) ≤
      Real.logb 2 (v (x i)) + p * Real.logb 2 (Fintype.card ι) := by
  classical
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (x j)
  have h := subadditiveSpectral_sum_le v hp hadd hnat x hi
  have hi' : 0 < v (x i) := pos_of_mul_pos_right (hs.trans_le h) (by positivity)
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have h' : (v (∑ j, x j) : ℝ) ≤ (Fintype.card ι : ℝ) ^ p * (v (x i) : ℝ) := by
    exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hs) h'
  rw [Real.logb_mul (Real.rpow_pos_of_pos hcard _).ne' (by exact_mod_cast hi'.ne'),
    Real.logb_rpow_eq_mul_logb_of_pos hcard, add_comm] at hlog
  exact ⟨i, hi', hlog⟩

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectralNormalization.lean
section

/-! # Normalized spectral evaluations on a subset of sites

A multiplicative subadditive evaluation monotone under inclusion of summands
becomes additive after taking the reciprocal diagonal power. This gives the
normalization on a subset of positive diameter in the manuscript.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset
open scoped NNReal

variable {A : Type*} [CommSemiring A] (v : A →* ℝ≥0) {p : ℝ} (hp : 0 < p)
  (hnat : ∀ n : ℕ, 0 < n → v (n : A) = (n : ℝ≥0) ^ p)

/-- Reciprocal diagonal power on a subset of positive diagonal price. -/
noncomputable def normalizeSpectral (p : ℝ) : A →* ℝ≥0 := (NNReal.rpowMonoidHom p⁻¹).comp v

include hp hnat in
private theorem normalizeSpectral_natCast (n : ℕ) (hn : 0 < n) :
    normalizeSpectral v p (n : A) = (n : ℝ≥0) := by
  change v (n : A) ^ p⁻¹ = _
  rw [hnat n hn, ← NNReal.rpow_mul, mul_inv_cancel₀ hp.ne', NNReal.rpow_one]

include hp hnat in
/-- The reciprocal power of a multiplicative, subadditive evaluation whose
value increases on adjoining direct summands is additive. -/
theorem normalizeSpectral_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (hadd : ∀ x y, v (x + y) ≤ v x + v y) (hsub : ∀ x y, v x ≤ v (x + y)) (x : ι → A) :
    normalizeSpectral v p (∑ i, x i) = ∑ i, normalizeSpectral v p (x i) := by
  classical
  let w := normalizeSpectral v p
  let a := ∑ i, x i
  let b := ∑ i, w (x i)
  have hw (z : A) : w z ^ p = v z := by
    change (v z ^ p⁻¹) ^ p = v z
    rw [← NNReal.rpow_mul, inv_mul_cancel₀ hp.ne', NNReal.rpow_one]
  have hpow (m : ℕ) : v a ^ m ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι * (b ^ p)^m ∧
      b^m ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι * (w a)^m := by
    let J := (univ : Finset ι).piAntidiag m
    let t (k : ι → ℕ) : A := (Nat.multinomial univ k : A) * ∏ i, (x i)^(k i)
    have ha : a ^ m = ∑ k ∈ J, t k := Finset.sum_pow_eq_sum_piAntidiag univ x m
    have hb : b ^ m = ∑ k ∈ J, w (t k) := by
      dsimp only [b]
      rw [Finset.sum_pow_eq_sum_piAntidiag]
      apply Finset.sum_congr rfl
      intro k _
      simp only [t, map_mul, map_prod, map_pow]
      rw [show w (Nat.multinomial univ k : A) = (Nat.multinomial univ k : ℝ≥0) from
        normalizeSpectral_natCast v hp hnat _ (Nat.multinomial_pos univ k)]
    have hcard : (J.card : ℝ≥0) ≤ ((m : ℝ≥0) + 1)^Fintype.card ι := by
      exact_mod_cast degreeProfiles_card_le (ι := ι) m
    constructor
    · have hterm (k : ι → ℕ) (hk : k ∈ J) : v (t k) ≤ (b ^ p)^m := by
        rw [← hw, ← NNReal.rpow_mul_natCast, mul_comm p (m : ℝ), NNReal.rpow_natCast_mul]
        apply NNReal.rpow_le_rpow _ hp.le
        rw [hb]
        exact Finset.single_le_sum (f := fun j => w (t j)) (fun _ _ => by positivity) hk
      rw [← map_pow, ha]
      calc
        v (∑ k ∈ J, t k) ≤ ∑ k ∈ J, v (t k) :=
          Finset.le_sum_nonempty_of_subadditive v hadd (degreeProfiles_nonempty m) t
        _ ≤ ∑ _k ∈ J, (b^p)^m := sum_le_sum hterm
        _ = (J.card : ℝ≥0) * (b^p)^m := by simp
        _ ≤ _ := by gcongr
    · have hterm (k : ι → ℕ) (hk : k ∈ J) : w (t k) ≤ (w a)^m := by
        rw [← map_pow, ha, ← J.add_sum_erase t hk]
        exact NNReal.rpow_le_rpow (hsub _ _) (inv_nonneg.mpr hp.le)
      rw [hb]
      calc
        ∑ k ∈ J, w (t k) ≤ ∑ _k ∈ J, (w a)^m := sum_le_sum hterm
        _ = (J.card : ℝ≥0) * (w a)^m := by simp
        _ ≤ _ := by gcongr
  change w a = b
  apply le_antisymm
  · apply (NNReal.rpow_le_rpow_iff hp).mp
    rw [hw]
    exact nnreal_le_of_pow_le_polynomial_mul_pow _ fun m _ => (hpow m).1
  · exact nnreal_le_of_pow_le_polynomial_mul_pow _ fun m _ => (hpow m).2

include hp hnat in
/-- Normalization produces the semiring homomorphism of the restricted
spectrum when the evaluation vanishes at zero. -/
noncomputable def normalizeSpectralHom (hzero : v 0 = 0)
    (hadd : ∀ x y, v (x + y) ≤ v x + v y) (hsub : ∀ x y, v x ≤ v (x + y)) : A →+* ℝ≥0 where
  __ := normalizeSpectral v p
  map_zero' := by
    change v 0 ^ p⁻¹ = 0
    rw [hzero, NNReal.zero_rpow (inv_ne_zero hp.ne')]
  map_add' a b := by
    simpa [Fin.sum_univ_two] using normalizeSpectral_sum v hp hnat hadd hsub ![a, b]

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SubsetPriceOrdinary.lean
section

/-! # Ordinary sums priced by the diagonal of their support

Adjoining trivial slots preserves tensor products. A direct sum formed only
on the occupied sites restricts from the ambient direct sum. The induced
multiplicative evaluation is therefore subadditive. The polynomially many
multinomial profiles in high powers turn this subadditivity into the sharp
logarithmic cost involving the binary diagonal on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators NNReal

namespace SiteTensor

universe v
variable {S O K : Type*} [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]

/-- Append scalar slots to each representative of a tensor class. -/
def withTrivialHom (O : Type*) [Fintype O] :
    TensorClass.{v} S K →* TensorClass.{v} (S ⊕ O) K where
  toFun := Quotient.map (Raw.withTrivial O) (fun _ _ h =>
    ⟨Raw.withTrivial_restricts O h.1, Raw.withTrivial_restricts O h.2⟩)
  map_one' := ofRaw_eq_iff.mpr (Raw.withTrivial_one_equivalent O)
  map_mul' X Y := Quotient.inductionOn₂ X Y fun x y =>
    ofRaw_eq_iff.mpr (Raw.withTrivial_mul_equivalent O x y)

theorem withTrivialHom_mono : Monotone (withTrivialHom (S := S) (K := K) O) := by
  intro X Y
  exact Quotient.inductionOn₂ X Y (fun _ _ => Raw.withTrivial_restricts O)

theorem withTrivialHom_add_le (X Y : TensorClass.{v} S K) :
    withTrivialHom O (X + Y) ≤ withTrivialHom O X + withTrivialHom O Y :=
  Quotient.inductionOn₂ X Y (Raw.withTrivial_add_restricts O)

@[simp] theorem withTrivialHom_zero :
    withTrivialHom O (0 : TensorClass.{v} S K) = 0 :=
  (ofRaw_eq_zero_iff _).mpr rfl

/-- The natural number in the smaller semiring becomes the corresponding
diagonal on the occupied sites in the ambient semiring. -/
theorem withTrivialHom_natCast (n : ℕ) :
    withTrivialHom O (n : TensorClass.{0} S K) = supportDiagonalHom S O K n := by
  rw [← ofRaw_diagonal_fin_eq_natCast S K n]
  rfl

section Field
variable {F : Type*} [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) F → _ → Prop))
variable {A : S → Type} [∀ s, Fintype (A s)]

/-- Equation `price-ordinary` for an ambient point on `S ⊔ O` evaluated on
tensors supported on `S`. The coefficient of `log₂ |J|` is the same price
evaluated at the binary diagonal supported on `S`. -/
theorem subset_ordinary_sum_logb_le {J : Type*} [Fintype J] (T : J → (∀ s, A s) → F)
    (hsum : ∑ j, T j ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    let H := fun X : TensorClass.{0} (S ⊕ O) F => c * Real.logb 2 (φ.val X)
    ∃ j, T j ≠ 0 ∧ H (withTrivialHom O (ofCoeffs (∑ k, T k))) ≤
      H (withTrivialHom O (ofCoeffs (T j))) +
        H (ofRaw (Raw.supportDiagonal S O F (Fin 2))) * Real.logb 2 (Fintype.card J) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl _ => simp at hsum
  | inr _ =>
    let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (withTrivialHom (S := S) O)
    have hmono : Monotone v := fun _ _ h => φ.2.2.2.2.2 _ _ (withTrivialHom_mono h)
    have hadd (x y : TensorClass.{0} S F) : v (x + y) ≤ v x + v y := by
      change φ.val (withTrivialHom O (x + y)) ≤ _
      exact (φ.2.2.2.2.2 _ _ (withTrivialHom_add_le x y)).trans_eq (φ.2.2.2.1 _ _)
    have hnat {a b : ℕ} (_ : 0 < a) (h : a ≤ b) : v (a : TensorClass.{0} S F) ≤ v b := by
      change φ.val (withTrivialHom O _) ≤ φ.val (withTrivialHom O _)
      rw [withTrivialHom_natCast, withTrivialHom_natCast]
      exact φ.2.2.2.2.2 _ _ (supportDiagonalHom_mono S O F h)
    have hpos : 0 < v (ofCoeffs (∑ j, T j)) := by
      have h := hmono (show (1 : TensorClass.{0} S F) ≤ ofCoeffs (∑ j, T j) from
        ofRaw_le_iff.mpr (Crossing.unit_restricts_of_nonzero hsum))
      exact zero_lt_one.trans_le ((map_one v) ▸ h)
    have hs := hmono (ordinary_sum_le T)
    obtain ⟨j, hj, hbound⟩ := subadditiveSpectral_exists_logb_summand v
      (spectral_natCast_logb_nonneg v hnat 2 (by norm_num)) hadd
      (fun n hn => (spectral_natCast_eq_rpow v hnat n hn).le) (fun k => ofCoeffs (T k)) (hpos.trans_le hs)
    have hbj := (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast hpos) (by exact_mod_cast hs)).trans hbound
    have hdiag : v ((2 : ℕ) : TensorClass S F) = φ.val (ofRaw (Raw.supportDiagonal S O F (Fin 2))) :=
      congrArg φ.val (withTrivialHom_natCast (S := S) (O := O) (K := F) 2)
    rw [hdiag] at hbj
    refine ⟨j, ?_, ?_⟩
    · intro hz
      rw [hz, ofCoeffs_zero] at hj
      have hv0 : v 0 = 0 := (congrArg φ.val withTrivialHom_zero).trans φ.2.1
      simp [hv0] at hj
    · exact (mul_le_mul_of_nonneg_left hbj hc).trans_eq (by rw [mul_add, ← mul_assoc]; rfl)

/-- A zero price for the binary support diagonal forces the price of every
tensor on the support to vanish, since each tensor is bounded by a finite
diagonal. -/
theorem subset_log_price_eq_zero_of_diagonal
    (hδ : Real.logb 2 (φ.val (ofRaw (Raw.supportDiagonal S O F (Fin 2)))) = 0)
    (X : TensorClass.{0} S F) :
    Real.logb 2 (φ.val (withTrivialHom O X)) = 0 := by
  by_cases hx : X = 0
  · simp [hx, φ.property.1]
  obtain ⟨n, hn⟩ := exists_le_natCast X
  have hn' : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    exact hx (le_antisymm (by simpa [h0] using hn) (zero_le_tensor _))
  have hlow := φ.property.2.2.2.2 _ _ (withTrivialHom_mono (O := O) (one_le_of_ne_zero hx))
  simp only [map_one, φ.property.2.1] at hlow
  have hhi := φ.property.2.2.2.2 _ _ (withTrivialHom_mono (O := O) hn)
  rw [withTrivialHom_natCast] at hhi
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast zero_lt_one.trans_le hlow) (by exact_mod_cast hhi)
  have hd := supportDiagonal_log_price S O F φ hn'
  rw [hδ, zero_mul] at hd
  exact le_antisymm (hlog.trans_eq hd) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hlow))

end Field
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SubsetNormalizedPoint.lean
section

/-!
# The spectral point on a noncollapsed subset of sites

For an ambient spectral point, extending tensors on the occupied sites by
scalar slots gives a multiplicative evaluation. The reciprocal power of its
binary diagonal exponent is a normalized spectral point on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open Real
open scoped NNReal
noncomputable section

variable {S O K : Type*} [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) K → _ → Prop))

/-- The binary diagonal price on the occupied sites in units of the ambient price. -/
def subsetDiagonalExponent : ℝ := logb 2 (φ.val (ofRaw (Raw.supportDiagonal S O K (Fin 2))))

/-- Normalizing an ambient point on the sites `S` gives a spectral point
on the tensor semiring of `S`. -/
def normalizedSubsetPoint (hp : 0 < subsetDiagonalExponent φ) :
    normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S K → _ → Prop) := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (withTrivialHom (S := S) O)
  have hm : Monotone v := fun _ _ h => φ.2.2.2.2.2 _ _ (withTrivialHom_mono h)
  have hn {a b : ℕ} (_ : 0 < a) (h : a ≤ b) : v (a : TensorClass.{0} S K) ≤ v b := by
    apply hm
    rw [← ofRaw_diagonal_fin_eq_natCast S K a, ← ofRaw_diagonal_fin_eq_natCast S K b]
    exact Raw.diagonal_restricts_of_embedding S K (Fin.castLEEmb h)
  have hdiag : logb 2 (v 2) = subsetDiagonalExponent φ := congrArg (fun z => logb 2 (φ.val z))
    (withTrivialHom_natCast (S := S) (O := O) (K := K) 2)
  let F : TensorClass.{0} S K →+* ℝ≥0 := normalizeSpectralHom v hp (fun n hn' => by
    rw [← hdiag]; exact spectral_natCast_eq_rpow v hn n hn')
    ((congrArg φ.val withTrivialHom_zero).trans φ.2.1)
    (fun x y => (φ.2.2.2.2.2 _ _ (withTrivialHom_add_le x y)).trans_eq (φ.2.2.2.1 _ _))
    (fun x y => hm (by simpa only [add_zero] using add_mono (le_refl x) (zero_le_tensor y)))
  exact ⟨F, map_zero F, map_one F, map_add F, map_mul F, fun _ _ h =>
    NNReal.rpow_le_rpow (hm h) (inv_nonneg.mpr hp.le)⟩

theorem normalizedSubsetPoint_apply (hp : 0 < subsetDiagonalExponent φ) (X : TensorClass.{0} S K) :
    (normalizedSubsetPoint φ hp).val X =
      φ.val (withTrivialHom O X) ^ (subsetDiagonalExponent φ)⁻¹ := rfl

/-- The ambient price pulled back to `S` is the price of the binary diagonal
on `S` times the logarithm of the normalized subset point. -/
theorem normalizedSubsetPoint_price (hp : 0 < subsetDiagonalExponent φ)
    (X : TensorClass.{0} S K) (c : ℝ) :
    c * logb 2 (φ.val (withTrivialHom O X)) =
      (c * subsetDiagonalExponent φ) * logb 2 ((normalizedSubsetPoint φ hp).val X) := by
  rw [normalizedSubsetPoint_apply, NNReal.coe_rpow]
  by_cases hz : φ.val (withTrivialHom O X) = 0
  · simp [hz, Real.zero_rpow (inv_ne_zero hp.ne')]
  have hpos : 0 < (φ.val (withTrivialHom O X) : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr hz)
  rw [Real.logb_rpow_eq_mul_logb_of_pos hpos]
  field_simp

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteRestrictionBridge.lean
section

/-!
# Restriction at the common site and the two private site families

A tensor with a distinguished site and two private site families is a tensor on
their disjoint union. This identifies the two matrix descriptions of tensor restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section

universe u v

/-- The common site, followed by the two families of private sites. -/
abbrev BookSite (B C : Type*) := Unit ⊕ (B ⊕ C)

/-- The basis at each site, with no grouping of private sites. -/
def bookLeg {B C : Type*} (U : Type u) (X : B → Type u) (Y : C → Type u) :
    BookSite B C → Type u
  | .inl _ => U
  | .inr (.inl b) => X b
  | .inr (.inr c) => Y c

instance {B C : Type*} {U : Type u} {X : B → Type u} {Y : C → Type u}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] :
    ∀ i, Fintype (bookLeg U X Y i)
  | .inl _ => inferInstanceAs (Fintype U)
  | .inr (.inl b) => inferInstanceAs (Fintype (X b))
  | .inr (.inr c) => inferInstanceAs (Fintype (Y c))

variable {K B C : Type*}
variable {U : Type u} {X : B → Type u} {Y : C → Type u}
variable {U' : Type v} {X' : B → Type v} {Y' : C → Type v}

/-- Writing a site assignment as its common coordinate and its two families of
private coordinates. -/
def bookCoordinates : (∀ i, bookLeg U X Y i) ≃ U × (∀ b, X b) × (∀ c, Y c) where
  toFun x := (x (.inl ()), fun b => x (.inr (.inl b)), fun c => x (.inr (.inr c)))
  invFun x
    | .inl _ => x.1
    | .inr (.inl b) => x.2.1 b
    | .inr (.inr c) => x.2.2 c
  left_inv := by intro x; funext i; rcases i with _ | b | c <;> rfl
  right_inv := by rintro ⟨u, x, y⟩; rfl

/-- Interpret grouped coefficient arguments as a tensor on the full site set. -/
def bookTensor (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (x : ∀ i, bookLeg U X Y i) : K :=
  T (bookCoordinates x).1 (bookCoordinates x).2.1 (bookCoordinates x).2.2

variable [CommSemiring K] [Fintype B] [Fintype C]
  [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

local instance (priority := 4000) {A : Type*} : DecidableEq A := Classical.decEq A

private theorem bookRestriction_sum (M : ∀ i, bookLeg U' X' Y' i → bookLeg U X Y i → K)
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (x : ∀ i, bookLeg U' X' Y' i) :
    (∑ a, bookTensor T a * ∏ i, M i (x i) (a i)) = Tensor.restrict (M (.inl ()))
      (fun y' y => ∏ b, M (.inr (.inl b)) (y' b) (y b))
      (fun z' z => ∏ c, M (.inr (.inr c)) (z' c) (z c)) T
      (bookCoordinates x).1 (bookCoordinates x).2.1 (bookCoordinates x).2.2 := by
  let e := bookCoordinates (U := U) (X := X) (Y := Y)
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, Fintype.prod_sum_type, Fintype.prod_unique,
    Tensor.restrict, bookTensor, e, bookCoordinates, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ac_rfl

/-- Separate site matrices are equivalent to the restriction preorder on arbitrary
site-indexed tensors, in either direction. -/
theorem siteRestriction_iff_isRestriction
    (T : Tensor K U' (∀ b, X' b) (∀ c, Y' c)) (S : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    SiteRestriction T S ↔ Crossing.IsRestriction (bookTensor T) (bookTensor S) := by
  constructor
  · rintro ⟨A, L, R, rfl⟩
    let M : ∀ i, bookLeg U' X' Y' i → bookLeg U X Y i → K
      | .inl _ => A
      | .inr (.inl b) => L b
      | .inr (.inr c) => R c
    exact ⟨M, fun x => (bookRestriction_sum M S x).symm⟩
  · rintro ⟨M, hM⟩
    refine ⟨M (.inl ()), fun b => M (.inr (.inl b)), fun c => M (.inr (.inr c)), ?_⟩
    funext u x y
    let a := bookCoordinates.symm (u, x, y)
    exact (hM a).trans (bookRestriction_sum M S a)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookRaw.lean
section

/-! # Book-site coordinates as a finite tensor format -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation
open scoped Classical

universe u v

variable {K B C : Type*}
  {U : Type u} {X : B → Type u} {Y : C → Type u}
  {U' : Type u} {X' : B → Type u} {Y' : C → Type u}
  [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
  [Fintype U'] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y' c)]

/-- The finite tensor on the entire book site set, with its format recorded. -/
def bookRaw (T : Tensor K U (∀ b, X b) (∀ c, Y c)) : SiteTensor.Raw (BookSite B C) K :=
  ⟨bookLeg U X Y, inferInstance, bookTensor T⟩

/-- Passing to the raw format preserves the exact coefficient tensor's
nonvanishing. -/
theorem bookRaw_coeff_ne_zero_iff [Zero K] (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    (bookRaw T).coeff ≠ 0 ↔ T ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext u x y
    exact congrFun h (bookCoordinates.symm (u, x, y))
  · rintro rfl
    rfl

/-- Book-site restrictions are precisely restrictions in the full finite tensor format. -/
theorem bookRaw_restricts_iff [CommSemiring K] [Fintype B] [Fintype C]
    (T : Tensor K U' (∀ b, X' b) (∀ c, Y' c)) (S : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    (bookRaw T).Restricts (bookRaw S) ↔ SiteRestriction T S :=
  (siteRestriction_iff_isRestriction T S).symm

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/StretchClassSum.lean
section

/-! # Applying a coefficient sum estimate to a sum of restriction classes

An ordinary sum of classes may initially use any representative of its target.
Transfer the local maps to the diagonal-times-private representative, discard its
zero images, and remove the one-dimensional auxiliary slots. This produces a sum
of actual coefficient tensors in the fixed format of the stretch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

namespace SiteTensor

variable {K : Type*} [Field K] {B C O U : Type} [Fintype B] [Fintype C] [Fintype O] [Fintype U]
  {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- Realize nonzero summands in the chosen book coordinates, including when the
original restriction used all the auxiliary sites. -/
theorem ClassOrdinarySum.in_book_format
    {A : NonzeroProduct.{0} (BookSite B C ⊕ O) K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum A L Z) (S : Tensor K U (∀ b, X b) (∀ c, Y c))
    (hA : ofRaw (Raw.withTrivial O (bookRaw S)) = classOfProduct A) :
    ∃ N : ℕ, 0 < N ∧ N ≤ L ∧ ∃ T : Fin N → Tensor K U (∀ b, X b) (∀ c, Y c),
      S = ∑ j, T j ∧
      ∀ j, T j ≠ 0 ∧ ∃ l, ofRaw (Raw.withTrivial O (bookRaw (T j))) ≤ classOfProduct (Z l) := by
  let R := Raw.withTrivial O (bookRaw S)
  let e : (∀ i, R.Leg i) ≃ U × (∀ b, X b) × (∀ c, Y c) :=
    (Raw.withTrivialIndex O (bookRaw S)).trans bookCoordinates
  obtain ⟨N, hN, hNL, t, he, ht⟩ := hs.nonzero_in_format R hA
  let T (j : Fin N) (u : U) (x : ∀ b, X b) (y : ∀ c, Y c) := t j (e.symm (u, x, y))
  have hraw (j : Fin N) : Raw.withTrivial O (bookRaw (T j)) = { R with coeff := t j } := by
    have h : (Raw.withTrivial O (bookRaw (T j))).coeff = t j := by
      funext q
      change t j (e.symm (e q)) = t j q
      exact congrArg (t j) (e.symm_apply_apply q)
    exact congrArg (fun f : (∀ i, R.Leg i) → K => { R with coeff := f }) h
  refine ⟨N, hN, hNL, T, ?_, fun j => ?_⟩
  · funext u x y
    have hx := congrFun he (e.symm (u, x, y))
    change S (e (e.symm (u, x, y))).1 (e (e.symm (u, x, y))).2.1 (e (e.symm (u, x, y))).2.2 = _ at hx
    simpa only [e.apply_symm_apply, Finset.sum_apply, T] using hx
  · refine ⟨fun h => (ht j).1 ?_, ?_⟩
    · funext q
      have hq := congrFun (congrFun (congrFun h (e q).1) (e q).2.1) (e q).2.2
      change t j (e.symm (e q)) = 0 at hq
      change t j q = 0
      simpa only [Equiv.symm_apply_apply] using hq
    · rw [hraw]
      exact (ht j).2

/-- Carry a finite coefficient estimate to any ordinary sum in the nonzero class
monoid. The coefficient functional `p` agrees with `h` on the nonzero classes in
this format. The constant `d` is the coefficient of `log₂ L` in the estimate. -/
theorem ClassOrdinarySum.exists_selected_of_book_format
    {A : NonzeroProduct.{0} (BookSite B C ⊕ O) K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum A L Z) (S : Tensor K U (∀ b, X b) (∀ c, Y c))
    (hA : ofRaw (Raw.withTrivial O (bookRaw S)) = classOfProduct A)
    (h : NonzeroProduct.{0} (BookSite B C ⊕ O) K → ℝ)
    (hmono : ∀ {x y}, classOfProduct x ≤ classOfProduct y → h x ≤ h y)
    (p : Tensor K U (∀ b, X b) (∀ c, Y c) → ℝ)
    (hprice : ∀ T t, ofRaw (Raw.withTrivial O (bookRaw T)) = classOfProduct t → p T = h t)
    {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ N : ℕ, 0 < N → ∀ T : Fin N → Tensor K U (∀ b, X b) (∀ c, Y c),
      (∀ j, T j ≠ 0) → S = ∑ j, T j → ∃ j, p S ≤ p (T j) + d * Real.logb 2 N) :
    ∃ l, h A ≤ h (Z l) + d * Real.logb 2 L := by
  obtain ⟨N, hN, hNL, T, hsum, hT⟩ := hs.in_book_format S hA
  obtain ⟨j, hj⟩ := hbound N hN T (fun i => (hT i).1) hsum
  let r := Raw.withTrivial O (bookRaw (T j))
  have hnz : r.coeff ≠ 0 := by
    intro hz
    apply (hT j).1
    funext u x y
    exact congrFun hz ((Raw.withTrivialIndex O (bookRaw (T j))).symm (bookCoordinates.symm (u, x, y)))
  let z : NonzeroProduct.{0} (BookSite B C ⊕ O) K := Additive.ofMul ⟨ofRaw r,
    fun hz => hnz ((ofRaw_eq_zero_iff r).mp hz)⟩
  obtain ⟨l, hl⟩ := (hT j).2
  refine ⟨l, ?_⟩
  rw [hprice S A hA, hprice (T j) z rfl] at hj
  refine hj.trans (add_le_add (hmono (x := z) (y := Z l) hl) (mul_le_mul_of_nonneg_left ?_ hd))
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hN) (by exact_mod_cast hNL)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StretchProducts.lean
section

/-! # Pricing the independent diagonals

The common target and the restriction produced by the permutation stretch factor
into private tensors and diagonals. All changes in the order of coordinates
take place separately at each original site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

namespace SitePriceEval

/-- Sitewise tensor product in the common-site/two-family coordinates. -/
def splitProduct {U V : Type} {X X' : B → Type} {Y Y' : C → Type}
    (A : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)) :
    Tensor K (U × V) (∀ b, X b × X' b) (∀ c, Y c × Y' c) :=
  fun u x y => A u.1 (fun b => (x b).1) (fun c => (y c).1) *
    S u.2 (fun b => (x b).2) (fun c => (y c).2)

/-- Additivity of log price on binary products of nonzero tensors. -/
def BinaryProductAdditive (p : SitePriceEval K B C) : Prop :=
  ∀ {U V : Type} {X X' : B → Type} {Y Y' : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]
    (A : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)),
    A ≠ 0 → S ≠ 0 → p.value (splitProduct A S) = p.value A + p.value S

/-- Finite product additivity in the power coordinates used for product words. -/
def WordProductAdditive (p : SitePriceEval K B C) : Prop :=
  ∀ {J L U : Type} {X : B → Type} {Y : C → Type} [Fintype J] [DecidableEq J] [Fintype U]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : L → Tensor K U (∀ b, X b) (∀ c, Y c)), (∀ l, T l ≠ 0) → ∀ s : J → L,
    p.value (PermutationControl.wordProduct T s) = ∑ j, p.value (T (s j))

/-- A change of basis labels separately at every site preserves any monotone price. -/
theorem value_reindex (p : SitePriceEval K B C)
    {U V : Type} {X X' : B → Type} {Y Y' : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]
    {A : Tensor K U (∀ b, X b) (∀ c, Y c)} {S : Tensor K V (∀ b, X' b) (∀ c, Y' c)}
    (e : U ≃ V) (l : ∀ b, X b ≃ X' b) (r : ∀ c, Y c ≃ Y' c)
    (h : ∀ u x y, A u x y = S (e u) (fun b => l b (x b)) (fun c => r c (y c))) :
    p.value A = p.value S := by
  apply le_antisymm
  · apply p.mono
    have ha : A = Tensor.pullback e (fun x b => l b (x b)) (fun y c => r c (y c)) S :=
      funext fun u => funext fun x => funext fun y => h u x y
    rw [ha]
    exact siteRestriction_pullback _ (fun b => l b) (fun c => r c) _
  · apply p.mono
    have hs : S = Tensor.pullback e.symm (fun x b => (l b).symm (x b))
        (fun y c => (r c).symm (y c)) A := by
      funext v x y
      simpa only [Tensor.pullback, Equiv.apply_symm_apply] using
        (h (e.symm v) (fun b => (l b).symm (x b)) (fun c => (r c).symm (y c))).symm
    rw [hs]
    exact siteRestriction_pullback _ (fun b => (l b).symm) (fun c => (r c).symm) _

end SitePriceEval

namespace PermutationStretch

variable {R W M UB UC : Type} {X : B → Type} {Y : C → Type}

/-- A private tensor supported on the common site and the sites in `B`. -/
def placeB (C : Type) (P : UB → (∀ b, X b) → K) : Tensor K UB (∀ b, X b) (C → Unit) :=
  fun u x _ => P u x

/-- A private tensor supported on the common site and the sites in `C`. -/
def placeC (B : Type) (Q : UC → (∀ c, Y c) → K) : Tensor K UC (B → Unit) (∀ c, Y c) :=
  fun u _ y => Q u y

/-- The product of the two private tensors, omitting one-dimensional slots. -/
def joinedPrivate (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (UB × UC) (∀ b, X b) (∀ c, Y c) :=
  fun u x y => P u.1 x * Q u.2 y

/-- Diagonal on `{u} ∪ B`, with one-dimensional slots on `C`. -/
def diagB (B C W : Type) := placeB (K := K) C (diagonalCoeff (W := W) (B := B))

/-- Diagonal on `{u} ∪ C`, with one-dimensional slots on `B`. -/
def diagC (B C W : Type) := placeC (K := K) B (diagonalCoeff (W := W) (B := C))

/-- Diagonal on the union of the two sides. -/
def diagAll (B C W : Type) : Tensor K W (B → W) (C → W) :=
  fun w x y => diagonalCoeff w x * diagonalCoeff w y

/-- The shared diagonal times the two original private tensors
(`doubling-target` in the manuscript). -/
def sharedTarget (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (R × UB × UC) (∀ b, R × X b) (∀ c, R × Y c) :=
  fun u x y =>
    diagonalCoeff u.1 (fun b => (x b).1) * diagonalCoeff u.1 (fun c => (y c).1) *
      P u.2.1 (fun b => (x b).2) * Q u.2.2 (fun c => (y c).2)

omit [Fintype B] [Fintype C] in
private theorem placeB_ne_zero {P : UB → (∀ b, X b) → K} (hP : P ≠ 0) :
    placeB C P ≠ 0 := by
  intro h
  exact hP (funext fun u => funext fun x => congrFun (congrFun (congrFun h u) x) (fun _ => ()))

omit [Fintype B] [Fintype C] in
private theorem placeC_ne_zero {Q : UC → (∀ c, Y c) → K} (hQ : Q ≠ 0) :
    placeC B Q ≠ 0 := by
  intro h
  exact hQ (funext fun u => funext fun y => congrFun (congrFun (congrFun h u) (fun _ => ())) y)

omit [Fintype B] [Fintype C] in
private theorem joinedPrivate_ne_zero {P : UB → (∀ b, X b) → K} {Q : UC → (∀ c, Y c) → K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) : joinedPrivate P Q ≠ 0 := by
  contrapose! hP
  obtain ⟨v, y, hv⟩ : ∃ v y, Q v y ≠ 0 := by
    by_contra! hn
    exact hQ (funext fun v => funext (hn v))
  funext u x
  exact (mul_eq_zero.mp (congrFun (congrFun (congrFun hP (u, v)) x) y)).resolve_right hv

omit [Fintype B] in
private theorem diagonalCoeff_ne_zero [Nonempty W] :
    diagonalCoeff (K := K) (B := B) (W := W) ≠ 0 := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W›
  simpa [diagonalCoeff] using congrFun (congrFun h w) (fun _ => w)

omit [Fintype B] [Fintype C] in
private theorem diagAll_ne_zero [Nonempty W] : diagAll (K := K) B C W ≠ 0 := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W›
  simpa [diagAll, diagonalCoeff] using congrFun (congrFun (congrFun h w) (fun _ => w)) (fun _ => w)

omit [Fintype B] [Fintype C] in
theorem diagC_ne_zero [Nonempty W] : diagC (K := K) B C W ≠ 0 :=
  placeC_ne_zero diagonalCoeff_ne_zero

omit [Fintype B] in
private theorem privatePower_ne_zero [Fintype M]
    {P : UB → (∀ b, X b) → K} (hP : P ≠ 0) :
    privatePower (M := M) P ≠ 0 := by
  obtain ⟨u, x, hx⟩ : ∃ u x, P u x ≠ 0 := by
    by_contra! hn
    exact hP (funext fun u => funext (hn u))
  intro hz
  have h := congrFun (congrFun hz (fun _ => u)) (fun b _ => x b)
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ => hx)) h

omit [Fintype B] [Fintype C] in
theorem sharedTarget_ne_zero [Nonempty R]
    {P : UB → (∀ b, X b) → K} {Q : UC → (∀ c, Y c) → K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    sharedTarget (R := R) P Q ≠ 0 := by
  obtain ⟨w⟩ := ‹Nonempty R›
  intro hz
  apply joinedPrivate_ne_zero hP hQ
  funext u x y
  simpa [sharedTarget, diagonalCoeff, joinedPrivate] using
    congrFun (congrFun (congrFun hz (w, u)) (fun b => (w, x b))) (fun c => (w, y c))

variable [Fintype UB] [Fintype UC] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- The price of a product of private tensors is the sum of their prices at their
respective placements. -/
theorem value_joinedPrivate (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (joinedPrivate P Q) = p.value (placeB C P) + p.value (placeC B Q) := by
  rw [← hmul (placeB C P) (placeC B Q) (placeB_ne_zero hP) (placeC_ne_zero hQ)]
  apply p.value_reindex (Equiv.refl _) (fun b => (Equiv.prodUnique (X b) Unit).symm)
    (fun c => (Equiv.uniqueProd (Y c) Unit).symm)
  intros
  rfl

/-- Pricing the original shared diagonal times the two private tensors. -/
theorem value_sharedTarget [Fintype R] [Nonempty R] (p : SitePriceEval K B C)
    (hmul : p.BinaryProductAdditive) (P : UB → (∀ b, X b) → K)
    (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (sharedTarget (R := R) P Q) =
      p.value (diagAll (K := K) B C R) + (p.value (placeB C P) + p.value (placeC B Q)) := by
  rw [← value_joinedPrivate p hmul P Q hP hQ,
    ← hmul _ _ diagAll_ne_zero (joinedPrivate_ne_zero hP hQ)]
  congr 1
  funext u x y
  simp only [sharedTarget, SitePriceEval.splitProduct, diagAll, joinedPrivate, mul_assoc]

/-- A power of the product of private tensors, in paired power coordinates at
the common site. -/
theorem value_privatePowers [Fintype M] [DecidableEq M] (p : SitePriceEval K B C)
    (hword : p.WordProductAdditive) (P : UB → (∀ b, X b) → K)
    (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (joinedPrivate (privatePower (M := M) P) (privatePower (M := M) Q)) =
      Fintype.card M * p.value (joinedPrivate P Q) := by
  let A (_ : Unit) := joinedPrivate P Q
  let s (_ : M) := ()
  calc
    _ = p.value (PermutationControl.wordProduct A s) := by
      apply p.value_reindex (Equiv.arrowProdEquivProdArrow M (fun _ => UB) (fun _ => UC)).symm
        (fun _ => Equiv.refl _) (fun _ => Equiv.refl _)
      intro u x y
      simp only [joinedPrivate, privatePower, PermutationControl.wordProduct, A, s,
        Equiv.arrowProdEquivProdArrow_symm_apply, Equiv.refl_apply, Finset.prod_mul_distrib]
    _ = _ := by
      rw [hword A (fun _ => joinedPrivate_ne_zero hP hQ) s]
      simp [A]

/-- Regrouping power coordinates independently at each site identifies the
price of the shared power with the length times the one-copy price. -/
theorem value_sharedPower [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R]
    (p : SitePriceEval K B C) (hword : p.WordProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (sharedPower (M := M) (R := R) P Q) =
      Fintype.card M * p.value (sharedTarget (R := R) P Q) := by
  let pair (A D : Type) := (Equiv.arrowProdEquivProdArrow M (fun _ => A) (fun _ => D)).symm
  let e := ((Equiv.refl (M → R)).prodCongr (pair UB UC)).trans (pair R (UB × UC))
  let T (_ : Unit) := sharedTarget (R := R) P Q
  let s (_ : M) := ()
  calc
    _ = p.value (PermutationControl.wordProduct T s) := by
      apply p.value_reindex e (fun b => pair R (X b)) (fun c => pair R (Y c))
      rintro ⟨w, u, v⟩ x y
      exact sharedPower_eq_prod P Q w u v x y
    _ = _ := by
      rw [hword T (fun _ => sharedTarget_ne_zero hP hQ) s]
      simp [T]

/-- Pricing the four-factor restriction in the first line of
`doubling-stretched`, over any field. -/
theorem value_independent [Fintype M] [DecidableEq M] [Fintype W] [Nonempty W]
    (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive) (hword : p.WordProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (independent (M := M) (W := W) P Q) =
      Fintype.card M * p.value (joinedPrivate P Q) +
        (p.value (diagB (K := K) B C W) + p.value (diagC (K := K) B C W)) := by
  let dB := diagonalCoeff (K := K) (W := W) (B := B)
  let dC := diagonalCoeff (K := K) (W := W) (B := C)
  let P' := privatePower (M := M) P
  let Q' := privatePower (M := M) Q
  calc
    _ = p.value (SitePriceEval.splitProduct (joinedPrivate dB dC) (joinedPrivate P' Q')) := by
      apply p.value_reindex (Equiv.prodAssoc _ _ _).symm
        (fun _ => Equiv.refl _) (fun _ => Equiv.refl _)
      intro u x y
      simp only [SitePriceEval.splitProduct, joinedPrivate, independent, P', Q', dB, dC,
        Equiv.prodAssoc_symm_apply, Equiv.refl_apply, mul_assoc]
    _ = _ := by
      rw [hmul _ _ (joinedPrivate_ne_zero diagonalCoeff_ne_zero diagonalCoeff_ne_zero)
        (joinedPrivate_ne_zero (privatePower_ne_zero hP) (privatePower_ne_zero hQ)),
        value_privatePowers p hword P Q hP hQ,
        value_joinedPrivate p hmul dB dC diagonalCoeff_ne_zero diagonalCoeff_ne_zero]
      exact add_comm _ _

/-- The independent-diagonal lower bound after removing the known price of
the shared diagonal from the one-copy target. -/
theorem value_independent_eq_sharedTarget_sub [Fintype M] [DecidableEq M] [Fintype W] [Nonempty W]
    [Fintype R] [Nonempty R] (p : SitePriceEval K B C)
    (hmul : p.BinaryProductAdditive) (hword : p.WordProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    {D E : ℝ} (hd : p.value (diagAll (K := K) B C R) = D * Real.logb 2 (Fintype.card R))
    (hdB : p.value (diagB (K := K) B C W) = D * Real.logb 2 (Fintype.card W))
    (hdC : p.value (diagC (K := K) B C W) = E * Real.logb 2 (Fintype.card W)) :
    p.value (independent (M := M) (W := W) P Q) =
      Fintype.card M * (p.value (sharedTarget (R := R) P Q) - D * Real.logb 2 (Fintype.card R)) +
        (D + E) * Real.logb 2 (Fintype.card W) := by
  rw [value_independent p hmul hword P Q hP hQ, value_sharedTarget p hmul P Q hP hQ,
    value_joinedPrivate p hmul P Q hP hQ, hd, hdB, hdC]
  ring

/-- The collapsed-placement target increment (`doubling-increment`). The two
placements agree with the surviving private price, and a tensor entirely
collapsed to the common site has price zero. -/
theorem sharedTarget_increment [Fintype R] [Nonempty R] (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.BinaryProductAdditive) (hc : c.BinaryProductAdditive)
    (P : UB → (∀ i, X i) → K) (Q : UC → (∀ i, Y i) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    {D E : ℝ} (had : a.value (diagAll (K := K) B C R) = D * Real.logb 2 (Fintype.card R))
    (hbd : b.value (diagAll (K := K) B C R) = D * Real.logb 2 (Fintype.card R))
    (hcd : c.value (diagAll (K := K) B C R) = E * Real.logb 2 (Fintype.card R))
    (hbP : b.value (placeB C P) = a.value (placeB C P)) (hbQ : b.value (placeC B Q) = 0)
    (hcP : c.value (placeB C P) = 0) (hcQ : c.value (placeC B Q) = a.value (placeC B Q)) :
    b.value (sharedTarget (R := R) P Q) + c.value (sharedTarget (R := R) P Q) =
      a.value (sharedTarget (R := R) P Q) + E * Real.logb 2 (Fintype.card R) := by
  rw [value_sharedTarget a ha P Q hP hQ, value_sharedTarget b hb P Q hP hQ,
    value_sharedTarget c hc P Q hP hQ, had, hbd, hcd, hbP, hbQ, hcP, hcQ]
  ring

end PermutationStretch
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookDiagonalRaw.lean
section

/-! # Identifying the common book diagonal with the full diagonal on its sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical
open MatrixMultiplication.Foundation

section

open PermutationStretch SiteTensor

variable {K : Type*} [Field K]

/-- The center supplies a reference label for equality at every other site, so
the common book diagonal is equivalent to the standard full diagonal. -/
theorem bookRaw_diagAll_equivalent {B C W : Type} [Fintype B] [Fintype C] [Fintype W] :
    (bookRaw (diagAll (K := K) B C W)).Equivalent (Raw.diagonal (BookSite B C) K W) := by
  let e : ∀ i, bookLeg W (fun _ : B => W) (fun _ : C => W) i ≃ W
    | .inl _ => Equiv.refl _
    | .inr (.inl _) => Equiv.refl _
    | .inr (.inr _) => Equiv.refl _
  apply Raw.reindex_equivalent e
  intro (x : ∀ i, bookLeg W (fun _ : B => W) (fun _ : C => W) i)
  refine Eq.trans ?_ (Raw.diagonal_coeff_at (K := K) (Sum.inl () : BookSite B C)
    (fun i => e i (x i))).symm
  obtain ⟨⟨u, l, r⟩, rfl⟩ := bookCoordinates.symm.surjective x
  let a := bookCoordinates.symm (u, l, r)
  have h : (∀ i : BookSite B C, e i (a i) = e (.inl ()) (a (.inl ()))) ↔
      (∀ b, l b = u) ∧ (∀ c, r c = u) := by
    constructor
    · exact fun h => ⟨fun b => h (.inr (.inl b)), fun c => h (.inr (.inr c))⟩
    · rintro ⟨hb, hc⟩ (⟨⟩ | b | c)
      · rfl
      · exact hb b
      · exact hc c
  have hb : (bookRaw (diagAll (K := K) B C W)).coeff a =
      diagonalCoeff u l * diagonalCoeff u r := rfl
  dsimp only [a] at hb h
  rw [hb]
  simp only [h, diagonalCoeff, ite_and, ite_mul, one_mul, zero_mul]
  split_ifs <;> rfl

/-- The two descriptions therefore define the same tensor-semiring class. -/
theorem ofRaw_bookRaw_diagAll {B C W : Type} [Fintype B] [Fintype C] [Fintype W] :
    ofRaw (bookRaw (diagAll (K := K) B C W)) = ofRaw (Raw.diagonal (BookSite B C) K W) :=
  ofRaw_eq_iff.mpr bookRaw_diagAll_equivalent

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SitePriceEval/StretchWordPrice.lean
section

/-! # Additivity of price on product words -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

namespace SitePriceEval
open PermutationControl

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
  (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive)

include hmul

private theorem value_finWordProduct {U L : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : L → Tensor K U (∀ b, X b) (∀ c, Y c)) (hT : ∀ l, T l ≠ 0)
    (n : ℕ) (s : Fin n → L) :
    p.value (wordProduct T s) = ∑ j, p.value (T (s j)) := by
  induction n with
  | zero =>
    let W := wordProduct T s
    let e (V : Type) : (Fin 0 → V) ≃ (Fin 0 → V) × (Fin 0 → V) :=
      (Equiv.prodUnique _ _).symm
    have hW := wordProduct_ne_zero T hT s
    have hself : p.value W = p.value (splitProduct W W) := by
      apply p.value_reindex (e U) (fun b => e (X b)) (fun c => e (Y c))
      intros
      simp [splitProduct, W, wordProduct]
    rw [hmul W W hW hW] at hself
    simpa [W] using (show p.value W = 0 by linarith only [hself])
  | succ n ih =>
    let tail : Fin n → L := s ∘ Fin.succ
    let e (V : Type) := (Fin.consEquiv (fun _ : Fin (n + 1) => V)).symm
    have he : p.value (wordProduct T s) =
        p.value (splitProduct (T (s 0)) (wordProduct T tail)) := by
      apply p.value_reindex (e U) (fun b => e (X b)) (fun c => e (Y c))
      intro u x y
      exact Fin.prod_univ_succ (fun j => T (s j) (u j) (fun b => x b j) (fun c => y c j))
    rw [he, hmul _ _ (hT _) (wordProduct_ne_zero T hT _), ih, Fin.sum_univ_succ]
    rfl

/-- Binary product additivity implies the sum formula for any finite word, even
the empty word. Its coefficient tensor has one coordinate at every site and is
isomorphic to its square. -/
theorem wordProductAdditive_of_binaryProductAdditive : p.WordProductAdditive := by
  intro J L U X Y _ _ _ _ _ T hT s
  let e := Fintype.equivFin J
  let read (V : Type) := e.arrowCongr (Equiv.refl V)
  have he : p.value (wordProduct T s) = p.value (wordProduct T (s ∘ e.symm)) := by
    apply p.value_reindex (read U) (fun b => read (X b)) (fun c => read (Y c))
    intro u x y
    exact (Equiv.prod_comp e.symm (fun j => T (s j) (u j) (fun b => x b j) (fun c => y c j))).symm
  rw [he, value_finWordProduct p hmul T hT]
  exact Equiv.sum_comp e.symm (fun j => p.value (T (s j)))

end SitePriceEval

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StretchDiagonalControl.lean
section

/-! # Price of the diagonal used to control the tagged permutations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical

section
open PermutationControl PermutationStretch

/-- Equation `doubling-control-a` only pays for the shared label on `{u} ∪ C`.
The other factor is exactly the underlying tensor, up to inserting unit slots. -/
theorem SitePriceEval.diagonalControlBound_of_product {K : Type*} [Field K]
    {B C : Type} [Fintype B] [Fintype C] (p : SitePriceEval K B C)
    (hmul : p.BinaryProductAdditive) {E : ℝ} (hE : 0 ≤ E)
    (hdiag : ∀ (W : Type) [Fintype W] [Nonempty W],
      p.value (diagC (K := K) B C W) = E * Real.logb 2 (Fintype.card W)) :
    p.DiagonalControlBound E := by
  intro Tag U X Y _ _ _ _ _ T
  by_cases hz : T = 0
  · have leT : p.value (diagonalControl (Tag := Tag) T) ≤ p.value T := by
      apply p.mono
      refine ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, ?_⟩
      funext u x y
      simp [Tensor.restrict, diagonalControl, hz]
    have hcard : (1 : ℝ) ≤ Fintype.card Tag := by exact_mod_cast Fintype.card_pos (α := Tag)
    exact leT.trans (le_add_of_nonneg_right (mul_nonneg hE (Real.logb_nonneg (by norm_num) hcard)))
  · let D := diagC (K := K) B C Tag
    have hre : p.value (diagonalControl (Tag := Tag) T) = p.value (SitePriceEval.splitProduct D T) := by
      apply p.value_reindex (Equiv.refl _) (fun b => (Equiv.uniqueProd (X b) Unit).symm)
        (fun _ => Equiv.refl _)
      intro u x y
      simp [D, SitePriceEval.splitProduct, diagonalControl, diagC, placeC, diagonalCoeff, ite_mul]
    rw [hre, hmul D T diagC_ne_zero hz, hdiag Tag, add_comm]

end

end SpectralBooks
end LinearAlgebra
end OAI

end

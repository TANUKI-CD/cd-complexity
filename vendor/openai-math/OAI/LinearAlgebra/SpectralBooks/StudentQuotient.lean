-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.Fermion.WickKernel
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Order.Filter.Finite
import OAI.LinearAlgebra.SpectralBooks.StudentOptimizer
import OAI.LinearAlgebra.SpectralBooks.StudentThreshold
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Data.List.InsertIdx
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import OAI.LinearAlgebra.SpectralBooks.MachineLookup

-- OAI/LinearAlgebra/SpectralBooks/Fermion/WickClear.lean
section

/-! # Clearing contraction kernels in a Laurent matrix entry

At a fixed degree, a Laurent polynomial residual uses finitely many
coefficients of the propagator. Clearing a pole of order `L` takes `L`
backward differences before this finite convolution.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion
open Filter LaurentPolynomial

/-- The coefficient action of a Laurent polynomial on a two-sided sequence. -/
def laurentAction (P : LaurentPolynomial ℤ) (f : ℤ → ℤ) (s : ℤ) : ℤ :=
  ∑ t ∈ P.coeff.support, f (s-t) * P.coeff t

theorem laurentAction_coeff (P Q : LaurentPolynomial ℤ) (s : ℤ) :
    (Q * P).coeff s = laurentAction P Q.coeff s := by
  simpa only [laurentAction, Finsupp.sum, sub_eq_add_neg] using
    AddMonoidAlgebra.coeff_mul_apply_right Q P s

/-- Coefficientwise stabilization is preserved by a fixed Laurent residual. -/
theorem eventually_coeff_mul_residual (p : ℕ → LaurentPolynomial ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = f s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, (p N * P).coeff s = laurentAction P f s := by
  have hall : ∀ᶠ N : ℕ in atTop, ∀ t ∈ P.coeff.support, (p N).coeff (s-t) = f (s-t) :=
    (eventually_all_finset _).mpr (fun t _ => h (s-t))
  filter_upwards [hall] with N hN
  rw [laurentAction_coeff]
  exact Finset.sum_congr rfl fun t ht => congrArg (· * P.coeff t) (hN t ht)

/-- Multiplying by the clearing polynomial takes iterated backward differences. -/
theorem coeff_clear_pow (Q : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ((1 - T 1)^L * Q).coeff s = (kernelDifference^[L] Q.coeff) s := by
  induction L generalizing s with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', mul_assoc, sub_mul, one_mul, Function.iterate_succ_apply']
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    simp only [kernelDifference, T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, ← ih]
    rw [show -(1 : ℤ) + s = s - 1 by omega]

private theorem eventually_kernelDifference_iterate (p : ℕ → ℤ → ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, p N s = f s) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, (kernelDifference^[L] (p N)) s = (kernelDifference^[L] f) s := by
  induction L generalizing s with
  | zero => exact h s
  | succ L ih =>
    filter_upwards [ih s, ih (s-1)] with N h₁ h₂
    simp only [Function.iterate_succ_apply', kernelDifference, h₁, h₂]

/-- Clear the kernel denominator and then convolve with the finite residual. -/
theorem eventually_coeff_clear_residual (p : ℕ → LaurentPolynomial ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = f s)
    (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s =
      laurentAction P (kernelDifference^[L] f) s := by
  simp_rw [← mul_assoc]
  apply eventually_coeff_mul_residual
  intro t
  simp_rw [coeff_clear_pow]
  exact eventually_kernelDifference_iterate (fun N => (p N).coeff) f h L t

/-- The residuals of an incompletely contracted term cancel after all its poles are cleared. -/
theorem laurentAction_kernel_partial_cancellation (P : LaurentPolynomial ℤ) (L k : ℕ)
    (h : k ≤ L) (s : ℤ) :
    laurentAction P (kernelDifference^[L] (forwardKernel k)) s =
      laurentAction P (kernelDifference^[L] (reverseKernel k)) s := by
  rw [kernel_partial_cancellation L k h]

/-- With one remaining simple pole, the residual multiplies the formal delta
by the sum of its coefficients. -/
theorem laurentAction_kernel_full_delta (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    laurentAction P (kernelDifference^[L] (forwardKernel (L+1))) s -
      laurentAction P (kernelDifference^[L] (reverseKernel (L+1))) s =
      ∑ t ∈ P.coeff.support, P.coeff t := by
  unfold laurentAction
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [← sub_mul, kernel_full_delta, one_mul]

/-- Differencing leaves a constant integral numerator in front of the kernel. -/
theorem iterate_kernelDifference_const_mul (a : ℤ) (f : ℤ → ℤ) (L : ℕ) :
    kernelDifference^[L] (fun s => a * f s) = fun s => a * (kernelDifference^[L] f) s := by
  induction L with
  | zero => rfl
  | succ L ih =>
    funext s
    simp only [Function.iterate_succ_apply', ih, kernelDifference, mul_sub]

theorem laurentAction_const_mul (P : LaurentPolynomial ℤ) (a : ℤ) (f : ℤ → ℤ) (s : ℤ) :
    laurentAction P (fun t => a * f t) s = a * laurentAction P f s := by
  simp only [laurentAction, Finset.mul_sum, mul_assoc]

/-- A common integral numerator survives the cutoff, clearing and convolution. -/
theorem eventually_coeff_clear_residual_const_mul (p : ℕ → LaurentPolynomial ℤ)
    (a : ℤ) (f : ℤ → ℤ) (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * f s)
    (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s =
      a * laurentAction P (kernelDifference^[L] f) s := by
  simpa only [iterate_kernelDifference_const_mul, laurentAction_const_mul] using
    eventually_coeff_clear_residual p _ h P L s

/-- Forward and reverse cutoff terms cancel for any pole order at most the
clearing order, at every fixed degree and with a common Laurent residual. -/
theorem eventually_coeff_clear_partial (p q : ℕ → LaurentPolynomial ℤ) (a : ℤ)
    (k L : ℕ) (hk : k ≤ L)
    (hp : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * forwardKernel k s)
    (hq : ∀ s, ∀ᶠ N : ℕ in atTop, (q N).coeff s = a * reverseKernel k s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s -
      ((1 - T 1)^L * (q N * P)).coeff s = 0 := by
  filter_upwards [eventually_coeff_clear_residual_const_mul p a _ hp P L s,
    eventually_coeff_clear_residual_const_mul q a _ hq P L s] with N h₁ h₂
  rw [h₁, h₂, laurentAction_kernel_partial_cancellation P L k hk, sub_self]

/-- Forward and reverse cutoff terms with one pole left produce the delta
coefficient times the common numerator and the residual evaluated at one. -/
theorem eventually_coeff_clear_full (p q : ℕ → LaurentPolynomial ℤ) (a : ℤ) (L : ℕ)
    (hp : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * forwardKernel (L+1) s)
    (hq : ∀ s, ∀ᶠ N : ℕ in atTop, (q N).coeff s = a * reverseKernel (L+1) s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s -
      ((1 - T 1)^L * (q N * P)).coeff s = a * ∑ t ∈ P.coeff.support, P.coeff t := by
  filter_upwards [eventually_coeff_clear_residual_const_mul p a _ hp P L s,
    eventually_coeff_clear_residual_const_mul q a _ hq P L s] with N h₁ h₂
  rw [h₁, h₂, ← mul_sub, laurentAction_kernel_full_delta]

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/WickMultiplier.lean
section

/-! # Coefficients of the clearing polynomial

The signed binomial multiplier of the fermionic coefficient identity is the
finite-difference stencil for multiplication by a power of `1 - T 1`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset LaurentPolynomial

private theorem multiplier_succ_succ (L a : ℕ) :
    multiplier (L+1) (a+1) = multiplier L (a+1) - multiplier L a := by
  simp only [multiplier, pow_succ, Nat.choose_succ_succ, Nat.cast_add]
  ring

/-- The binomial multiplier gives the coefficients of the iterated backward difference. -/
theorem iterate_kernelDifference_eq_sum (f : ℤ → ℤ) (L : ℕ) (s : ℤ) :
    (kernelDifference^[L] f) s = ∑ a ∈ range (L+1), multiplier L a * f (s-a) := by
  induction L generalizing s with
  | zero => simp [multiplier]
  | succ L ih =>
    rw [Function.iterate_succ_apply', kernelDifference, ih, ih, sum_range_succ' (n := L+1)]
    simp_rw [multiplier_succ_succ, sub_mul]
    rw [sum_sub_distrib]
    have hsum : (∑ a ∈ range (L+1), multiplier L (a+1) * f (s-(a+1 : ℕ))) +
        multiplier L 0 * f (s-(0 : ℕ)) = ∑ a ∈ range (L+1), multiplier L a * f (s-a) := by
      rw [← sum_range_succ' (fun a ↦ multiplier L a * f (s-a))]
      rw [sum_range_succ]
      simp [multiplier]
    have hshift (a : ℕ) : s-(a+1 : ℕ) = s-1-a := by push_cast; ring
    simp only [hshift] at *
    simp only [multiplier, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.cast_zero, sub_zero] at *
    omega

/-- Padding the multiplier sum with zero coefficients gives the finite index
used in the integral coefficient identity. -/
theorem iterate_kernelDifference_eq_fin_sum (f : ℤ → ℤ) {L H : ℕ} (h : L ≤ H) (s : ℤ) :
    (kernelDifference^[L] f) s = ∑ a : Fin (H+1), multiplier L a * f (s-a) := by
  rw [iterate_kernelDifference_eq_sum, Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ multiplier L a * f (s-a))]
  apply sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
  · intro a ha
    have hla : L < a := by simpa using (mem_sdiff.mp ha).2
    simp [multiplier, Nat.choose_eq_zero_of_lt hla]
  · intro _ _
    rfl

/-- Extract the signed binomial convolution from a cleared Laurent coefficient. -/
theorem coeff_clear_pow_multiplier (f : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ((1 - T 1)^L * f).coeff s = ∑ a ∈ range (L+1), multiplier L a * f.coeff (s-a) := by
  rw [coeff_clear_pow, iterate_kernelDifference_eq_sum]

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/WickClearMatching.lean
section

/-! # Coefficients of an individual cleared Wick matching

Both expansion orders have a common normal-ordered residual Laurent polynomial.
A complete matching has the empty residual, whose matrix element is the Kronecker delta.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open LaurentPolynomial Filter

private theorem sum_empty_residual (α β : State) :
    ∑ t ∈ (mixedNormal [] α β).coeff.support, (mixedNormal [] α β).coeff t =
      (if α = β then 1 else 0) := by
  by_cases h : α = β
  · simp only [mixedNormal, ite_eq_left h, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.support_single _ (one_ne_zero : (1 : ℤ) ≠ 0), Finset.sum_singleton,
      Finsupp.single_eq_same]
  · simp [mixedNormal, h]

/-- Coefficientwise stabilization of the two matching weights suffices for the cleared
matrix entry. The finite pole-order computation distinguishes full and partial matchings. -/
theorem Matching.eventually_clear_of_coeff {l r : List FieldLabel} (p : Matching l r)
    (hlen : l.length = r.length) (hne : l ≠ [])
    (f g : ℕ → LaurentPolynomial ℤ) (a : ℤ)
    (hf : ∀ t, ∀ᶠ N in atTop, (f N).coeff t = a * forwardKernel (p.poleOrder Prod.snd) t)
    (hg : ∀ t, ∀ᶠ N in atTop, (g N).coeff t = a * reverseKernel (p.poleOrder Prod.snd) t)
    (α β : State) (s : ℤ) :
    let L := order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
    let P := mixedNormal p.residual α β
    ∀ᶠ N in atTop, ((1-T 1)^L * (f N * P)).coeff s -
      ((1-T 1)^L * (g N * P)).coeff s =
      if p.residual = [] then a * (if α = β then 1 else 0) else 0 := by
  dsimp only
  by_cases hp : p.residual = []
  · have hk := p.poleOrder_eq_of_residual_nil Prod.snd hlen hne hp
    rw [hk] at hf hg
    simpa only [hp, ite_true, sum_empty_residual] using
      eventually_coeff_clear_full f g a _ hf hg (mixedNormal p.residual α β) s
  · simpa only [ite_eq_right hp] using eventually_coeff_clear_partial f g a _ _
      (p.poleOrder_le_of_residual_ne_nil Prod.snd hlen hp) hf hg (mixedNormal p.residual α β) s

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/FermionExtract.lean
section

/-! # Extracting the two shifted integer matrix products -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open Finset Filter LaurentPolynomial

private theorem coeff_sign_mul (n : ℕ) (p : LaurentPolynomial ℤ) (w : ℤ) :
    (((-1 : LaurentPolynomial ℤ)^n) * p).coeff w = ((-1 : ℤ)^n) * p.coeff w := by
  rw [show (-1 : LaurentPolynomial ℤ)^n = C ((-1 : ℤ)^n) by simp,
    ← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

private theorem coeff_supercomm {N : ℕ} (i j : State) (hi : i.Nonempty)
    (hij : i.card = j.card) (α β : FockState N) (hαβ : weight α.val = weight β.val)
    (s : ℤ) :
    (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
      truncatedRhs i j α.val β.val s N := by
  rw [coeff_clear_pow_multiplier]
  apply sum_congr rfl
  intro a _
  congr 1
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_sign_mul, Matrix.mul_apply,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  let L := order (weight i) (weight j)
  have hL := two_mul_order_add hi hij
  have hb : -1-(L : ℤ)-(s-a) = -s-1-L+a := by ring
  congr 1
  · trans ∑ k : FockState N, blockMode i (-s-1-L+a) α.val k.val *
      blockMode j (s-a) k.val β.val
    · apply sum_congr rfl
      intro k _
      rw [coeff_field_pair i j α k k β L (s-a) (by omega) hL, hb]
    · exact sum_coe_sort (range N).powerset (fun k ↦
        blockMode i (-s-1-L+a) α.val k * blockMode j (s-a) k β.val)
  · congr 1
    trans ∑ k : FockState N, blockMode j (s-a) α.val k.val *
      blockMode i (-s-1-L+a) k.val β.val
    · apply sum_congr rfl
      intro k _
      rw [mul_comm (fieldMatrix N true j α k),
        coeff_field_pair i j k β α k L (s-a) (by omega) hL, hb, mul_comm]
    · exact sum_coe_sort (range N).powerset (fun k ↦
        blockMode j (s-a) α.val k * blockMode i (-s-1-L+a) k β.val)

private theorem eventually_fits (a : State) : ∀ᶠ N : ℕ in atTop, a ∈ (range N).powerset := by
  filter_upwards [eventually_ge_atTop (weight a)] with N hN
  exact mem_powerset.mpr fun i hi ↦ mem_range.mpr ((mode_lt_weight hi).trans_le hN)

/-- The Laurent coefficient identity at equal weights implies the literal
two-mode coefficient identity at all weights. Different weights give zero
by homogeneity in each multiplication order. -/
theorem truncatedIdentity_of_laurent (h : LaurentCrossingIdentity) : TruncatedIdentity := by
  intro i j a b hi hij s
  change ∀ᶠ N : ℕ in atTop, pairing i j * (if a = b then 1 else 0) = truncatedRhs i j a b s N
  by_cases hab : weight a = weight b
  · filter_upwards [h i j a b hi hij hab s, eventually_fits a, eventually_fits b] with N hN ha hb
    let α : FockState N := ⟨a,ha⟩
    let β : FockState N := ⟨b,hb⟩
    exact (hN α β rfl rfl).symm.trans (coeff_supercomm i j hi hij α β hab s)
  · exact Eventually.of_forall fun N ↦ by
      rw [truncatedRhs_eq_zero_of_weight_ne hi hij hab]
      simp [show a ≠ b from fun he ↦ hab (congrArg weight he)]

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/WickContractionForward.lean
section

/-! # The forward finite contraction kernel

Only modes `r ≥ j` contribute to the contraction of a field at one with
a field at `X`. Reindexing by `t = r - j` yields the truncation of the
forward power series at degree `N - j` (exclusive).
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open LaurentPolynomial Finset
noncomputable section

/-- The contraction at `(1, X)` is the truncated Taylor expansion of the kernel. -/
theorem contractionPolynomial_forward (N i j : ℕ) :
    contractionPolynomial N (false, i) (true, j) =
      ∑ t ∈ range (N - j), C (kernelNumerator i j * forwardKernel (i + j + 1) (t : ℤ)) *
        T (t : ℤ) := by
  rw [contractionPolynomial, Fin.sum_univ_eq_sum_range
    (fun r ↦ annihilationCoeff (false, i) r * creationCoeff (true, j) r)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    by_cases hj : j ≤ N
    · rw [show N + 1 - j = (N - j) + 1 by omega, sum_range_succ]
      congr 1
      simp only [annihilationCoeff, creationCoeff, fieldExponent, Bool.false_eq_true, ite_false,
        ite_true, T_zero, mul_one, Nat.cast_sub hj, ← mul_assoc, ← map_mul, differentiated_kernel]
    · have h₀ : N.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [show N + 1 - j = 0 by omega, show N - j = 0 by omega, creationCoeff, h₀]

end
end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/WickContractionReverse.lean
section

/-! # Reverse Laurent expansion of a truncated contraction

For the reversed pair the first possible mode is `i`, and its translate by
`t` contributes at Laurent degree `-t-i-j-1`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion
open LaurentPolynomial

private theorem reverse_kernelNumerator (i j : ℕ) :
    -kernelNumerator j i = (-1) ^ (i + j + 1) * kernelNumerator i j := by
  have hsign : (-1 : ℤ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
  unfold kernelNumerator
  rw [add_comm j i, ← Nat.choose_symm_add (a := i) (b := j), pow_succ, pow_add]
  linear_combination ((-1 : ℤ)^j * ((i+j).choose i : ℤ)) * hsign

private theorem reverse_contraction_mode (i j t : ℕ) :
    -(annihilationCoeff (true,j) (i+t) * creationCoeff (false,i) (i+t)) =
      C (((-1) ^ (i+j+1) : ℤ) * kernelNumerator i j * forwardKernel (i+j+1) (t : ℤ)) *
        T (-(t : ℤ) - i - j - 1) := by
  have hd := differentiated_kernel (i+t) j i
  rw [Nat.cast_add, add_sub_cancel_left, add_comm j i] at hd
  simp only [annihilationCoeff, creationCoeff, fieldExponent, ite_true, Bool.false_eq_true, ite_false,
    T_zero, mul_one, Nat.cast_add]
  rw [mul_right_comm (C _) (T _) (C _), ← map_mul, ← neg_mul, ← map_neg, hd, ← neg_mul,
    reverse_kernelNumerator]
  congr 2
  ring

/-- The negative truncated contraction of a reversed field pair, as a Laurent
polynomial in the second variable. -/
theorem neg_contractionPolynomial_reverse (N i j : ℕ) :
    -contractionPolynomial N (true,j) (false,i) =
      ∑ t ∈ Finset.range (N-i),
        C (((-1)^(i+j+1) : ℤ) * kernelNumerator i j * forwardKernel (i+j+1) (t:ℤ)) *
          T (-(t:ℤ)-i-j-1) := by
  unfold contractionPolynomial
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ annihilationCoeff (true,j) r * creationCoeff (false,i) r),
    ← Finset.sum_neg_distrib]
  have hvanish (n : ℕ) (hn : n ≤ i) :
      ∑ r ∈ Finset.range n, -(annihilationCoeff (true,j) r * creationCoeff (false,i) r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    simp [creationCoeff, Nat.choose_eq_zero_of_lt ((Finset.mem_range.mp hr).trans_le hn)]
  rcases le_total N i with hN | hN
  · rw [hvanish N hN, Nat.sub_eq_zero_of_le hN]
    simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Finset.sum_range_add, hvanish i le_rfl, zero_add, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun t _ ↦ reverse_contraction_mode i j t

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/WickApproximation.lean
section

/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial
open scoped Polynomial PowerSeries BigOperators

private def poleEmbed (rev : Bool) (k : ℕ) (P : Polynomial ℤ) : LaurentPolynomial ℤ :=
  if rev then LaurentPolynomial.C ((-1)^k) * (T (-(k:ℤ)) * invert P.toLaurent)
  else P.toLaurent

private theorem poleEmbed_mul (rev : Bool) (k l : ℕ) (P Q : Polynomial ℤ) :
    poleEmbed rev (k+l) (P*Q) = poleEmbed rev k P * poleEmbed rev l Q := by
  cases rev
  · simp [poleEmbed]
  · simp only [poleEmbed, ite_true, pow_add, map_mul, Nat.cast_add, neg_add, T_add]
    ring

/-- Coefficientwise approximation of the order-`k` pole with numerator `c`.
The polynomial witnesses use the ordinary variable even in the reverse chart. -/
def PoleApprox (rev : Bool) (k : ℕ) (c : ℤ) (p : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∃ P : ℕ → Polynomial ℤ, (∀ N, p N = poleEmbed rev k (P N)) ∧
    ∀ n : ℕ, ∀ᶠ N in atTop, (P N).coeff n = c * forwardKernel k n

namespace PoleApprox

theorem constant (rev : Bool) (c : ℤ) :
    PoleApprox rev 0 c (fun _ ↦ LaurentPolynomial.C c) := by
  refine ⟨fun _ ↦ Polynomial.C c, fun N ↦ ?_, fun n ↦ Eventually.of_forall fun N ↦ ?_⟩
  · cases rev <;> simp [poleEmbed]
  · change (Polynomial.C c).coeff n = c * PowerSeries.coeff n _
    rw [Polynomial.coeff_C, invOneSubPow_zero]
    simp [mul_ite]

theorem mul {rev : Bool} {k l : ℕ} {c d : ℤ} {p q : ℕ → LaurentPolynomial ℤ}
    (hp : PoleApprox rev k c p) (hq : PoleApprox rev l d q) :
    PoleApprox rev (k+l) (c*d) (fun N ↦ p N*q N) := by
  obtain ⟨P,hP,cp⟩ := hp
  obtain ⟨Q,hQ,cq⟩ := hq
  refine ⟨fun N ↦ P N * Q N, fun N ↦ by dsimp only; rw [hP, hQ, poleEmbed_mul], fun n ↦ ?_⟩
  filter_upwards [(eventually_all_finset (Finset.antidiagonal n)).mpr
      (fun (t : ℕ × ℕ) _ ↦ (cp t.1).and (cq t.2))] with N hN
  rw [Polynomial.coeff_mul]
  change _ = (c*d)*coeff n (invOneSubPow ℤ (k+l)).val
  rw [invOneSubPow_add, Units.val_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(hN t ht).1, (hN t ht).2]
  unfold forwardKernel
  ring

end PoleApprox

/-- A single kernel retaining precisely the first `n` nonnegative coefficients
in its chosen expansion variable. -/
def trimPole (rev : Bool) (k : ℕ) (c : ℤ) (n : ℕ) : LaurentPolynomial ℤ :=
  if rev then ∑ t ∈ Finset.range n,
    LaurentPolynomial.C ((-1)^k * c * forwardKernel k (t:ℤ)) * T (-(t:ℤ)-k)
  else ∑ t ∈ Finset.range n, LaurentPolynomial.C (c * forwardKernel k (t:ℤ)) * T t

private def approxPoly (k : ℕ) (c : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range n, Polynomial.monomial t (c*forwardKernel k t)

private theorem trimPole_eq_embed (rev : Bool) (k : ℕ) (c : ℤ) (n : ℕ) :
    trimPole rev k c n = poleEmbed rev k (approxPoly k c n) := by
  cases rev
  · simp [trimPole, poleEmbed, approxPoly, map_sum]
  · simp only [trimPole, poleEmbed, ite_true, approxPoly, map_sum, Polynomial.toLaurent_C_mul_T,
      map_mul, invert_C, invert_T, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [sub_eq_add_neg, T_add]
    ring

theorem PoleApprox.trim (rev : Bool) (k : ℕ) (c : ℤ) (d : ℕ) :
    PoleApprox rev k c (fun N ↦ trimPole rev k c (N-d)) := by
  refine ⟨fun N ↦ approxPoly k c (N-d), fun N ↦ trimPole_eq_embed _ _ _ _, fun n ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (n+d+1)] with N hN
  have hn : n < N-d := by omega
  simp [approxPoly, Polynomial.coeff_monomial, hn]

private theorem coeff_toLaurent_nat (P : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff n = P.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n

private theorem coeff_toLaurent_neg (P : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff (.negSucc n) = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_not_mem_image_support
  rintro ⟨a, _, ha⟩
  change (a:ℤ) = .negSucc n at ha
  omega

theorem PoleApprox.coeff {rev : Bool} {k : ℕ} {c : ℤ} {p : ℕ → LaurentPolynomial ℤ}
    (h : PoleApprox rev k c p) (s : ℤ) :
    ∀ᶠ N in atTop, (p N).coeff s = c * (if rev then reverseKernel else forwardKernel) k s := by
  obtain ⟨P,hP,cp⟩ := h
  have hcoeff (t : ℤ) : ∀ᶠ N in atTop, (P N).toLaurent.coeff t = c * forwardKernel k t := by
    cases t with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, coeff_toLaurent_nat] using cp n
    | negSucc n => exact Eventually.of_forall fun N ↦ by rw [coeff_toLaurent_neg]; simp [forwardKernel]
  cases rev
  · simpa [hP, poleEmbed] using hcoeff s
  · filter_upwards [hcoeff (-s-k)] with N hN
    rw [hP]
    simp only [poleEmbed, ite_true, reverseKernel]
    change (AddMonoidAlgebra.single 0 ((-1:ℤ)^k) *
      (AddMonoidAlgebra.single (-(k:ℤ)) 1 * invert (P N).toLaurent)).coeff s = _
    simp only [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, neg_neg,
      one_mul, invert_apply]
    rw [show -((k:ℤ)+s) = -s-k by ring, hN]
    ring

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/WickContractionApprox.lean
section

/-! # Pole approximation for a single contraction

At $(1,X)$ the forward contraction and the negative reversed contraction
give the two Laurent expansions of the same differentiated propagator.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

/-- Both orientations of the finite-mode contraction approximate the pole
of order `i+j+1` and numerator `kernelNumerator i j`. -/
theorem poleApprox_contractionPolynomial (rev : Bool) (i j : ℕ) :
    PoleApprox rev (i+j+1) (kernelNumerator i j)
      (fun N ↦ if rev then -contractionPolynomial N (true,j) (false,i)
        else contractionPolynomial N (false,i) (true,j)) := by
  cases rev
  · simpa only [Bool.false_eq_true, ite_false, contractionPolynomial_forward, trimPole] using
      PoleApprox.trim false (i+j+1) (kernelNumerator i j) j
  · simpa only [ite_true, neg_contractionPolynomial_reverse, trimPole, Nat.cast_add, Nat.cast_one,
      sub_add_eq_sub_sub] using PoleApprox.trim true (i+j+1) (kernelNumerator i j) i

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/WickMatchingApprox.lean
section

/-!
# Laurent approximations for individual Wick matchings

Reversing the block order changes the sign of every scalar contraction.
After accounting for those signs, the forward and reverse kernels have the
same pole order and numerator. The estimate holds at every fixed coefficient
once the mode cutoff is sufficiently large.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion.Matching

theorem weightPoleApprox (rev : Bool) (l r : List FieldLabel) (p : Matching l r)
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) :
    PoleApprox rev (p.poleOrder Prod.snd) (p.weight (fun x y ↦ kernelNumerator x.2 y.2))
      (fun N ↦ p.weight (fun x y ↦ if rev then -contractionPolynomial N y x
        else contractionPolynomial N x y)) := by
  apply weight_product_estimate Prod.snd (PoleApprox rev) (PoleApprox.constant rev)
    (fun h g ↦ PoleApprox.mul h g)
  intro x hx y hy
  have hxy := poleApprox_contractionPolynomial rev x.2 y.2
  obtain ⟨side, i⟩ := x
  obtain ⟨other, j⟩ := y
  have hs : side = false := hl _ hx
  have ht : other = true := hr _ hy
  subst side other
  exact hxy

end Fermion.Matching

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/WickClearTerm.lean
section

/-! # Cancellation of individual forward and reverse fermionic contractions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open LaurentPolynomial Filter

/-- After coefficientwise stabilization and clearing, exactly the full matchings
remain. Their integral numerators multiply the identity on the input state. -/
theorem Matching.eventually_clear_term {l r : List FieldLabel} (p : Matching l r)
    (hlen : l.length = r.length) (hne : l ≠ [])
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) (α β : State) (s : ℤ) :
    let L := order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
    let P := mixedNormal p.residual α β
    ∀ᶠ N in atTop, ((1-T 1)^L * (p.weight (contractionPolynomial N) * P)).coeff s -
      ((1-T 1)^L * (p.weight (fun x y => -contractionPolynomial N y x) * P)).coeff s =
      if p.residual = [] then p.weight (fun x y => kernelNumerator x.2 y.2) *
        (if α = β then 1 else 0) else 0 := by
  apply p.eventually_clear_of_coeff hlen hne
  · intro t
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      (Matching.weightPoleApprox false l r p hl hr).coeff t
  · intro t
    simpa only [↓reduceIte] using (Matching.weightPoleApprox true l r p hl hr).coeff t

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/WickDeterminant.lean
section

/-! # The full contractions in the fermionic crossing identity

In a complete matching the first field must be contracted. Removing this
field and its partner is precisely the minor occurring in Laplace expansion.
The signs from moving past fields of the left block total a triangular number.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open scoped BigOperators

variable {α k : Type*} [CommRing k]

/-- Scalar contribution of the Wick matchings with no unmatched fields. -/
def fullContractions (κ : α → α → k) (l r : List α) : k :=
  ∑ p : Matching l r, if p.residual.isEmpty then p.weight κ else 0

theorem fullContractions_cons (κ : α → α → k) (x : α) (l r : List α) :
    fullContractions κ (x :: l) r =
      ∑ j : Fin r.length, ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) *
        fullContractions κ l (r.eraseIdx j.val) := by
  unfold fullContractions
  change (∑ p : Matching l r ⊕ (Σ j : Fin r.length, Matching l (r.eraseIdx j.val)), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [Matching.residual, Matching.weight, Finset.mul_sum, mul_ite]

private theorem eraseIdx_ofFn {n : ℕ} (r : Fin (n+1) → α) (j : Fin (n+1)) :
    (List.ofFn r).eraseIdx j.val = List.ofFn (fun t ↦ r (j.succAbove t)) := by
  have hj : j.val < (List.ofFn r).length := by simpa using j.isLt
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt hj, List.length_ofFn, List.length_ofFn]; omega
  · intro i hi hi'
    have hin : i < n := by simpa using hi'
    let t : Fin n := ⟨i,hin⟩
    by_cases h : i < j.val
    · rw [List.getElem_eraseIdx_of_lt hi h]
      simp only [List.getElem_ofFn]
      exact congrArg r (j.succAbove_of_castSucc_lt t h).symm
    · rw [List.getElem_eraseIdx_of_ge hi (Nat.le_of_not_gt h)]
      simp only [List.getElem_ofFn]
      exact congrArg r (j.succAbove_of_le_castSucc t (Nat.le_of_not_gt h)).symm

private theorem fullContractions_step (κ : α → α → k) {n : ℕ}
    (l r : Fin (n+1) → α) :
    fullContractions κ (List.ofFn l) (List.ofFn r) =
      ∑ j : Fin (n+1), ((-1 : k)^n * ((-1 : k)^j.val * κ (l 0) (r j))) *
        fullContractions κ (List.ofFn (fun t ↦ l t.succ)) (List.ofFn (fun t ↦ r (j.succAbove t))) := by
  rw [List.ofFn_succ (f := l), fullContractions_cons]
  apply Fintype.sum_equiv (finCongr (List.length_ofFn (f := r)))
  intro j
  let s : Fin (n+1) := ⟨j.val, by simpa using j.isLt⟩
  simp only [List.length_ofFn, List.getElem_ofFn]
  rw [show (List.ofFn r).eraseIdx j.val = List.ofFn (fun t ↦ r (s.succAbove t)) from
    eraseIdx_ofFn r s]
  rfl

/-- Complete matchings contribute the determinant of the matrix of pairings,
with one sign for each interchange in interleaving the two blocks. -/
theorem fullContractions_eq_det (κ : α → α → k) (n : ℕ) (l r : Fin n → α) :
    fullContractions κ (List.ofFn l) (List.ofFn r) =
      (-1 : k) ^ n.choose 2 * (Matrix.of (fun i j ↦ κ (l i) (r j))).det := by
  induction n with
  | zero =>
    rw [Matrix.det_isEmpty, Nat.choose_eq_zero_of_lt (by decide : 0 < 2), pow_zero, mul_one]
    change (∑ _ : Unit, (1 : k)) = 1
    simp
  | succ n ih =>
    rw [fullContractions_step, Matrix.det_succ_row_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, pow_add, Matrix.of_apply]
    rw [show (Matrix.of (fun i j ↦ κ (l i) (r j))).submatrix Fin.succ j.succAbove =
      Matrix.of (fun i s ↦ κ (l i.succ) (r (j.succAbove s))) from rfl]
    ring

private theorem sorted_ofFn (S : Finset ℕ) {n : ℕ} (h : S.card = n) :
    S.sort (· ≤ ·) = List.ofFn (S.orderEmbOfFin h) := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hi'
    simp [Finset.orderEmbOfFin_apply]

/-- For two equal-cardinality occupation states, the scalar from the full
contractions is the manuscript's signed integral Pascal minor. -/
theorem fullContractions_kernelNumerator (I J : Finset ℕ) (h : J.card = I.card) :
    fullContractions kernelNumerator (I.sort (· ≤ ·)) (J.sort (· ≤ ·)) = pairing I J := by
  rw [sorted_ofFn I rfl, sorted_ofFn J h, fullContractions_eq_det]
  let A : Matrix (Fin I.card) (Fin I.card) ℤ :=
    Matrix.of (fun i j ↦ ((I.orderEmbOfFin rfl i + J.orderEmbOfFin h j).choose
      (I.orderEmbOfFin rfl i) : ℤ))
  let v (i : Fin I.card) : ℤ := (-1) ^ I.orderEmbOfFin rfl i
  change _ * (Matrix.of (fun i j ↦ v i * A i j)).det = _
  rw [Matrix.det_mul_column, pairing, stateMinor, dite_eq_left h, pairingSign, pow_add]
  have hs : (∑ i : Fin I.card, I.orderEmbOfFin rfl i) = ∑ i ∈ I, i := by
    conv_rhs => rw [← I.map_orderEmbOfFin_univ rfl]
    rw [Finset.sum_map]; rfl
  change _ * ((∏ i, (-1 : ℤ) ^ I.orderEmbOfFin rfl i) * A.det) = _ * A.det
  rw [Finset.prod_pow_eq_pow_sum, hs, mul_assoc]

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/WickPairing.lean
section

/-! # Full contractions of the two tagged field blocks -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

/-- Independently relabeling the two words pulls the scalar kernel back
along the two relabelings. -/
theorem fullContractions_map {α β R : Type*} [CommRing R] (κ : β → β → R)
    (f g : α → β) (l r : List α) :
    fullContractions κ (l.map f) (r.map g) =
      fullContractions (fun x y ↦ κ (f x) (g y)) l r := by
  induction l generalizing r with
  | nil =>
    change (∑ _ : Unit, if (r.map g).isEmpty then (1 : R) else 0) =
      ∑ _ : Unit, if r.isEmpty then (1 : R) else 0
    simp
  | cons x l ih =>
    simp only [List.map_cons, fullContractions_cons]
    apply Fintype.sum_equiv (finCongr (List.length_map (f := g)))
    intro j
    simp only [List.length_map, List.getElem_map, List.eraseIdx_map, ih]
    rfl

/-- The field's Boolean tag selects its formal variable. The numerator of
a contracted pair depends only on the two derivative orders. -/
theorem fullContractions_tagged_kernelNumerator (I J : Finset ℕ) (h : J.card = I.card)
    (first second : Bool) :
    fullContractions (fun f g : Bool × ℕ ↦ kernelNumerator f.2 g.2)
      ((I.sort (· ≤ ·)).map (fun i ↦ (first, i)))
      ((J.sort (· ≤ ·)).map (fun j ↦ (second, j))) = pairing I J := by
  rw [fullContractions_map]
  exact fullContractions_kernelNumerator I J h

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/WickSum.lean
section

/-! # Summation of the cleared matching coefficients -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Filter LaurentPolynomial
open scoped BigOperators

/-- The energy of the tagged, sorted list agrees with the state's energy. -/
theorem wordWeight_fieldWord (i : State) (b : Bool) :
    wordWeight Prod.snd (fieldWord b i) = weight i := by
  simp only [wordWeight, fieldWord, List.map_map]
  change (Multiset.map (fun t : ℕ ↦ 2*t+1) (i.sort (· ≤ ·) : Multiset ℕ)).sum = _
  rw [Finset.sort_eq]
  rfl

/-- Sum the stabilized matching coefficients. There are finitely many matchings,
and the completely contracted ones sum to the Pascal determinant. -/
theorem eventually_cleared_wick_sum (i j α β : State) (hij : i.card = j.card)
    (s : ℤ) (L : ℕ)
    (hterm : ∀ p : Matching (fieldWord false i) (fieldWord true j),
      ∀ᶠ N : ℕ in atTop,
        ((1 - T 1)^L * (p.weight (contractionPolynomial N) * mixedNormal p.residual α β)).coeff s -
        ((1 - T 1)^L * (p.weight (fun f g ↦ -(contractionPolynomial N g f)) *
          mixedNormal p.residual α β)).coeff s =
        (if p.residual.isEmpty then p.weight (fun f g ↦ kernelNumerator f.2 g.2) else 0) *
          (if α = β then 1 else 0)) :
    ∀ᶠ N : ℕ in atTop,
      ((1 - T 1)^L * (∑ p : Matching (fieldWord false i) (fieldWord true j),
        (p.weight (contractionPolynomial N) - p.weight (fun f g ↦ -(contractionPolynomial N g f))) *
          mixedNormal p.residual α β)).coeff s = pairing i j * (if α = β then 1 else 0) := by
  filter_upwards [eventually_all.mpr hterm] with N hN
  rw [← fullContractions_tagged_kernelNumerator i j hij.symm false true]
  simp only [fullContractions, Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sub, Finsupp.finsetSum_apply, Finsupp.sub_apply]
  exact Finset.sum_congr rfl (fun p _ ↦ hN p)

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/WickIdentity.lean
section

/-! # The integral shifted coefficient identity

At a fixed Laurent coefficient, all non-full matchings have their poles
cleared. The surviving full matchings contribute the signed Pascal determinant
times the identity in the input and output states.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Filter LaurentPolynomial

theorem laurentCrossingIdentity : LaurentCrossingIdentity := by
  intro i j a b hi hij _ s
  have hl {x : State} (c : Bool) : (fieldWord c x).length = x.card := by simp [fieldWord]
  have htag (x : State) (c : Bool) : ∀ f ∈ fieldWord c x, f.1 = c := by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    rfl
  have hne : fieldWord false i ≠ [] := by
    intro h
    have h' := hl (x := i) false
    rw [h, List.length_nil] at h'
    exact hi.card_pos.ne h'
  have het := eventually_cleared_wick_sum i j a b hij s (order (weight i) (weight j)) fun p ↦ by
    have h := p.eventually_clear_term (by simpa only [hl] using hij) hne (htag i false)
      (htag j true) a b s
    by_cases hp : p.residual = [] <;> simpa [hp, wordWeight_fieldWord] using h
  filter_upwards [het] with N hN
  intro α β ha hb
  rw [fieldMatrix_commutator_apply N i j α β]
  simpa only [ha, hb] using hN

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ChiRadius.lean
section

/-! # Gaussian radial integrals

The chi density in positive integral dimension, its first moment, the effect of
size biasing by the radius, and its squared-radius Laplace transform.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Set MeasureTheory

section

/-- The unnormalized chi density with Gaussian decay coefficient `b`. -/
def chiKernel (q : ℕ) (b : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator (fun h : ℝ ↦ h ^ ((q : ℝ) - 1) * Real.exp (-b * h ^ 2))

/-- The integral of the unnormalized standard chi density. -/
def chiNormalizer (q : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (-(q : ℝ) / 2) * (1 / 2) * Real.Gamma ((q : ℝ) / 2)

/-- Density of the chi distribution with `q` degrees of freedom. -/
def chiDensity (q : ℕ) (h : ℝ) : ℝ := (chiNormalizer q)⁻¹ * chiKernel q (1 / 2) h

/-- The mean radius, as a ratio of consecutive radial normalization factors. -/
def chiMean (q : ℕ) : ℝ := chiNormalizer (q + 1) / chiNormalizer q

lemma chiNormalizer_pos {q : ℕ} (hq : 0 < q) : 0 < chiNormalizer q := by
  unfold chiNormalizer
  have h : 0 < (q : ℝ) / 2 := by positivity
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)) (Real.Gamma_pos_of_pos h)

lemma chiMean_pos {q : ℕ} (hq : 0 < q) : 0 < chiMean q :=
  div_pos (chiNormalizer_pos (Nat.succ_pos _)) (chiNormalizer_pos hq)

lemma measurable_chiKernel (q : ℕ) (b : ℝ) : Measurable (chiKernel q b) := by
  unfold chiKernel
  apply Measurable.indicator _ measurableSet_Ioi
  fun_prop

lemma measurable_chiDensity (q : ℕ) : Measurable (chiDensity q) :=
  measurable_const.mul (measurable_chiKernel q _)

lemma chiKernel_nonneg (q : ℕ) (b h : ℝ) : 0 ≤ chiKernel q b h := by
  by_cases hh : 0 < h
  · simp only [chiKernel, indicator_of_mem (mem_Ioi.mpr hh)]
    positivity
  · simp [chiKernel, hh]

lemma chiDensity_nonneg {q : ℕ} (hq : 0 < q) (h : ℝ) : 0 ≤ chiDensity q h :=
  mul_nonneg (inv_nonneg.mpr (chiNormalizer_pos hq).le) (chiKernel_nonneg ..)

lemma integrable_chiKernel {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 < b) :
    Integrable (chiKernel q b) := by
  unfold chiKernel
  rw [integrable_indicator_iff measurableSet_Ioi]
  apply integrableOn_rpow_mul_exp_neg_mul_sq hb
  have : 0 < (q : ℝ) := by exact_mod_cast hq
  linarith

lemma integral_chiKernel {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 < b) :
    ∫ h, chiKernel q b h = b ^ (-(q : ℝ) / 2) * (1 / 2) * Real.Gamma ((q : ℝ) / 2) := by
  unfold chiKernel
  rw [integral_indicator measurableSet_Ioi]
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  simpa only [Real.rpow_two, sub_add_cancel] using
    (integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := (q : ℝ) - 1)
      (by norm_num) (by linarith) hb)

lemma integrable_chiDensity {q : ℕ} (hq : 0 < q) : Integrable (chiDensity q) :=
  (integrable_chiKernel hq (by norm_num : 0 < (1/2 : ℝ))).const_mul _

lemma integral_chiDensity {q : ℕ} (hq : 0 < q) : ∫ h, chiDensity q h = 1 := by
  unfold chiDensity
  rw [integral_const_mul, integral_chiKernel hq (by norm_num)]
  exact inv_mul_cancel₀ (chiNormalizer_pos hq).ne'

/-- Weighting by the radius changes the radial dimension from `q` to `q + 1`. -/
theorem chiDensity_sizeBias {q : ℕ} (hq : 0 < q) (h : ℝ) :
    h * chiDensity q h = chiMean q * chiDensity (q + 1) h := by
  by_cases hh : 0 < h
  · simp only [chiDensity, chiKernel, indicator_of_mem (mem_Ioi.mpr hh), Nat.cast_add_one,
      add_sub_cancel_right, chiMean]
    rw [Real.rpow_sub_one hh.ne']
    field_simp [hh.ne', (chiNormalizer_pos hq).ne', (chiNormalizer_pos (Nat.succ_pos q)).ne']
  · simp [chiDensity, chiKernel, hh]

lemma integrable_mul_chiDensity {q : ℕ} (hq : 0 < q) :
    Integrable (fun h ↦ h * chiDensity q h) := by
  simp_rw [chiDensity_sizeBias hq]
  exact (integrable_chiDensity (Nat.succ_pos q)).const_mul _

lemma integral_mul_chiDensity {q : ℕ} (hq : 0 < q) : ∫ h, h * chiDensity q h = chiMean q := by
  simp_rw [chiDensity_sizeBias hq]
  rw [integral_const_mul, integral_chiDensity (Nat.succ_pos q), mul_one]

private lemma chiDensity_mul_exp (q : ℕ) (t h : ℝ) :
    chiDensity q h * Real.exp (-(t * h ^ 2) / 2) =
      (chiNormalizer q)⁻¹ * chiKernel q ((1 + t) * (1 / 2)) h := by
  by_cases hh : 0 < h
  · simp only [chiDensity, chiKernel, indicator_of_mem (mem_Ioi.mpr hh), mul_assoc, ← Real.exp_add]
    congr 3
    ring
  · simp [chiDensity, chiKernel, hh]

lemma integrable_chiDensity_laplace {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun h ↦ chiDensity q h * Real.exp (-(t * h ^ 2) / 2)) := by
  simp_rw [chiDensity_mul_exp]
  exact (integrable_chiKernel hq (by positivity)).const_mul _

/-- The Laplace transform of half the squared standard Gaussian radius. -/
theorem integral_chiDensity_laplace {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    ∫ h : ℝ, chiDensity q h * Real.exp (-(t * h ^ 2) / 2) = (1 + t) ^ (-(q : ℝ) / 2) := by
  simp_rw [chiDensity_mul_exp]
  rw [integral_const_mul, integral_chiKernel hq (by positivity),
    Real.mul_rpow (by positivity) (by norm_num)]
  change (chiNormalizer q)⁻¹ * _ = _
  rw [mul_assoc ((1 + t) ^ _), mul_assoc ((1 + t) ^ _)]
  change (chiNormalizer q)⁻¹ * (_ * chiNormalizer q) = _
  field_simp [(chiNormalizer_pos hq).ne']

/-- The polar-coordinate radial integral, expressed in terms of the normalized chi law. -/
theorem integral_chiKernel_nat_eq {q : ℕ} (hq : 0 < q) (f : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), r ^ (q - 1) * Real.exp (-r ^ 2 / 2) * f r) =
      chiNormalizer q * ∫ r, chiDensity q r * f r := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : 0 < r
  · simp only [indicator_of_mem (mem_Ioi.mpr hr), chiDensity, chiKernel]
    have hcast : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
    rw [← hcast, Real.rpow_natCast]
    rw [show -(1 / 2 : ℝ) * r ^ 2 = -r ^ 2 / 2 by ring]
    field_simp [(chiNormalizer_pos hq).ne']
  · simp [chiDensity, chiKernel, hr]

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GaussianRadiusLaw.lean
section

/-! # The radius of a standard Gaussian vector

Cartesian factorization yields the Gaussian volume density. Polar integration then gives
the distribution of the length of the vector.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section

private theorem pi_gaussianReal_density (q : ℕ) :
    (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) =
      volume.withDensity (fun x : Fin q → ℝ ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hi := Integrable.fintype_prod (μ := fun i : Fin q ↦ volume.restrict (s i))
    (f := fun _ ↦ gaussianPDFReal 0 1) (fun _ ↦ (integrable_gaussianPDFReal 0 1).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (fun x ↦
    Finset.prod_nonneg (fun i _ ↦ gaussianPDFReal_nonneg _ _ (x i)))),
    integral_fintype_prod_eq_prod (fun _ : Fin q ↦ gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  simp_rw [gaussianReal_apply_eq_integral 0 one_ne_zero]

private theorem prod_gaussianPDFReal (q : ℕ) (x : Fin q → ℝ) :
    (∏ i, gaussianPDFReal 0 1 (x i)) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ q * Real.exp (-‖WithLp.toLp 2 x‖ ^ 2 / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- The density of a standard Gaussian vector depends only on its Euclidean norm. -/
theorem euclidean_stdGaussian_density (q : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin q)) = volume.withDensity
      (fun x : EuclideanSpace ℝ (Fin q) ↦ ENNReal.ofReal
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ q * Real.exp (-‖x‖ ^ 2 / 2))) := by
  rw [← map_pi_eq_stdGaussian, pi_gaussianReal_density]
  ext s hs
  have hm := PiLp.volume_preserving_toLp (Fin q)
  rw [Measure.map_apply hm.measurable hs, withDensity_apply _ (hm.measurable hs),
    withDensity_apply _ hs]
  simp_rw [prod_gaussianPDFReal]
  exact hm.setLIntegral_comp_preimage hs (f := fun x : EuclideanSpace ℝ (Fin q) ↦
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ q * Real.exp (-‖x‖ ^ 2 / 2))) (by fun_prop)

/-- Polar integration reduces an arbitrary radial observable to one real integral. -/
theorem integral_stdGaussian_norm {q : ℕ} (hq : 0 < q) (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin q), f ‖x‖ ∂stdGaussian _ =
      ((q : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin q)) 1) *
        (Real.sqrt (2 * Real.pi))⁻¹ ^ q) *
        ∫ r in Ioi (0 : ℝ), r ^ (q - 1) * Real.exp (-r ^ 2 / 2) * f r := by
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [euclidean_stdGaussian_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ q := by positivity
  simp only [ENNReal.toReal_ofReal (mul_nonneg hc (Real.exp_pos _).le), smul_eq_mul]
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin q)))
    (fun r ↦ ((Real.sqrt (2 * Real.pi))⁻¹ ^ q * Real.exp (-r ^ 2 / 2)) * f r)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  rw [← mul_assoc (q : ℝ), mul_assoc ((q : ℝ) * _)]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  ring

/-- Integrating the norm of a standard Gaussian vector against its chi density. -/
theorem integral_stdGaussian_norm_eq_chi {q : ℕ} (hq : 0 < q) (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin q), f ‖x‖ ∂stdGaussian _ =
      ∫ r, chiDensity q r * f r := by
  have h := integral_stdGaussian_norm hq (fun _ ↦ 1)
  rw [integral_chiKernel_nat_eq hq] at h
  simp only [integral_const, probReal_univ, one_smul, mul_one,
    integral_chiDensity hq] at h
  rw [integral_stdGaussian_norm hq, integral_chiKernel_nat_eq hq, ← mul_assoc, ← h, one_mul]

/-- Orthonormal coordinates give the same radial integral on an arbitrary Euclidean space. -/
theorem integral_stdGaussian_norm_eq_chi_finrank (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hq : 0 < Module.finrank ℝ E) (f : ℝ → ℝ) :
    ∫ x : E, f ‖x‖ ∂stdGaussian E = ∫ r, chiDensity (Module.finrank ℝ E) r * f r := by
  let e := (stdOrthonormalBasis ℝ E).repr
  have hm : MeasurePreserving e (stdGaussian E) (stdGaussian _) :=
    ⟨e.continuous.measurable, stdGaussian_map e⟩
  rw [← integral_stdGaussian_norm_eq_chi hq,
    ← hm.integral_comp e.toHomeomorph.measurableEmbedding (fun x ↦ f ‖x‖)]
  simp

/-- The length of a standard Gaussian vector in positive dimension has the chi law. -/
theorem map_norm_stdGaussian_eq_chi {q : ℕ} (hq : 0 < q) :
    (stdGaussian (EuclideanSpace ℝ (Fin q))).map (fun x ↦ ‖x‖) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (chiDensity q r)) := by
  have := isFiniteMeasure_withDensity_ofReal (integrable_chiDensity hq).2
  ext s hs
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  rw [← integral_indicator_one hs, ← integral_indicator_one hs,
    integral_map (by fun_prop) ((measurable_one.indicator hs).aestronglyMeasurable),
    integral_stdGaussian_norm_eq_chi hq, integral_withDensity_eq_integral_toReal_smul
      (measurable_chiDensity q).ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (chiDensity_nonneg hq _), smul_eq_mul]

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StudentTail.lean
section

/-! # Student upper tail as a Gaussian scale mixture

Conditioning on the independent chi radius of the denominator expresses the
Student upper tail as an average of standard normal upper tails.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open MeasureTheory

section

/-- The upper tail for `d` degrees of freedom, obtained by conditioning the
Student ratio on its chi-distributed denominator. -/
def studentTail (d : ℕ) (s : ℝ) : ℝ :=
  ∫ h : ℝ, chiDensity d h * normalTail (s / Real.sqrt d * h)

private lemma norm_chiDensity_mul_normalTail_le {d : ℕ} (hd : 0 < d) (k h : ℝ) :
    ‖chiDensity d h * normalTail (k * h)‖ ≤ chiDensity d h := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (chiDensity_nonneg hd h) (normalTail_nonneg _))]
  exact mul_le_of_le_one_right (chiDensity_nonneg hd h) (normalTail_le_one _)

lemma integrable_chiDensity_mul_normalTail {d : ℕ} (hd : 0 < d) (k : ℝ) :
    Integrable (fun h ↦ chiDensity d h * normalTail (k * h)) := by
  apply (integrable_chiDensity hd).mono'
  · exact ((measurable_chiDensity d).mul
      (normalTail_continuous.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  · exact ae_of_all _ (norm_chiDensity_mul_normalTail_le hd k)

theorem studentTail_continuous {d : ℕ} (hd : 0 < d) : Continuous (studentTail d) := by
  unfold studentTail
  apply continuous_of_dominated (bound := chiDensity d)
  · exact fun s ↦ (integrable_chiDensity_mul_normalTail hd (s / Real.sqrt d)).aestronglyMeasurable
  · exact fun s ↦ ae_of_all _ (norm_chiDensity_mul_normalTail_le hd (s / Real.sqrt d))
  · exact integrable_chiDensity hd
  · exact ae_of_all _ fun h ↦ continuous_const.mul
      (normalTail_continuous.comp ((continuous_id.div_const _).mul continuous_const))

theorem studentTail_nonneg (d : ℕ) (s : ℝ) : 0 ≤ studentTail d s := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [studentTail, chiDensity, chiNormalizer]
  · exact integral_nonneg fun h ↦ mul_nonneg (chiDensity_nonneg hd h) (normalTail_nonneg _)

theorem studentTail_le_one {d : ℕ} (hd : 0 < d) (s : ℝ) : studentTail d s ≤ 1 := by
  rw [← integral_chiDensity hd]
  exact integral_mono (integrable_chiDensity_mul_normalTail hd (s / Real.sqrt d))
    (integrable_chiDensity hd) fun h ↦ mul_le_of_le_one_right (chiDensity_nonneg hd h) (normalTail_le_one _)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StudentRatio.lean
section

/-! # Student tails as probabilities of Gaussian ratios -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open MeasureTheory ProbabilityTheory Set

section

/-- The upper tail of the ratio of a standard normal to an independent
normalized Gaussian radius, including the threshold endpoint. -/
theorem gaussianRatio_tail {d : ℕ} (hd : 0 < d) (s : ℝ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 1)).real
      {p | s ≤ Real.sqrt d * p.2 / ‖p.1‖} = studentTail d s := by
  let B : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | s ≤ Real.sqrt d * p.2 / ‖p.1‖}
  have hB : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
  let f (r : ℝ) := (gaussianReal 0 1).real {z | s ≤ Real.sqrt d * z / r}
  have hd' : 0 < Real.sqrt d := by positivity
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  calc
    _ = ∫ x : EuclideanSpace ℝ (Fin d), f ‖x‖ ∂stdGaussian _ := by
      change (((stdGaussian _).prod (gaussianReal 0 1)) B).toReal = _
      rw [Measure.prod_apply hB, ← integral_toReal (measurable_measure_prodMk_left hB).aemeasurable
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
      rfl
    _ = ∫ r, chiDensity d r * f r := integral_stdGaussian_norm_eq_chi hd _
    _ = studentTail d s := by
      apply integral_congr_ae
      filter_upwards with r
      by_cases hr : 0 < r
      · have hs : {z : ℝ | s ≤ Real.sqrt d * z / r} = Ici (s / Real.sqrt d * r) := by
          ext z
          simp only [mem_ofPred_eq, mem_Ici, le_div_iff₀ hr]
          rw [div_mul_eq_mul_div, div_le_iff₀ hd', mul_comm _ z]
        dsimp only [f]
        rw [hs]
        exact congrArg (chiDensity d r * ·) (measureReal_congr Ioi_ae_eq_Ici.symm)
      · simp [chiDensity, chiKernel, hr]

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StudentQuotient.lean
section

/-! # The finite-dimensional law of the coupled Student quotient -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open ProbabilityTheory MeasureTheory Filter
open scoped Topology

section

/-- The Gaussian vector forming the denominator of the Student quotient. -/
noncomputable def studentCoordinates (d : ℕ) (x : ℕ → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ x (i.val + 1))

/-- The denominator vector is a standard Gaussian independent of the numerator. -/
theorem studentCoordinates_hasLaw (d : ℕ) :
    HasLaw (fun x ↦ (studentCoordinates d x, x 0))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 1)) gaussianSequence := by
  have hfin : MeasurePreserving (fun (x : ℕ → ℝ) (i : Fin (d + 1)) ↦ x i)
      gaussianSequence (Measure.pi (fun _ ↦ gaussianReal 0 1)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianSequence, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi]
  have heuc : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (Measure.pi (fun _ ↦ gaussianReal 0 1)) (stdGaussian _) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hsplit := (measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (d + 1) ↦ ℝ) (fun _ ↦ gaussianReal 0 1) 0).comp hfin
  have hpair := ((heuc.prod (MeasurePreserving.id (gaussianReal 0 1))).comp
      (Measure.measurePreserving_swap.comp hsplit)).hasLaw
  convert hpair using 1
  funext x
  apply Prod.ext
  · ext i
    simp [studentCoordinates, Function.comp_def, MeasurableEquiv.piFinSuccAbove, Fin.tail]
  · rfl

theorem studentVariate_eq_norm (d : ℕ) (x : ℕ → ℝ) :
    studentVariate d x = Real.sqrt d * x 0 / ‖studentCoordinates d x‖ := by
  have hnorm : ‖studentCoordinates d x‖ ^ 2 = ∑ i ∈ Finset.range d, x (i + 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range]
    rfl
  rw [studentVariate, ← hnorm, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), div_div_eq_mul_div, mul_comm]

/-- The upper tail of the coupled quotient agrees exactly with its radial integral. -/
theorem studentVariate_tail_eq {d : ℕ} (hd : 0 < d) (s : ℝ) :
    gaussianSequence.real {x | s ≤ studentVariate d x} = studentTail d s := by
  simp_rw [studentVariate_eq_norm]
  exact ((studentCoordinates_hasLaw d).measureReal_eq
    (p := fun yz ↦ s ≤ Real.sqrt d * yz.2 / ‖yz.1‖)
    (measurableSet_le measurable_const (by fun_prop))).trans (gaussianRatio_tail hd s)

/-- The strict upper tail used in the manuscript has the same value.
Approach the threshold from above and use continuity of the radial tail. -/
theorem studentVariate_strictTail_eq {d : ℕ} (hd : 0 < d) (s : ℝ) :
    gaussianSequence.real {x | s < studentVariate d x} = studentTail d s := by
  let t (n : ℕ) := s + 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 s) := by
    simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add s
  have hprob : Tendsto (fun n ↦ gaussianSequence {x | t n ≤ studentVariate d x}) atTop
      (𝓝 (gaussianSequence {x | s < studentVariate d x})) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
        (measurableSet_lt measurable_const (measurable_studentVariate d))
        (fun _ ↦ measurableSet_le measurable_const (measurable_studentVariate d))
    filter_upwards with x
    by_cases hx : s < studentVariate d x
    · filter_upwards [ht.eventually_lt tendsto_const_nhds hx] with n hn
      exact iff_of_true hn.le hx
    · apply Eventually.of_forall
      intro n
      have hst : s < t n := lt_add_of_pos_right s (by positivity)
      exact iff_of_false (not_le.mpr ((le_of_not_gt hx).trans_lt hst)) hx
  have htail : Tendsto (fun n ↦ gaussianSequence.real {x | t n ≤ studentVariate d x}) atTop
      (𝓝 (studentTail d s)) := by
    simp_rw [studentVariate_tail_eq hd]
    exact (studentTail_continuous hd).continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hprob) htail

end

end SpectralBooks
end LinearAlgebra
end OAI

end

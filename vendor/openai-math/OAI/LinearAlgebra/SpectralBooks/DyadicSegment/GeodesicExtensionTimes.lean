-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.LinearAlgebra.SpectralBooks.RankProfileHistogram

-- OAI/LinearAlgebra/SpectralBooks/Scaling.lean
section

/-! # Logarithmic scaling of rectangular wire dimensions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology

noncomputable section

/-- The integer wire dimension at scale `N` and weight `w`. -/
def wireDimension (N : ℕ) (w : ℝ) : ℕ := ⌈(N : ℝ) ^ w⌉₊

theorem wireDimension_pos {N : ℕ} (hN : 0 < N) (w : ℝ) : 0 < wireDimension N w := by
  exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)

theorem wireDimension_log_ge {N : ℕ} (hN : 0 < N) (w : ℝ) :
    w * Real.logb 2 N ≤ Real.logb 2 (wireDimension N w) := by
  have h : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [← Real.logb_rpow_eq_mul_logb_of_pos h]
  exact Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos h w) (Nat.le_ceil _)

theorem dyadic_wireDimension_log_ge (k : ℕ) (w : ℝ) :
    (k : ℝ) * w ≤ Real.logb 2 (wireDimension (2 ^ k) w) := by
  have h := wireDimension_log_ge (N := 2 ^ k) (by positivity) w
  push_cast at h
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, mul_comm] at h
  exact h

/-- For positive scales and nonnegative weights, rounding costs a factor of at most two. -/
theorem wireDimension_le {N : ℕ} (hN : 1 ≤ N) {w : ℝ} (hw : 0 ≤ w) :
    (wireDimension N w : ℝ) ≤ 2 * (N : ℝ) ^ w := by
  have hp : 1 ≤ (N : ℝ) ^ w := Real.one_le_rpow (by exact_mod_cast hN) hw
  unfold wireDimension
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hp)]

/-- Rounding a wire dimension up adds at most one bit for nonnegative weights. -/
theorem wireDimension_log_le {N : ℕ} (hN : 0 < N) {w : ℝ} (hw : 0 ≤ w) :
    Real.logb 2 (wireDimension N w) ≤ 1 + w * Real.logb 2 N := by
  calc
    _ ≤ Real.logb 2 (2 * (N : ℝ) ^ w) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast wireDimension_pos hN w) (wireDimension_le hN hw)
    _ = _ := by rw [Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]

/-- The normalized logarithmic dimension converges to the wire weight. -/
theorem tendsto_log_wireDimension_div {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun N : ℕ ↦ Real.logb 2 (wireDimension N w) / Real.logb 2 N) atTop (𝓝 w) := by
  have ht : Tendsto (fun N : ℕ ↦ (Real.logb 2 N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((Real.tendsto_logb_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun N : ℕ ↦ (Real.logb 2 N)⁻¹ + w) atTop (𝓝 w) by
      simpa using ht.add_const w)
  · filter_upwards [eventually_gt_atTop 1] with N hN
    have hd := Real.logb_pos (b := 2) (by norm_num) (x := (N : ℝ)) (by exact_mod_cast hN)
    exact (le_div_iff₀ hd).mpr (wireDimension_log_ge (by omega) w)
  · filter_upwards [eventually_gt_atTop 1] with N hN
    have hd := Real.logb_pos (b := 2) (by norm_num) (x := (N : ℝ)) (by exact_mod_cast hN)
    apply (div_le_iff₀ hd).mpr
    rw [add_mul, inv_mul_cancel₀ hd.ne']
    exact wireDimension_log_le (by omega) hw

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Asymptotic.lean
section

/-! # From finite height bounds to arithmetic exponents

Evaluate the finite bound at base sizes `2 ^ k`. Rounding each dimension
up only increases its logarithmic load. The logarithm of a constant in
a polynomial cost bound contributes a fixed additive term, which disappears
when the inequality holds at every dyadic scale.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

noncomputable section

/-- Logarithmic site loads at the three rounded wire dimensions of base size `N`. -/
def scaledLoads (N : ℕ) (w12 w23 w31 : ℝ) : Fin 3 → ℝ :=
  loads (Real.logb 2 (wireDimension N w12)) (Real.logb 2 (wireDimension N w23))
    (Real.logb 2 (wireDimension N w31))

/-- The dyadic loads dominate the real weights multiplied by the scale exponent. -/
theorem dyadic_load_le (k : ℕ) (w12 w23 w31 : ℝ) (i : Fin 3) :
    (k : ℝ) * loads w12 w23 w31 i ≤ scaledLoads (2 ^ k) w12 w23 w31 i := by
  fin_cases i <;> dsimp [scaledLoads, loads] <;> rw [mul_add] <;>
    exact add_le_add (dyadic_wireDimension_log_ge _ _) (dyadic_wireDimension_log_ge _ _)

/-- A uniform polynomial bound at dyadic scales forces the growth exponent
to dominate the slope, independently of the multiplicative constant. -/
theorem le_of_dyadic_log_bound {u τ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (k : ℝ) * u ≤ Real.logb 2 (C * ((2 ^ k : ℕ) : ℝ) ^ (τ + ε))) : u ≤ τ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C, hC, hk⟩ := h ε hε
  by_contra! hlt
  obtain ⟨k, hlarge⟩ := exists_lt_nsmul (sub_pos.mpr hlt) (Real.logb 2 C)
  rw [nsmul_eq_mul] at hlarge
  have hbound := hk k
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_mul hC.ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hbound
  nlinarith only [hlarge, hbound]

/-- A polynomial upper bound on the finite height-test parameter implies
the corresponding test on exponent loads, with all positive slack removed. -/
theorem heightTest_of_polynomial_bound {w12 w23 w31 τ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      HeightTest (scaledLoads N w12 w23 w31) (Real.logb 2 (C * (N : ℝ) ^ (τ + ε)))) :
    HeightTest (loads w12 w23 w31) τ := by
  intro a ha
  let M := ∑ i, a i * loads w12 w23 w31 i
  let D := ∑ i, Real.sqrt (1 + a i ^ 2) - 1
  have hD : 0 < D := heightDenom_pos a
  change M ≤ τ * D
  apply (div_le_iff₀ hD).mp
  apply le_of_dyadic_log_bound
  intro ε hε
  obtain ⟨C, hC, hN⟩ := h ε hε
  refine ⟨C, hC, fun k => ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hD]
  have hstep : (k : ℝ) * M ≤ ∑ i, a i * scaledLoads (2 ^ k) w12 w23 w31 i := by
    dsimp only [M]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (dyadic_load_le k _ _ _ i) (ha i).le
  exact hstep.trans (hN (2 ^ k) (Nat.one_le_pow _ _ (by decide)) a ha)

/-- Height tests pass to the infimum of any nonempty set of admissible exponents. -/
theorem heightTest_sInf {m : Fin 3 → ℝ} {S : Set ℝ} (hS : S.Nonempty)
    (h : ∀ τ ∈ S, HeightTest m τ) : HeightTest m (sInf S) := by
  intro a ha
  have hD := heightDenom_pos a
  apply (div_le_iff₀ hD).mp
  exact le_csInf hS fun τ hτ => (div_le_iff₀ hD).mpr (h τ hτ a ha)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/DyadicSegment/GeodesicExtensionTimes.lean
section

/-! # Dyadic times for iterated midpoint segments

Rounding a nonnegative time down to the grid of mesh `2⁻ⁿ` gives nested
adjacent cells and converges to the original time.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Topology

namespace DyadicSegment

/-- The grid index immediately to the left of a nonnegative time. -/
def index (n : ℕ) (t : ℝ) : ℕ := ⌊(2 : ℝ) ^ n * t⌋₊

@[simp] theorem index_zero (n : ℕ) : index n 0 = 0 := by simp [index]

@[simp] theorem index_one (n : ℕ) : index n 1 = 2 ^ n := by
  simp only [index, mul_one]
  exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ n)

theorem index_mono (n : ℕ) : Monotone (index n) :=
  fun _ _ h ↦ Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem index_le (n : ℕ) {t : ℝ} (ht : t ≤ 1) : index n t ≤ 2 ^ n := by
  simpa using index_mono n ht

theorem index_refine (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    index (n + 1) t = 2 * index n t ∨ index (n + 1) t = 2 * index n t + 1 := by
  have hfloor : (index n t : ℝ) ≤ 2 ^ n * t := Nat.floor_le (by positivity)
  have hsucc : 2 ^ n * t < (index n t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 2 * index n t ≤ index (n + 1) t := by
    apply Nat.le_floor
    push_cast
    rw [pow_succ]
    linarith
  have hhi : index (n + 1) t < 2 * index n t + 2 := by
    apply (Nat.floor_lt (by positivity)).2
    push_cast
    rw [pow_succ]
    linarith
  omega

theorem tendsto_index_div {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (index n t : ℝ) / 2 ^ n) atTop (𝓝 t) := by
  have hmesh : Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hmesh) tendsto_const_nhds
  · intro n
    have h := Nat.lt_floor_add_one ((2 : ℝ) ^ n * t)
    change (2 : ℝ) ^ n * t < (index n t : ℝ) + 1 at h
    change t - 1 / 2 ^ n ≤ (index n t : ℝ) / 2 ^ n
    rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  · intro n
    apply (div_le_iff₀ (by positivity)).2
    rw [mul_comm]
    exact Nat.floor_le (by positivity)

end DyadicSegment

end

end SpectralBooks
end LinearAlgebra
end OAI

end

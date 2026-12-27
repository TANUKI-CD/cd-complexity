-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.QueryProgram
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding

-- OAI/Computability/BorderVNP/TeamScales.lean
section

/-!
# Team and processor sizes in the border diagonal

Equations (7.1) and (7.2) of *An explicit VNP family requires superpolynomial
border circuit size over every field* fix the epochs and the external communication
budget. The scale estimates here include the rounding of every processor's time block
in Lemma 7.1. Thresholds for the input length are uniform in the team size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamScales

open Filter

/-- Epochs in the shortening and packing procedure. -/
noncomputable def epochs (τ : ℝ) (n : ℕ) : ℕ := VPVNP.Compression.blockCount τ n

/-- Integral bit count at a real exponent. -/
noncomputable def width (n : ℕ) (e : ℝ) : ℕ := ⌊(n : ℝ) ^ e⌋₊

/-- Equation (7.1), with pack multiplicity `K` and initial batch `⌊n^α⌋`. -/
noncomputable def teams (α τ : ℝ) (K n : ℕ) : ℕ := width n α * K ^ epochs τ n

/-- Allowed bit-network volume in (7.2). -/
noncomputable def volume (τ : ℝ) (r n : ℕ) : ℝ := r * (n : ℝ) ^ (1 + τ / 20)

/-- External communication budget in (7.2), with `ξ = τ/5`. -/
noncomputable def exterior (ξ : ℝ) (r n : ℕ) : ℕ := r * width n (1 - ξ)

/-- Width of each processor's literal. -/
noncomputable def literal (α : ℝ) (n : ℕ) : ℕ := width n (1 - α / 3)

/-- Direct physical width from each processor to its counterpart on another team. -/
noncomputable def link (ξ : ℝ) (R n : ℕ) : ℕ := width n (1 - ξ) / R

/-- One processor's time block in the proof of Lemma 7.1. -/
noncomputable def block (ξ : ℝ) (n : ℕ) : ℕ := width n (1 - ξ / 3)

/-- Logical tick limit in Lemma 7.1, rounded after multiplying by the team size. -/
noncomputable def ticks (ξ : ℝ) (r n : ℕ) : ℕ := ⌊(r : ℝ) * (n : ℝ) ^ (1 - ξ / 2)⌋₊

/-- The initial cube dimension and selector tolerance can be fixed before choosing
the host geometry or the processor length. -/
theorem exists_cube_dimension :
    ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧
      100 * (2 * ((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ) + η) < 1 / 10 ^ 6 := by
  refine ⟨64, 1 / 10 ^ 10, by norm_num, ?_⟩
  have hpow : ((2 : ℝ) ^ (64 : ℕ)) ^ (-1 / 2 : ℝ) = ((2 : ℝ) ^ (32 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg]
  rw [hpow]
  norm_num

/-- Rational choices of the two shortening scales in §7.1, with `β = 1/10`.
Here `G` is the combined per-epoch growth constant inside the binary logarithm. -/
theorem exists_epoch_scales (a : ℕ) (ha : 0 < a) {G : ℝ} (hG : 1 ≤ G) :
    ∃ α τ : ℚ, 0 < α ∧ α < (1 / 10) / (10 ^ 5 * a) ∧ 0 < τ ∧ τ < α / 100 ∧
      (τ : ℝ) * Real.logb 2 G < (α : ℝ) / 10 := by
  let α : ℚ := (1 / 10) / (2 * 10 ^ 5 * a)
  have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
  have hα : 0 < α := by dsimp [α]; positivity
  have hαsmall : α < (1 / 10) / (10 ^ 5 * a) := by
    dsimp [α]
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    nlinarith
  have hαr : 0 < (α : ℝ) := by exact_mod_cast hα
  have hlog := Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hG
  have hden : 0 < 1 + Real.logb 2 G := by linarith
  obtain ⟨τ, hτ, hbounds⟩ := exists_rat_btwn (lt_min (show 0 < (α : ℝ) / 100 by positivity)
    (div_pos (show 0 < (α : ℝ) / 10 by positivity) hden))
  have ⟨ht, hg⟩ := lt_min_iff.mp hbounds
  refine ⟨α, τ, hα, hαsmall, Rat.cast_pos.mp hτ, ?_, ?_⟩
  · exact_mod_cast ht
  · have := (lt_div_iff₀ hden).mp hg
    linarith

/-- A bound for any multiplicative growth factor after the rounded number of epochs. -/
theorem epoch_growth_le {k τ e : ℝ} {n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hτ : 0 ≤ τ) (he : τ * Real.logb 2 k ≤ e) : k ^ epochs τ n ≤ (n : ℝ) ^ e := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  rw [epochs, VPVNP.Compression.blockCount, ← Real.rpow_natCast]
  calc
    _ ≤ k ^ (τ * Real.logb 2 n) := Real.rpow_le_rpow_of_exponent_le hk
      (Nat.floor_le (mul_nonneg hτ (Real.logb_nonneg (by norm_num) hn')))
    _ = (n : ℝ) ^ (τ * Real.logb 2 k) := by
      nth_rw 1 [← Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1)
        (zero_lt_one.trans_le hk)]
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
        show Real.logb 2 k * (τ * Real.logb 2 n) = Real.logb 2 n * (τ * Real.logb 2 k) by ring,
        Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_logb (by norm_num) (by norm_num) hnpos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' he

/-- The number of teams is at most `n^(2α)` even with the integer roundings. -/
theorem teams_le {α τ : ℝ} {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hτ : 0 ≤ τ) (hα : τ * Real.logb 2 K ≤ α) :
    (teams α τ K n : ℝ) ≤ (n : ℝ) ^ (2 * α) := by
  rw [teams, width, Nat.cast_mul, Nat.cast_pow, two_mul, Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ))]
  exact mul_le_mul (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
    (epoch_growth_le (by exact_mod_cast hK) hn hτ hα) (by positivity) (by positivity)

/-- Dividing the exterior budget among all other teams cannot exceed it. -/
theorem exterior_links_le (ξ : ℝ) (R n : ℕ) : (R - 1) * link ξ R n ≤ width n (1 - ξ) :=
  (Nat.mul_le_mul_right _ (Nat.sub_le R 1)).trans (Nat.mul_div_le _ _)

/-- Each exterior link retains the indicated power of the input length. -/
theorem link_lower {ξ e : ℝ} {R n : ℕ} (hn : 1 ≤ n) (hR : 0 < R)
    (hRe : (R : ℝ) ≤ (n : ℝ) ^ e) :
    width n (1 - ξ - e) ≤ link ξ R n := by
  rw [link, Nat.le_div_iff_mul_le hR, width, width]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ (n : ℝ) ^ (1 - ξ - e) * (n : ℝ) ^ e := mul_le_mul
      (Nat.floor_le (Real.rpow_nonneg (by positivity) _)) hRe (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ)), sub_add_cancel]

/-- Literal, optional pin field, and physical exterior fields give at most three blocks
of initialization records per processor. -/
theorem input_fields_le {α ξ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hξ : 0 ≤ ξ) (hα : ξ ≤ α)
    (R : ℕ) : 2 * literal α n + (R - 1) * link ξ R n ≤ 3 * block ξ n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hw : ∀ {a b : ℝ}, a ≤ b → width n a ≤ width n b :=
    fun hab => Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' hab)
  have ht : literal α n ≤ block ξ n := hw (by linarith)
  have hl := (exterior_links_le ξ R n).trans (hw (show 1 - ξ ≤ 1 - ξ / 3 by linarith))
  change _ ≤ 3 * width n (1 - ξ / 3)
  change literal α n ≤ width n (1 - ξ / 3) at ht
  omega

/-- Any fixed coefficient is eventually absorbed by increasing the exponent by a positive amount. -/
theorem eventually_rpow_gap {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop c, eventually_ge_atTop 1] with n hc hn
  calc
    _ ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by positivity) _)
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ)), sub_add_cancel]

/-- The team can schedule the logical tick budget despite unused ticks at each handoff.
The length threshold is independent of `r`, including a one-processor team. -/
theorem eventually_ticks_fit {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r →
      ticks ξ r n < r * (block ξ n - width n (1 / 2)) := by
  have hbig : 0 < 1 - ξ / 3 := by linarith
  filter_upwards [eventually_rpow_gap (show 1 - ξ / 2 < 1 - ξ / 3 by linarith) 4,
    eventually_rpow_gap (show 1 / 2 < 1 - ξ / 3 by linarith) 4,
    eventually_rpow_gap hbig 4] with n htime hidle hround
  rw [Real.rpow_zero, mul_one] at hround
  have hround' := Nat.lt_floor_add_one ((n : ℝ) ^ (1 - ξ / 3))
  have hidle' := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 / 2))
  change (width n (1 / 2) : ℝ) ≤ _ at hidle'
  change _ < (block ξ n : ℝ) + 1 at hround'
  have hpos := Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - ξ / 2)
  have hslack : (n : ℝ) ^ (1 - ξ / 2) + width n (1 / 2) < block ξ n := by linarith
  have hle : width n (1 / 2) ≤ block ξ n := by
    exact_mod_cast (show (width n (1 / 2) : ℝ) ≤ block ξ n by linarith)
  intro r hr
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have ht := Nat.floor_le (mul_nonneg hr'.le hpos)
  change (ticks ξ r n : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (1 - ξ / 2) at ht
  have hfit := ht.trans_lt (mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mpr hslack) hr')
  rwa [← Nat.cast_sub hle, ← Nat.cast_mul, Nat.cast_lt] at hfit

/-- For any fixed number of literal fields, all their deliveries are eventually
smaller than the exterior budget, uniformly in the team size. -/
theorem eventually_literals_le {α ξ : ℝ} (h : ξ < α / 3) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, c * r * literal α n ≤ exterior ξ r n := by
  filter_upwards [eventually_rpow_gap (show 1 - α / 3 < 1 - ξ by linarith) c] with n hn
  have hc : c * literal α n ≤ width n (1 - ξ) := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left
      (Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - α / 3)))
      (by positivity : 0 ≤ (c : ℝ))).trans hn
  intro r
  simpa [exterior, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left r hc

/-- With a positive pack exponent the team graph eventually contains arbitrarily
many vertices. This ensures there are intermediate teams for physical relay routing. -/
theorem eventually_many_teams {α : ℝ} (hα : 0 < α) (τ : ℝ) {K : ℕ} (hK : 0 < K) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, m ≤ teams α τ K n := by
  have h := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop (m : ℝ)] with n hn
  exact (Nat.le_floor hn).trans (Nat.le_mul_of_pos_right _ (pow_pos hK _))

/-- Rounded binary logarithm for address lengths and fixed powers of index overhead. -/
noncomputable def logWidth (r n : ℕ) : ℕ := ⌈Real.logb 2 (2 * (n : ℝ) * r)⌉₊

/-- Choose the exponent of the admissible team size after fixing all logarithmic costs.
The estimate includes the rounding needed to store the words. In §7.1 one uses
`γ = Δ/100` and the largest of the finitely many total degrees of these costs. -/
theorem exists_polylog_budget (D : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → ((logWidth r n : ℝ) ^ D) ≤ (n : ℝ) ^ γ := by
  let ω : ℝ := γ / (2 * ((D : ℝ) + 1))
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hbudget : 2 * ω * D ≤ γ := by
    have hden : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have heq : ω * (2 * ((D : ℝ) + 1)) = γ := div_mul_cancel₀ γ hden.ne'
    linarith
  have hlog := ((isLittleO_log_rpow_atTop hω).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (Real.log_pos (by norm_num : 1 < (2 : ℝ)))
  refine ⟨ω, hω, ?_⟩
  filter_upwards [hlog, eventually_rpow_gap (show ω < 2 * ω by linarith) 4,
    eventually_ge_atTop 1] with n hl hlarge hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hnω : 1 ≤ (n : ℝ) ^ ω := Real.one_le_rpow hn' hω.le
  have hl' : Real.logb 2 n ≤ (n : ℝ) ^ ω := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).mpr
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le ω), mul_comm] using hl
  intro r hr hrmax
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos := zero_lt_one.trans_le hr'
  have hrl : Real.logb 2 r ≤ (n : ℝ) ^ ω :=
    (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) hrpos).mpr hrmax
  have hnn : 1 ≤ 2 * (n : ℝ) * r := by nlinarith
  have hlr := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hnn)
  change (logWidth r n : ℝ) < Real.logb 2 (2 * (n : ℝ) * r) + 1 at hlr
  rw [Real.logb_mul (by positivity) hrpos.ne', Real.logb_mul (by norm_num) hnpos.ne',
    Real.logb_self_eq_one (by norm_num)] at hlr
  have hwidth : (logWidth r n : ℝ) ≤ (n : ℝ) ^ (2 * ω) := by linarith
  calc
    _ ≤ ((n : ℝ) ^ (2 * ω)) ^ D := pow_le_pow_left₀ (by positivity) hwidth D
    _ = (n : ℝ) ^ ((2 * ω) * D) := by
      rw [Real.rpow_mul hnpos.le (2 * ω) (D : ℝ), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' hbudget

/-- All fixed multiples of the per-processor sorting traffic eventually fit in
`n` physical inputs, for the *same* positive exponent `ω`. This includes both
the word size and the bitonic layer count in the fixed power `D`. -/
theorem eventually_sorting_links (D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → c * block ξ n * logWidth r n ^ D ≤ n := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget D (show 0 < ξ / 6 by positivity)
  refine ⟨ω, hω, fun c => ?_⟩
  filter_upwards [hpoly, eventually_rpow_gap (show 1 - ξ / 3 + ξ / 6 < 1 by linarith) c,
    eventually_ge_atTop 1] with n hp hgap hn
  intro r hr hrmax
  have hblock := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - ξ / 3))
  have hlocal := mul_le_mul hblock (hp r hr hrmax) (by positivity) (by positivity)
  change (block ξ n : ℝ) * (logWidth r n : ℝ) ^ D ≤ _ at hlocal
  rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ))] at hlocal
  rw [Real.rpow_one] at hgap
  have htotal := (mul_le_mul_of_nonneg_left hlocal (by positivity : 0 ≤ (c : ℝ))).trans hgap
  rw [← mul_assoc] at htotal
  exact_mod_cast htotal

end TeamScales

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdvice.lean
section

/-!
# The parameter and advice scales at the border

Section 9 takes a batch size `r = ⌊2^(n^ρ)⌋`, a hypothesized circuit size
`m₀ = ⌊2^(n^σ)⌋`, and `M = m₀ + n + ⌈log₂(r+1)⌉`. The residue advice,
the matrix pin and the path algorithm occupy only a polynomial in `M`.
The estimates below use the exact integer roundings from the manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

/-- Stretched-exponential integer bound used for both the candidate size
and the much larger number of processors. -/
noncomputable def stretch (a : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) ^ a)⌋₊

/-- Size parameter for the chart, finite field and residue algorithm. -/
noncomputable def adviceScale (σ ρ : ℝ) (n : ℕ) : ℕ :=
  stretch σ n + n + Nat.clog 2 (stretch ρ n + 1)

private theorem eventually_rpow_le_stretch {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ a ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ) := by
  have hs := (tendsto_rpow_atTop hσ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ho := ((isLittleO_rpow_exp_pos_mul_atTop (a / σ)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))).comp_tendsto hs).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [ho] with n hn
  change ‖((n : ℝ) ^ σ) ^ (a / σ)‖ ≤ 1 / 2 * ‖Real.exp (Real.log 2 * (n : ℝ) ^ σ)‖ at hn
  rw [← Real.rpow_mul (Nat.cast_nonneg _), show σ * (a / σ) = a by field_simp,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    at hn
  linarith

private theorem clog_stretch_le {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 ≤ ρ) :
    ∀ᶠ n : ℕ in atTop, Nat.clog 2 (stretch ρ n + 1) ≤ stretch σ n := by
  filter_upwards [eventually_rpow_le_stretch hσ ρ, eventually_ge_atTop 1] with n hn hnpos
  have hone := Real.one_le_rpow (show 1 ≤ (n : ℝ) by exact_mod_cast hnpos) hρ
  have hf := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) ^ σ))
  change _ < (stretch σ n : ℝ) + 1 at hf
  have hexp : (n : ℝ) ^ ρ ≤ (stretch σ n : ℝ) := by
    linarith
  have hlt : (n : ℝ) ^ ρ < (stretch σ n : ℝ) := by
    by_cases heq : (n : ℝ) ^ ρ = 1
    · have h : 2 ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ) := by linarith
      have hh : 2 ≤ stretch σ n := Nat.le_floor h
      rw [heq]
      exact_mod_cast (by omega : 1 < stretch σ n)
    · linarith
  have hb := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
  rw [Real.rpow_natCast] at hb
  have hlo := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ ρ))
  change (stretch ρ n : ℝ) ≤ _ at hlo
  have hlt' : stretch ρ n < 2 ^ stretch σ n := by exact_mod_cast hlo.trans_lt hb
  exact Nat.clog_le_of_le_pow hlt'

/-- A single threshold in `n` suffices for all sufficiently small quantities
with a *fixed* polynomial bound in `M`, including their constant factors.
The coefficients and exponents of the polynomial may depend on the chosen
shortening, field characteristic, and fixed algorithm. -/
theorem advice_polynomial_lt_batch {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (A d : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * adviceScale σ ρ n ^ d < stretch ρ n := by
  have hgap := (tendsto_rpow_atTop (sub_pos.mpr hσρ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  let K : ℕ := A * 3 ^ d + 2
  filter_upwards [clog_stretch_le hσ (hσ.trans hσρ).le, eventually_rpow_le_stretch hσ 1,
    hgap.eventually_ge_atTop (d + (K : ℝ) + 1), eventually_ge_atTop 1] with n hlog hn hgap hnpos
  rw [Real.rpow_one] at hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hnpos
  have hpos := zero_lt_one.trans_le hn'
  let x : ℝ := (n : ℝ) ^ σ
  have hx : 1 ≤ x := Real.one_le_rpow hn' hσ.le
  have hm : (adviceScale σ ρ n : ℝ) ≤ 3 * 2 ^ x := by
    have hb := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ))
    have hb' : (stretch σ n : ℝ) ≤ 2 ^ x := hb
    have hl' : (Nat.clog 2 (stretch ρ n + 1) : ℝ) ≤ stretch σ n := by exact_mod_cast hlog
    simp only [adviceScale, Nat.cast_add]
    change 2 * (n : ℝ) ≤ 2 ^ x at hn
    linarith
  have hKnat : K ≤ 2 ^ K := (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hK : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hKnat
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hdom : x * d + K ≤ (n : ℝ) ^ ρ := by
    have hg := mul_le_mul_of_nonneg_right hgap hxpos.le
    change (_ : ℝ) * x ≤ (n : ℝ) ^ (ρ - σ) * (n : ℝ)^σ at hg
    rw [← Real.rpow_add hpos, sub_add_cancel] at hg
    have hKx := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg K)
    nlinarith
  have hbig : (A : ℝ) * (adviceScale σ ρ n : ℝ) ^ d + 1 < (2 : ℝ) ^ ((n : ℝ) ^ ρ) := by
    let y : ℝ := 2 ^ (x * d)
    have hy : 1 ≤ y := Real.one_le_rpow (by norm_num) (by positivity)
    have hpd := pow_le_pow_left₀ (Nat.cast_nonneg _) hm d
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ)^x) d, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)] at hpd
    have hp := mul_le_mul_of_nonneg_left hpd (Nat.cast_nonneg A)
    calc
      _ < (K : ℝ) * y := by
        change (A : ℝ) * _ ≤ (A : ℝ) * (3 ^ d * y) at hp
        simp only [K, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith
      _ ≤ (2 : ℝ) ^ (K : ℝ) * y := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = (2 : ℝ) ^ (x * d + K) := by rw [Real.rpow_add (by norm_num)]; dsimp [y]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdom
  exact Nat.succ_le_iff.mp (Nat.le_floor (by push_cast; linarith : ((A * adviceScale σ ρ n ^ d + 1 : ℕ) : ℝ) ≤ _))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmissibleRange.lean
section

/-! # Intersecting processor bounds before the two stretch exponents are chosen -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

/-- A single processor-length threshold covers every batch in the stated range. -/
def AdmissibleRange (ω : ℝ) (p : ℕ → ℕ → Prop) :=
  ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → p n r

/-- Shrinking the batch exponent preserves all the uniform estimates. -/
theorem AdmissibleRange.shrink {p : ℕ → ℕ → Prop} {u v : ℝ}
    (h : AdmissibleRange v p) (huv : u ≤ v) : AdmissibleRange u p := by
  filter_upwards [h,eventually_ge_atTop 1] with n hn one
  intro r hr room
  exact hn r hr (room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one : (1:ℝ) ≤ n) huv)))

theorem stretch_one (ρ : ℝ) (n : ℕ) : 1 ≤ stretch ρ n :=
  Nat.le_floor (show ((1:ℕ):ℝ) ≤ (2:ℝ)^((n:ℝ)^ρ) from
    by simpa using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Evaluate a previously chosen length window at the actual rounded team size. -/
theorem AdmissibleRange.stretched {p : ℕ → ℕ → Prop} {ω ρ : ℝ}
    (h : AdmissibleRange ω p) (inside : ρ ≤ ω) :
    ∀ᶠ n : ℕ in atTop, p n (stretch ρ n) := by
  filter_upwards [h.shrink inside] with n hn
  exact hn _ (stretch_one ..) (Nat.floor_le (by positivity))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScales.lean
section

/-!
# Numerical room for the cube balancing and packet schedule

The alphabet ceiling, the fixed packet block, and the sparse list operations
in Section 8 use the same `n` as the processor scales in Section 7. The
bounds below are eventual in `n`, uniformly for the multiplicities in the paper.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Filter

/-- The alphabet size in Section 8.1. -/
noncomputable def alphabet (α : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (3*α)⌉₊

/-- The number of full product labels. -/
noncomputable def labelCount (α : ℝ) (a n : ℕ) : ℕ := (alphabet α n)^a

/-- Any fixed power of the product-label count fits the prescribed exponent
with a small allowance for the alphabet rounding. -/
theorem eventually_labelCount_power {α : ℝ} (hα : 0 < α) (a k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (labelCount α a n : ℝ)^k ≤ (n : ℝ)^(4*α*a*k) := by
  filter_upwards [TeamScales.eventually_rpow_gap (show 3*α < 4*α by linarith) 2,
    eventually_ge_atTop 1] with n hg hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ)^(3*α) := Real.one_le_rpow hn' (by positivity)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(3*α) by positivity)
  have h : (alphabet α n : ℝ) ≤ (n:ℝ)^(4*α) := by unfold alphabet; linarith
  calc
    _ ≤ (((n:ℝ)^(4*α))^a)^k := by unfold labelCount; push_cast; gcongr
    _ = _ := by
      rw [← Real.rpow_natCast _ a, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity)]

/-- The explicit variance estimate fits the squared slack in Lemma 8.2,
uniformly for every larger total volume and every smaller cell incidence cap. -/
theorem eventually_balancing_slack {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (hgap : 24*α*a + 1/4 < 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (W M : ℝ), (n:ℝ)^(1-ξ)/2 ≤ W →
      0 ≤ M → M ≤ (n:ℝ)^(1/4 : ℝ) →
      let Z : ℝ := labelCount α a n
      Z^2*(4*W*M) + Z*(W*M) ≤ (W/Z^2)^2 := by
  filter_upwards [eventually_labelCount_power hα a 6, TeamScales.eventually_rpow_gap hgap 10,
    eventually_ge_atTop 1] with n hZ hg hn
  intro W M hW hM hMn Z
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 1 ≤ alphabet α n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn' _)
  have hone : 1 ≤ Z := by change (1 : ℝ) ≤ ((alphabet α n)^a : ℕ); exact_mod_cast one_le_pow₀ ha
  have hzp : 0 < Z := zero_lt_one.trans_le hone
  have hw0 : 0 ≤ W := (by positivity : 0 ≤ (n:ℝ)^(1-ξ)/2).trans hW
  have hcombined : 5*Z^6*M ≤ W := by
    have h1 : 10*Z^6*M ≤ (n:ℝ)^(1-ξ) := by
      apply le_trans _ hg
      calc
        _ ≤ 10*((n:ℝ)^(4*α*a*(6:ℕ)))*(n:ℝ)^(1/4 : ℝ) := by gcongr
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hn']; congr 2; push_cast; ring
    linarith only [h1,hW]
  have h5 : Z^5 ≤ Z^6 := pow_le_pow_right₀ hone (by decide)
  have hM5 := mul_le_mul_of_nonneg_right h5 hM
  have hc : (4*Z^6*M + Z^5*M)*W ≤ W*W :=
    mul_le_mul_of_nonneg_right (by linarith only [hcombined,hM5]) hw0
  rw [div_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hc]

/-- The sparse work expression in Lemma 8.2 includes two descriptor factors,
ten label factors, and a `polylog(nr)` budget bounded by `n^γ`. -/
theorem eventually_balancing_work {α γ : ℝ} (hα : 0 < α) (a : ℕ) (K : ℝ)
    (hK : 0 ≤ K) (hgap : 9/10 + 2/100 + 40*α*a + γ < 95/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V H : ℝ), 0 ≤ r → 0 ≤ V → V ≤ K*r*(n:ℝ)^(9/10 : ℝ) →
      0 ≤ H → H ≤ (n:ℝ)^γ →
      V*(n:ℝ)^(2/100 : ℝ)*(labelCount α a n : ℝ)^10*H < r*(n:ℝ)^(95/100 : ℝ) ∨ r = 0 := by
  filter_upwards [eventually_labelCount_power hα a 10,
    TeamScales.eventually_rpow_gap hgap (K+1), eventually_ge_atTop 1] with n hZ hg hn
  intro r V H hr hV hVK hH hHn
  rcases hr.eq_or_lt with hr0 | hr0
  · exact Or.inr hr0.symm
  left
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let e := (9/10 + 2/100 + 40*α*a + γ : ℝ)
  calc
    _ ≤ (K*r*(n:ℝ)^(9/10 : ℝ))*(n:ℝ)^(2/100 : ℝ)*
        (n:ℝ)^(4*α*a*(10:ℕ))*(n:ℝ)^γ := by gcongr
    _ = r*(K*(n:ℝ)^e) := by
      have he : e = 9/10 + 2/100 + 4*α*a*(10:ℕ) + γ := by dsimp [e]; ring
      rw [he, Real.rpow_add hn', Real.rpow_add hn', Real.rpow_add hn']; ring
    _ < r*((K+1)*(n:ℝ)^e) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (lt_add_one K) (Real.rpow_pos_of_pos hn' _)) hr0
    _ ≤ _ := mul_le_mul_of_nonneg_left hg hr

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeMeanClock.lean
section

/-! # Clock and word capacity of the public incident-row label scan

The native table uses a constant number of instructions per incident record and label-bin trial.
Its costs depend on the number of records, while the integers in its comparisons depend on the
sum of their widths. These bounds keep the two dependencies separate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open TeamScales Filter

/-- A simultaneous bound for the initialization, all trial scores and the commit scans.
The alphabet factor allows the three nested loops over a candidate and an ordered bin. -/
def scanEnvelope (K cells degree Z : ℕ) : ℕ := K*(cells+1)*(degree+1)*(Z+1)^6

/-- Under the sparse Section 7.3 descriptor bounds the full label scan is strictly within the
public budget, uniformly for every positive team size. -/
theorem eventually_scanEnvelope {α : ℝ} (hα : 0 < α) (a : ℕ)
    (small : α*a < 1/10^6) (K B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r cells degree : ℕ, 1 ≤ r →
      (cells : ℝ) ≤ B*r*(n : ℝ)^(9/10 : ℝ) → (degree : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) →
      (scanEnvelope K cells degree (labelCount α a n) : ℝ) < r*(n : ℝ)^(95/100 : ℝ) := by
  let e : ℝ := 9/10+1/100+4*α*a*6
  have gap : e < 95/100 := by dsimp [e]; linarith only [small]
  let C := (K:ℝ)*(B+1)*2*2^6
  filter_upwards [eventually_labelCount_power hα a 6, eventually_rpow_gap gap (C+1),
    eventually_ge_atTop 1] with n hZ hC hn
  intro r cells degree hr hv hm
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have npos := zero_lt_one.trans_le hn'
  have rpos := zero_lt_one.trans_le hr'
  have oneV : 1 ≤ r*(n:ℝ)^(9/10 : ℝ) := one_le_mul_of_one_le_of_one_le hr' (Real.one_le_rpow hn' (by norm_num))
  have hcells : (cells:ℝ)+1 ≤ (B+1)*r*(n:ℝ)^(9/10:ℝ) := by
    rw [add_mul,one_mul,add_mul]; exact add_le_add hv oneV
  have hdegree : (degree:ℝ)+1 ≤ 2*(n:ℝ)^(1/100:ℝ) := by
    rw [two_mul]; exact add_le_add hm (Real.one_le_rpow hn' (by norm_num))
  have halph : 0 < alphabet α n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos npos _)
  have hzpos : 1 ≤ labelCount α a n := pow_pos halph a
  have hz : (labelCount α a n:ℝ)+1 ≤ 2*labelCount α a n := by
    have hz' : 1 ≤ (labelCount α a n:ℝ) := by exact_mod_cast hzpos
    linarith only [hz']
  have hz6 := pow_le_pow_left₀ (by positivity : 0 ≤ (labelCount α a n:ℝ)+1) hz 6
  rw [mul_pow] at hz6
  calc
    _ = (K:ℝ)*((cells:ℝ)+1)*((degree:ℝ)+1)*((labelCount α a n:ℝ)+1)^6 := by
      simp [scanEnvelope]
    _ ≤ K*((B+1)*r*(n:ℝ)^(9/10:ℝ))*(2*(n:ℝ)^(1/100:ℝ))*(2^6*(n:ℝ)^(4*α*a*(6:ℕ))) := by
      gcongr
      exact hz6.trans (mul_le_mul_of_nonneg_left hZ (by positivity))
    _ = r*(C*(n:ℝ)^e) := by dsimp [e,C]; rw [Real.rpow_add npos,Real.rpow_add npos]; ring
    _ < r*((C+1)*(n:ℝ)^e) := by gcongr; exact lt_add_one _
    _ ≤ _ := mul_le_mul_of_nonneg_left hC rpos.le

/-- The chosen team word width can hold any fixed polynomial in the address scale,
uniformly over all team sizes. -/
theorem eventually_polynomial_word (d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r w : ℕ, 1 ≤ r →
    logWidth r n ^ 2 ≤ w → (2*n*r)^d < 2^w := by
  filter_upwards [eventually_ge_atTop (2^(d+1))] with n hn
  intro r w hr hw
  have hex : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth; rw [← Real.natCeil_logb_natCast]; norm_cast
  have hm : n ≤ 2*n*r := (by omega : n ≤ 2*n).trans (Nat.le_mul_of_pos_right _ hr)
  have hx : 2*n*r ≤ 2^logWidth r n := by rw [hex]; exact Nat.le_pow_clog (by decide) _
  have hd : d < logWidth r n := by
    have he := (hn.trans hm).trans hx
    exact Nat.lt_of_succ_le ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp he)
  calc
    _ ≤ (2^logWidth r n)^d := Nat.pow_le_pow_left hx _
    _ = 2^(logWidth r n*d) := (pow_mul ..).symm
    _ < 2^(logWidth r n^2) := by rw [sq]; exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left hd (by omega))
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hw

/-- All ordinary natural operands of the label score and any polynomial base address fit a
single permitted team word. The bound includes every directed bin and every data bin. -/
theorem eventually_label_word {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hξ : 0 ≤ ξ) (K d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r R w base : ℕ, 1 ≤ r → R ≤ n →
    logWidth r n^2 ≤ w → base ≤ (2*n*r)^d →
    let W := exterior ξ r n*R
    let Z := labelCount α a n
    base + K*(W+1)^2*(Z+1)^6 < 2^w := by
  filter_upwards [eventually_labelCount_power hα a 1, eventually_polynomial_word (max d 11 + 1),
    eventually_ge_atTop (max K 1)] with n hZ word hn
  intro r R w base hr hR hw hb W Z
  have hn' : 1 ≤ n := (le_max_right ..).trans hn
  have hone : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hlabel : Z ≤ n := by
    have h := hZ.trans (Real.rpow_le_rpow_of_exponent_le hone (show 4*α*a*(1:ℕ) ≤ 1 by norm_num only [Nat.cast_one,mul_one]; linarith only [small]))
    simpa using h
  have hfloor : width n (1-ξ) ≤ n := by
    apply Nat.floor_le_of_le
    simpa using (Real.rpow_le_rpow_of_exponent_le hone (show 1-ξ ≤ 1 by linarith only [hξ]))
  let x := 2*n*r
  have hrn : 1 ≤ n*r := Nat.mul_pos hn' hr
  have hnr : n ≤ n*r := Nat.le_mul_of_pos_right n hr
  have hx : 2 ≤ x := by dsimp [x]; rw [Nat.mul_assoc]; omega
  have hW : W+1 ≤ x^2 := by
    have h : W ≤ (n*r)*n := by dsimp [W,exterior]; calc
      r*width n (1-ξ)*R ≤ r*n*n := by gcongr
      _ = _ := by ring
    have hh := (Nat.mul_le_mul_left (n*r) hnr)
    dsimp [x]; rw [Nat.mul_assoc 2 n r,sq]; nlinarith only [h,hh,hrn,pow_pos (show 0 < n*r from hrn) 2]
  have hZx : Z+1 ≤ x := by dsimp [x]; rw [Nat.mul_assoc]; omega
  have hk : K ≤ x := by have := (le_max_left K 1).trans hn; dsimp [x]; rw [Nat.mul_assoc]; omega
  have hcalc : K*(W+1)^2*(Z+1)^6 ≤ x^11 := calc
    _ ≤ x*(x^2)^2*x^6 := by gcongr
    _ = _ := by ring
  have hxd := Nat.pow_le_pow_right (by omega : 0 < x) (le_max_left d 11)
  have hxv := Nat.pow_le_pow_right (by omega : 0 < x) (le_max_right d 11)
  calc
    _ ≤ x^(max d 11)+x^(max d 11) := Nat.add_le_add (hb.trans hxd) (hcalc.trans hxv)
    _ ≤ x^(max d 11+1) := by rw [pow_succ,← Nat.mul_two]; exact Nat.mul_le_mul_left _ hx
    _ < _ := word r w hr hw

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/SignedPaths.lean
section

/-!
# The signed path count in §2.2

We use the self-delimiting two-tape program format of `VPVNP.UniversalMachine`. A halt in
state one returns minus one when the work tape head reads binary one (symbol two), and plus
one otherwise. State zero, malformed inputs and timeouts return zero. A Boolean string has
one slot per tick. At deterministic steps and after a halt, only zero is valid padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP.UniversalMachine

/-- Signed output observed at the end of a clocked run. -/
def haltOutput {extra : ℕ} (c : Config extra) : ℤ :=
  if c.state.val = 1 then (if c.secondTape.head = 2 then -1 else 1) else 0

/-- Sum of the signed leaves in the binary computation tree, including a halt at time zero. -/
def signedPaths (p : Program) : ℕ → Config p.extra → ℤ
  | 0, c => haltOutput c
  | fuel + 1, c =>
    if c.state.val = 1 then haltOutput c else if c.state.val = 0 then 0 else
      match branches p c with
      | .stop => 0
      | .one a => signedPaths p fuel (advance c a)
      | .two a b => signedPaths p fuel (advance c a) + signedPaths p fuel (advance c b)

private theorem signedPaths_halt (p : Program) (t : ℕ) (c : Config p.extra)
    (h : c.state.val = 1) : signedPaths p t c = haltOutput c := by
  cases t <;> simp [signedPaths, h]

private theorem signedPaths_reject (p : Program) (t : ℕ) (c : Config p.extra)
    (h : c.state.val = 0) : signedPaths p t c = 0 := by
  cases t <;> simp [signedPaths, haltOutput, h]

private theorem signedPaths_succ (p : Program) (t : ℕ) (c : Config p.extra) :
    signedPaths p (t + 1) c =
      signedPaths p t (choiceStep p c false) + signedPaths p t (choiceStep p c true) := by
  have hbad := signedPaths_reject p t (reject c) rfl
  by_cases ha : c.state.val = 1
  · simp [signedPaths, choiceStep, ha, hbad, signedPaths_halt p t c ha]
  by_cases hr : c.state.val = 0
  · simp [signedPaths, choiceStep, hr, signedPaths_reject p t c hr]
  cases h : branches p c <;> simp [signedPaths, choiceStep, ha, hr, h, hbad]

/-- One canonical zero-padded choice string per path, weighted by the output of that path. -/
theorem signedPaths_eq_sum (p : Program) (t : ℕ) (c : Config p.extra) :
    signedPaths p t c =
      ∑ w : Fin t → Bool, haltOutput ((List.ofFn w).foldl (choiceStep p) c) := by
  induction t generalizing c with
  | zero => simp [signedPaths]
  | succ t ih =>
    rw [signedPaths_succ, ih, ih,
      ← (Fin.consEquiv (fun _ : Fin (t + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp [Fin.consEquiv]

/-- A single deterministically verified witness for the coefficient of input `x`. -/
def signedWitness {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) : ℤ :=
  match decode (List.ofFn x) with
  | none => 0
  | some p => haltOutput ((List.ofFn w).foldl (choiceStep p) (initial p (List.ofFn x)))

/-- The integer coefficient `U*_n(x)` in (2.1) of the border-circuit paper. -/
def signedCount {n : ℕ} (x : Fin n → Bool) : ℤ :=
  match decode (List.ofFn x) with
  | none => 0
  | some p => signedPaths p (n ^ 100) (initial p (List.ofFn x))

/-- The signed path sum is an ordinary finite Boolean witness sum over the integers. -/
theorem signedCount_eq_sum_witnesses {n : ℕ} (x : Fin n → Bool) :
    signedCount x = ∑ w, signedWitness x w := by
  cases h : decode (List.ofFn x) <;> simp [signedCount, signedWitness, h, signedPaths_eq_sum]

/-- A witness is weighted by one of the three allowed signed outputs. -/
theorem abs_signedWitness_le {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    |signedWitness x w| ≤ 1 := by
  cases h : decode (List.ofFn x) <;> simp only [signedWitness, h, haltOutput]
  · decide
  · split_ifs <;> decide

/-- The verifier returns exactly one of the three output labels permitted by the manuscript. -/
theorem signedWitness_values {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    signedWitness x w = 0 ∨ signedWitness x w = 1 ∨ signedWitness x w = -1 :=
  Int.abs_le_one_iff.mp (abs_signedWitness_le x w)

/-- The coefficient magnitude bound from §2.2, with binary branching and clock `n^100`. -/
theorem abs_signedCount_le {n : ℕ} (x : Fin n → Bool) :
    |signedCount x| ≤ 2 ^ (n ^ 100) := by
  rw [signedCount_eq_sum_witnesses]
  calc
    _ ≤ ∑ w, |signedWitness x w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : Fin (n ^ 100) → Bool, (1 : ℤ) :=
      Finset.sum_le_sum fun w _ => abs_signedWitness_le x w
    _ = _ := by simp

/-- On a nonempty all-zero input the empty program halts immediately with output plus one. -/
theorem signedCount_allFalse {n : ℕ} (hn : 0 < n) :
    signedCount (fun _ : Fin n => false) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [signedCount, List.ofFn_succ, decode_false_cons]
  rw [signedPaths_halt _ _ _ rfl]
  rfl

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/SignedFamily.lean
section

/-!
# The signed polynomial of equation (2.1)

Every monomial chooses one variable at each bit position. Its integer coefficient
counts positive halts minus negative halts under the `n ^ 100` simulated-step clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

/-- The signed universal path-count polynomial on the paired bit variables. -/
noncomputable def Pstar (n : ℕ) : MvPolynomial (Fin n × Bool) ℤ :=
  VPVNP.pairedPolynomial signedCount

/-- Base change sends the integer path sums to their images in the coefficient ring. -/
theorem map_Pstar {R : Type*} [CommRing R] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom R) (Pstar n) =
      VPVNP.pairedPolynomial (fun x => (signedCount x : R)) :=
  VPVNP.map_pairedPolynomial _ _

/-- The coefficient query addressed by a bit word is its signed path sum. -/
@[simp] theorem coeff_Pstar {n : ℕ} (x : Fin n → Bool) :
    (Pstar n).coeff (VPVNP.pairedExponent x) = signedCount x :=
  VPVNP.coeff_pairedPolynomial _ _

/-- Each term has one variable from each pair and hence is homogeneous of degree `n`. -/
theorem Pstar_isHomogeneous (n : ℕ) : (Pstar n).IsHomogeneous n :=
  VPVNP.pairedPolynomial_isHomogeneous _

/-- A single bit-position variable has exponent at most one. -/
theorem Pstar_multilinear (n : ℕ) (z : Fin n × Bool) : (Pstar n).degreeOf z ≤ 1 :=
  VPVNP.pairedPolynomial_multilinear _ _

/-- The all-zero nonempty word starts already halted with value one. Its monomial
survives in every nontrivial coefficient ring, even when signed path counts cancel. -/
theorem totalDegree_map_Pstar {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    (MvPolynomial.map (Int.castRingHom R) (Pstar n)).totalDegree = n := by
  rw [map_Pstar]
  by_cases hn : n = 0
  · subst n
    exact Nat.le_zero.mp (VPVNP.pairedPolynomial_isHomogeneous _).totalDegree_le
  · apply VPVNP.pairedPolynomial_totalDegree _ (fun _ => false)
    simp [signedCount_allFalse (Nat.pos_of_ne_zero hn)]

/-- The structural assertions of Theorem 1.1 hold after arbitrary field specialization. -/
theorem Pstar_structure (F : Type*) [Field F] (n : ℕ) :
    Fintype.card (Fin n × Bool) = 2 * n ∧
    (MvPolynomial.map (Int.castRingHom F) (Pstar n)).IsHomogeneous n ∧
    (MvPolynomial.map (Int.castRingHom F) (Pstar n)).totalDegree = n ∧
    ∀ z, (MvPolynomial.map (Int.castRingHom F) (Pstar n)).degreeOf z ≤ 1 := by
  have h := totalDegree_map_Pstar (R := F) n
  rw [map_Pstar] at h ⊢
  exact ⟨by simp [Nat.mul_comm], VPVNP.pairedPolynomial_isHomogeneous _, h,
    VPVNP.pairedPolynomial_multilinear _⟩

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteOutput.lean
section

/-!
# The finite-field universal path tensor of §2.2

Fix a numbering of a finite field. Its output code marks exactly one of the first
`card F` work-tape cells at and to the right of the halting head. A binary one marks
a cell. Blanks and binary zeros leave it unmarked. Invalid codes contribute zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FPath

open VPVNP.UniversalMachine

variable (F : Type*) [Field F] [Fintype F]

/-- The fixed field code places a one in the numbered position of the element. -/
noncomputable def code (a : F) (i : Fin (Fintype.card F)) : Bool :=
  decide (i = Fintype.equivFin F a)

omit [Field F] in
/-- Distinct field elements receive distinct output words. -/
theorem code_injective : Function.Injective (code F) := by
  intro a b h
  have he := congrFun h (Fintype.equivFin F a)
  simpa [code] using he

/-- Decode a valid field output, assigning zero to every malformed word. -/
noncomputable def decodeWord (bits : Fin (Fintype.card F) → Bool) : F := by
  classical
  exact if h : ∃ a, code F a = bits then h.choose else 0

/-- Every field element is available as a path output. -/
theorem decodeWord_code (a : F) : decodeWord F (code F a) = a := by
  classical
  unfold decodeWord
  split
  next h => exact code_injective F h.choose_spec
  next h => exact (h ⟨a, rfl⟩).elim

/-- Read the field output only on an accepting halt. -/
noncomputable def output {e : ℕ} (c : Config e) : F :=
  if c.state.val = 1 then
    decodeWord F fun i => decide ((c.secondTape.right₀.nth i.val).val = 2)
  else 0

/-- Run a decoded literal program with exactly one padding bit per clock tick. -/
noncomputable def witness {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) : F :=
  match decode (List.ofFn x) with
  | none => 0
  | some p => output F ((List.ofFn w).foldl (choiceStep p) (initial p (List.ofFn x)))

/-- The universal field-valued tensor, with addition in the output field. -/
noncomputable def U {n : ℕ} (x : Fin n → Bool) : F :=
  ∑ w, witness F x w

/-- The number of padded words of weight `v`, before reduction in the field. -/
noncomputable def count {n : ℕ} (x : Fin n → Bool) (v : F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w => witness F x w = v)).card

/-- Grouping paths by their field output recovers the universal tensor value. -/
theorem U_eq_count_smul {n : ℕ} (x : Fin n → Bool) :
    U F x = ∑ v : F, count F x v • v := by
  classical
  unfold U count
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ w ∈ Finset.univ, witness F x w ∈ (Finset.univ : Finset F)
      from fun _ _ => Finset.mem_univ _) (fun w => witness F x w)]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_const]
  exact Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2

/-- Recursive field sum over the leaves of the actual bounded binary path tree. -/
noncomputable def paths (p : Program) : ℕ → Config p.extra → F
  | 0, c => output F c
  | t + 1, c =>
    if c.state.val = 1 then output F c else if c.state.val = 0 then 0 else
      match branches p c with
      | .stop => 0
      | .one a => paths p t (advance c a)
      | .two a b => paths p t (advance c a) + paths p t (advance c b)

private theorem paths_halt (p : Program) (t : ℕ) (c : Config p.extra) (h : c.state.val = 1) :
    paths F p t c = output F c := by cases t <;> simp [paths, h]

private theorem paths_reject (p : Program) (t : ℕ) (c : Config p.extra) (h : c.state.val = 0) :
    paths F p t c = 0 := by cases t <;> simp [paths, output, h]

private theorem paths_step (p : Program) (t : ℕ) (c : Config p.extra) :
    paths F p (t + 1) c = paths F p t (choiceStep p c false) + paths F p t (choiceStep p c true) := by
  have hbad := paths_reject F p t (reject c) rfl
  by_cases ha : c.state.val = 1
  · simp [paths, choiceStep, ha, hbad, paths_halt F p t c ha]
  by_cases hr : c.state.val = 0
  · simp [paths, choiceStep, hr, paths_reject F p t c hr]
  cases h : branches p c <;> simp [paths, choiceStep, ha, hr, h, hbad]

/-- Early halts contribute exactly once to the field sum, with unused choice bits zero. -/
theorem paths_eq_sum (p : Program) (t : ℕ) (c : Config p.extra) :
    paths F p t c = ∑ w : Fin t → Bool, output F ((List.ofFn w).foldl (choiceStep p) c) := by
  induction t generalizing c with
  | zero => simp [paths]
  | succ t ih =>
    rw [paths_step, ih, ih, ← (Fin.consEquiv (fun _ : Fin (t + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp [Fin.consEquiv]

/-- The witness definition is the finite-field sum over the decoded machine's paths. -/
theorem U_eq_paths {n : ℕ} (x : Fin n → Bool) :
    U F x = (decode (List.ofFn x)).elim 0 (fun p => paths F p (n ^ 100) (initial p (List.ofFn x))) := by
  cases h : decode (List.ofFn x) <;> simp [U, witness, h, paths_eq_sum]

end FPath

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/Diagonal.lean
section

/-!
# The two pin indices in the border diagonal

In equations (11.1)–(11.3) the polynomial obtained by substitution is indexed
by a row. The live input selects a column. The regularity test is applied to
the sum over all contraction assignments in a row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

section Substitution

variable {Query Wire Proc : Type*} [Fintype Wire] [Fintype Proc]

/-- The polynomial `F_I` of (11.1). A shared physical wire has one Boolean
assignment in the outer sum, regardless of its number of processor uses. -/
noncomputable def queryPolynomial (k : Type*) [CommSemiring k]
    (query : (Wire → Bool) → Proc → Query) : MvPolynomial Query k := by
  classical
  exact ∑ links, ∏ proc, X (query links proc)

/-- Specializing the query variables at the live coefficient vector gives
the contraction with one factor per processor. -/
theorem eval_queryPolynomial {k : Type*} [CommSemiring k]
    (query : (Wire → Bool) → Proc → Query) (c : Query → k) :
    eval c (queryPolynomial k query) = ∑ links, ∏ proc, c (query links proc) := by
  classical
  simp [queryPolynomial]

/-- Substituting the full polynomial table for each queried coefficient gives
the contraction `A_I` over the parameter ring, before taking a boundary value. -/
theorem substitute_queryPolynomial {k E Param : Type*} [CommSemiring k] [CommSemiring E]
    (base : k →+* E) (Y : Query → MvPolynomial Param E)
    (query : (Wire → Bool) → Proc → Query) :
    eval₂Hom (C.comp base) Y (queryPolynomial k query) =
      ∑ links, ∏ proc, Y (query links proc) := by
  classical
  simp [queryPolynomial]

end Substitution

section Rows

variable {Param I k E : Type*} [CommRing k] [CommSemiring E]

/-- Apply the residue matrix for each monomial and add the entries at a
fixed pair of pins. Only additivity in the gadget coefficient is required. -/
noncomputable def pinEntry (W : (Param →₀ ℕ) → I → I → E →+ k) (i h : I) :
    MvPolynomial Param E →+ k :=
  (Finsupp.liftAddHom fun μ => W μ i h).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- One assigned term contributes its own residue-matrix entry. -/
@[simp] theorem pinEntry_monomial (W : (Param →₀ ℕ) → I → I → E →+ k)
    (i h : I) (μ : Param →₀ ℕ) (a : E) :
    pinEntry W i h (monomial μ a) = W μ i h a :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- The entry of the whole polynomial is the coefficient-weighted sum from
equation (10.1), even if a coefficient arises by cancellation of assignments. -/
theorem pinEntry_eq_support_sum (W : (Param →₀ ℕ) → I → I → E →+ k)
    (i h : I) (A : MvPolynomial Param E) :
    pinEntry W i h A = ∑ μ ∈ A.support, W μ i h (A.coeff μ) := by
  nth_rw 1 [A.as_sum]
  simp only [map_sum, pinEntry_monomial]

variable [Fintype I]

/-- Pair the live column equation with the residue vector and use the
substituted row equations. The extra branch would force its chosen nonzero
residue coordinate to vanish. This holds also in characteristic two. -/
theorem incompatible_pin_equations [DecidableEq I] (hstar : I) (Ω Z : I → k)
    (K : I → I → k) (hnonzero : Ω hstar ≠ 0)
    (hrow : ∀ i, ∑ h, K i h * Ω h = Z i * Ω i)
    (hcol : ∀ h, Z h = (if h = hstar then 1 else 0) + ∑ i, K i h) : False := by
  have htotal :
      (∑ h, Z h * Ω h) = Ω hstar + ∑ i, Z i * Ω i := by
    calc
      (∑ h, Z h * Ω h) =
          ∑ h, ((if h = hstar then 1 else 0) + ∑ i, K i h) * Ω h := by
            simp_rw [← hcol]
      _ = (∑ h, (if h = hstar then (1 : k) else 0) * Ω h) +
          ∑ h, ∑ i, K i h * Ω h := by
            simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      _ = Ω hstar + ∑ i, ∑ h, K i h * Ω h := by
            congr 1
            · simp [ite_mul]
            · exact Finset.sum_comm
      _ = Ω hstar + ∑ i, Z i * Ω i := by simp_rw [hrow]
  exact hnonzero ((add_eq_right.mp htotal.symm))

/-- In (11.3) the evaluator guesses one expansion assignment and evaluates
one matrix entry. Additivity converts this path sum into the column equation
for the same row polynomials tested by (10.1). -/
theorem incompatible_assignment_evaluator [DecidableEq I] {Path : I → Type*}
    [∀ i, Fintype (Path i)] (W : (Param →₀ ℕ) → I → I → E →+ k)
    (hstar : I) (Ω Z : I → k) (hnonzero : Ω hstar ≠ 0)
    (A : I → MvPolynomial Param E)
    (μ : ∀ i, Path i → Param →₀ ℕ) (a : ∀ i, Path i → E)
    (hexpand : ∀ i, A i = ∑ e, monomial (μ i e) (a i e))
    (hresidue : ∀ i, ∑ h, pinEntry W i h (A i) * Ω h = Z i * Ω i)
    (hlive : ∀ h, Z h = (if h = hstar then 1 else 0) + ∑ i, ∑ e, W (μ i e) i h (a i e)) :
    False := by
  apply incompatible_pin_equations hstar Ω Z (fun i h => pinEntry W i h (A i)) hnonzero hresidue
  intro h
  simpa only [hexpand, map_sum, pinEntry_monomial] using hlive h

end Rows

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallies.lean
section

/-!
# Private monomial tallies for the border diagonal

Every surviving assignment in Section 11 reads the bit at each unary power
slot and selects an entry at each fixed gadget occurrence. The subtotals
and the resulting residue-matrix argument can be reconstructed without
evaluating any parameter on the branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

variable {Param Team : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Exponent contributed by the binary power slots of a single substituted
batch. A power slot with its input set to zero contributes zero. -/
noncomputable def batchExponent (bits : Param → Fin b → Bool) : Param →₀ ℕ :=
  ∑ p, Finsupp.single p (∑ j : Fin b, if bits p j then 2 ^ j.val else 0)

private theorem sum_powers_two (b : ℕ) : (∑ j : Fin b, 2 ^ j.val) + 1 = 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    omega

/-- Even unconstrained unary choices in one batch contribute at most the
number of parameters times the largest binary value. -/
theorem batchExponent_degree_le (bits : Param → Fin b → Bool) :
    (batchExponent bits).degree ≤ Fintype.card Param * (2 ^ b - 1) := by
  classical
  rw [batchExponent, map_sum]
  simp only [Finsupp.degree_single]
  calc
    _ ≤ ∑ _p : Param, ∑ j : Fin b, 2 ^ j.val := by
      gcongr with p hp j hj
      split <;> simp
    _ = Fintype.card Param * (2 ^ b - 1) := by
      have hs := sum_powers_two b
      have e : (∑ j : Fin b, 2 ^ j.val) = 2 ^ b - 1 := by omega
      simp [e]

/-- The total degree bound `R h (2^b − 1)` for a fully assigned term,
including any Boolean assignment admitted after shortening. -/
theorem exponent_degree_le (bits : Team → Param → Fin b → Bool) :
    (∑ t, batchExponent (bits t)).degree ≤
      Fintype.card Team * Fintype.card Param * (2 ^ b - 1) := by
  rw [map_sum]
  calc
    _ ≤ ∑ _t : Team, Fintype.card Param * (2 ^ b - 1) :=
      Finset.sum_le_sum fun t _ => batchExponent_degree_le (bits t)
    _ = _ := by simp [mul_assoc]

/-- The product of the unary weights is the monomial specified by the team
tallies. This identity takes place in the formal parameter ring. -/
theorem unary_weights_eq_monomial {E : Type*} [CommSemiring E]
    (bits : Team → Param → Fin b → Bool) :
    (∏ t, ∏ p, ∏ j : Fin b,
      if bits t p j then (X p : MvPolynomial Param E) ^ (2 ^ j.val) else 1) =
      monomial (∑ t, batchExponent (bits t)) 1 := by
  rw [monomial_sum_one]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [batchExponent, monomial_sum_one]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← X_pow_eq_monomial, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  split <;> simp_all

variable {Gadget E : Type*} [Fintype Gadget] [CommSemiring E]

/-- Reconstruct the product of gadget values from the per-team count arrays.
The expression uses the convention `a^0 = 1` also at a zero entry. -/
theorem gadget_weights_eq_tally (values : Gadget → E) (δ : Team → Gadget → ℕ) :
    (∏ t, ∏ g, values g ^ δ t g) = ∏ g, values g ^ (∑ t, δ t g) := by
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]

/-- Every consistent assignment supplies exactly one broadcast of its
subtotals, including the binary use bit of every weighted unary slot. -/
theorem unique_tally_broadcast {Path Broadcast : Type*} [Fintype Path] [Fintype Broadcast]
    [DecidableEq Broadcast] (compute : Path → Broadcast) (weight : Path → Broadcast → E) :
    (∑ e, ∑ d, if compute e = d then weight e d else 0) =
      ∑ e, weight e (compute e) := by
  simp

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingLoad.lean
section

/-!
# Round-robin routing on the complete team graph

In §8.3 of *An explicit VNP family requires superpolynomial border circuit size
over every field*, each unordered pair distributes its bits cyclically over
all teams except the two endpoints. Each physical block can be used with either
endpoint acting as a relay. Equation (8.2) bounds the sum of those two loads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Intermediate teams available for a transmission between two endpoints. -/
def pool (u w : Fin R) : Finset (Fin R) := (univ.erase u).erase w

/-- Removing the two distinct endpoints leaves exactly `R - 2` relays. -/
theorem pool_card {u w : Fin R} (h : u ≠ w) :
    (pool u w).card = R - 2 := by
  have hw : w ∈ (univ : Finset (Fin R)).erase u := by simp [h.symm]
  simp only [pool, card_erase_of_mem hw, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
  omega

/-- Team used for transmission number `j` in a pair's list, in increasing
team-number order with both endpoints omitted. -/
def relay (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) : Fin R :=
  (pool u w).orderEmbOfFin (pool_card h) ⟨j % (R - 2), Nat.mod_lt _ (by omega)⟩

/-- Both endpoints compute the same relay from their copy of the ordered
transmission list. -/
theorem relay_swap (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) :
    relay hR h j = relay hR h.symm j := by
  have hp : pool u w = pool w u := by
    ext x
    simp [pool, and_comm]
  simp only [relay, orderEmbOfFin_apply]
  congr 1
  rw [hp]

/-- Every routed bit goes through a third team. -/
theorem relay_ne_endpoints (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) :
    relay hR h j ≠ u ∧ relay hR h j ≠ w := by
  have hm : relay hR h j ∈ pool u w := (pool u w).orderEmbOfFin_mem _ _
  simpa [pool, and_comm] using hm

/-- Ordinals of the bits from an endpoint pair passing through relay `v`. -/
def pairBits (hR : 2 < R) (u w v : Fin R) (width : ℕ) : Finset ℕ :=
  if h : u ≠ w then (range width).filter (fun j ↦ relay hR h j = v) else ∅

/-- How many of the bits from a given endpoint pair pass through `v`. -/
def pairLoad (hR : 2 < R) (u w v : Fin R) (width : ℕ) : ℕ :=
  (pairBits hR u w v width).card

/-- Each relay handles at most one bit per full round and one more in the
last, possibly incomplete round. -/
theorem pairLoad_le (hR : 2 < R) (u w v : Fin R) (width : ℕ) :
    pairLoad hR u w v width ≤ width / (R - 2) + 1 := by
  by_cases h : u ≠ w
  · rw [pairLoad, pairBits, dite_eq_left h]
    rw [← card_range (width / (R - 2) + 1)]
    apply card_le_card_of_injOn (fun j ↦ j / (R - 2))
    · intro j hj
      have hj' := mem_range.mp (mem_filter.mp hj).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj'.le))
    · intro i hi j hj hij
      have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hm := congrArg Fin.val (((pool u w).orderEmbOfFin (pool_card h)).injective he)
      change i % (R - 2) = j % (R - 2) at hm
      change i / (R - 2) = j / (R - 2) at hij
      calc
        i = i % (R - 2) + (R - 2) * (i / (R - 2)) := (Nat.mod_add_div ..).symm
        _ = j % (R - 2) + (R - 2) * (j / (R - 2)) := by rw [hm, hij]
        _ = j := Nat.mod_add_div ..
  · simp [pairLoad, pairBits, h]

/-- The width of the unordered demand list, indexed in increasing endpoint
order. Co-located transmissions use no physical link. -/
def demand (width : Fin R → Fin R → ℕ) (u w : Fin R) : ℕ :=
  if u = w then 0 else width (min u w) (max u w)

/-- Load on the block joining `u` and `v` due to transmissions for which `u`
is an endpoint and `v` is the relay. -/
def legLoad (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) : ℕ :=
  ∑ w, pairLoad hR u w v (demand width u w)

/-- In one direction on a block, the endpoint's total demand is divided by
the relay count, with at most one extra bit for each possible partner. -/
theorem legLoad_le (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :
    legLoad hR width u v ≤ (∑ w, demand width u w) / (R - 2) + R := by
  have hsum : (∑ w, demand width u w / (R - 2)) ≤ (∑ w, demand width u w) / (R - 2) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < R - 2)).2
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun _ _ ↦ Nat.div_mul_le_self _ _
  calc
    legLoad hR width u v ≤ ∑ w, (demand width u w / (R - 2) + 1) :=
      sum_le_sum fun w _ ↦ pairLoad_le hR u w v _
    _ = (∑ w, demand width u w / (R - 2)) + R := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right hsum R

/-- Equation (8.2), with integer division and both uses of the same physical
block counted. `X` denotes the exterior communication budget of one team. -/
theorem blockLoad_le (hR : 2 < R) (width : Fin R → Fin R → ℕ) (X : ℕ)
    (budget : ∀ u, ∑ w, demand width u w ≤ X / 64) (u v : Fin R) :
    legLoad hR width u v + legLoad hR width v u ≤ 2 * (X / (64 * (R - 2)) + R) := by
  have dir (x y : Fin R) : legLoad hR width x y ≤ X / (64 * (R - 2)) + R := by
    rw [← Nat.div_div_eq_div_mul]
    exact (legLoad_le hR width x y).trans (Nat.add_le_add_right (Nat.div_le_div_right (budget x)) _)
  rw [two_mul]
  exact Nat.add_le_add (dir u v) (dir v u)

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingMessages.lean
section

/-!
# Broadcast agreement and the multiplicity of routed link assignments

Section 8.3 fixes an epoch path, selectors, all contraction bits, and the
literal sources of deliveries. A physical block carries a common broadcast and
round-robin bits. A chosen endpoint of each demand checks its own copy, so
a literal delivery can originate at either end. The relay compares its two copies. These local tests and the zero
padding force the entire physical assignment, also on the unit branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

variable {R : ℕ}

/-- A physical block joins two distinct teams. -/
abbrev Block (R : ℕ) := {p : Fin R × Fin R // p.1 < p.2}

/-- An endpoint of the given physical block. -/
def Incident (u : Fin R) (b : Block R) : Prop := u = b.val.1 ∨ u = b.val.2

/-- Each team checks equality of the prefixes in all of its incident blocks. -/
def LocalBroadcast {Header : Type*} (broadcast : Block R → Header) : Prop :=
  ∀ (u : Fin R) (b c : Block R), Incident u b → Incident u c → broadcast b = broadcast c

/-- Connectedness of the complete team graph propagates the common broadcast
between any two physical blocks. -/
theorem broadcast_eq {Header : Type*} {broadcast : Block R → Header}
    (h : LocalBroadcast broadcast) (b c : Block R) : broadcast b = broadcast c := by
  rcases lt_trichotomy b.val.1 c.val.1 with hlt | heq | hgt
  · let d : Block R := ⟨(b.val.1, c.val.1), hlt⟩
    exact (h b.val.1 b d (Or.inl rfl) (Or.inl rfl)).trans
      (h c.val.1 d c (Or.inr rfl) (Or.inl rfl))
  · exact h b.val.1 b c (Or.inl rfl) (Or.inl heq)
  · let d : Block R := ⟨(c.val.1, b.val.1), hgt⟩
    exact (h b.val.1 b d (Or.inl rfl) (Or.inr rfl)).trans
      (h c.val.1 d c (Or.inl rfl) (Or.inl rfl))

/-- The ordinal positions in the `u` to `v` block with `u` an endpoint of
the demand and `v` its intermediate team. -/
abbrev Hop (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :=
  (w : Fin R) × ↥(pairBits hR u w v (demand width u w))

/-- The physical indices for both directions occupy exactly the load used in (8.2). -/
theorem card_hop (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :
    Fintype.card (Hop hR width u v) = legLoad hR width u v := by
  simp [Hop, legLoad, pairLoad]

private theorem pairBits_swap (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u w v : Fin R) :
    pairBits hR u w v (demand width u w) = pairBits hR w u v (demand width w u) := by
  by_cases h : u = w
  · subst w
    rfl
  · rw [pairBits, pairBits, dite_eq_left h, dite_eq_left (Ne.symm h)]
    simp only [demand, ite_eq_right h, ite_eq_right (Ne.symm h), min_comm w u, max_comm w u]
    simp_rw [relay_swap hR h]

/-- The other hop of a transmission, as inspected by its relay `v`. -/
def otherHop (hR : 2 < R) (width : Fin R → Fin R → ℕ) {u v : Fin R}
    (p : Hop hR width u v) : Hop hR width p.1 v :=
  ⟨u, ⟨p.2.val, (pairBits_swap hR width u p.1 v) ▸ p.2.property⟩⟩

variable {Header Pad : Type*}

/-- A physical assignment with one header per unordered block, one bit in
each used hop position, and one bit in each remaining padding position. -/
structure Messages (hR : 2 < R) (width : Fin R → Fin R → ℕ) (Header Pad : Type*) where
  /-- Broadcast prefix on each physical team block. -/
  broadcast : Block R → Header
  /-- One physical value per used leg of a routed transmission. -/
  hop : (u v : Fin R) → Hop hR width u v → Bool
  /-- Remaining physical bits, checked against zero. -/
  padding : Pad → Bool

/-- The source of a bit is specified relative to the increasing order on its
unordered demand pair. Either endpoint can hold a literal to be delivered. -/
def sourceTeam (high : Fin R → Fin R → ℕ → Bool) (u w : Fin R) (j : ℕ) : Fin R :=
  if high (min u w) (max u w) j then max u w else min u w

private theorem source_swap (high : Fin R → Fin R → ℕ → Bool) (u w : Fin R) (j : ℕ) :
    sourceTeam high u w j = sourceTeam high w u j := by simp [sourceTeam, min_comm, max_comm]

private theorem source_endpoint (high : Fin R → Fin R → ℕ → Bool) (u w : Fin R) (j : ℕ) :
    u = sourceTeam high u w j ∨ w = sourceTeam high u w j := by
  rcases le_total u w with h | h <;> unfold sourceTeam <;> split <;> simp [h]

/-- Local validators for a completely assigned contraction term. The argument
`payload lo hi j` is the fixed value of crossing bit or delivery number `j` on
that demand list. The first leg checks it and the relay checks equality. -/
def Checks (hR : 2 < R) (width : Fin R → Fin R → ℕ) (fixedBlock : Block R)
    (header : Header) (high payload : Fin R → Fin R → ℕ → Bool) (m : Messages hR width Header Pad) :
    Prop :=
  LocalBroadcast m.broadcast ∧ m.broadcast fixedBlock = header ∧
  (∀ (u v : Fin R) (p : Hop hR width u v), u = sourceTeam high u p.1 p.2.val →
    m.hop u v p = payload (min u p.1) (max u p.1) p.2.val) ∧
  (∀ (u v : Fin R) (p : Hop hR width u v), m.hop u v p = m.hop p.1 v (otherHop hR width p)) ∧
  (∀ a, m.padding a = false)

/-- Multiplicity one for all physical communications of a fully assigned
expansion term, including deliveries forced by a literal. Taking a constant
zero payload and the unit-branch header gives the unique unit-branch assignment. -/
theorem existsUnique_messages (hR : 2 < R) (width : Fin R → Fin R → ℕ) (fixedBlock : Block R)
    (header : Header) (high payload : Fin R → Fin R → ℕ → Bool) :
    ∃! m : Messages hR width Header Pad, Checks hR width fixedBlock header high payload m := by
  let m : Messages hR width Header Pad := {
    broadcast := fun _ ↦ header
    hop := fun u _ p ↦ payload (min u p.1) (max u p.1) p.2.val
    padding := fun _ ↦ false }
  refine ⟨m, ⟨fun _ _ _ _ _ ↦ rfl, rfl, ?_, ?_, fun _ ↦ rfl⟩, ?_⟩
  · intro u v p _
    rfl
  · intro u v p
    simp [m, otherHop, min_comm, max_comm]
  · intro n hn
    obtain ⟨hb, hf, hs, hr, hp⟩ := hn
    have hprefix : n.broadcast = m.broadcast :=
      funext fun b ↦ (broadcast_eq hb b fixedBlock).trans hf
    have hhop : n.hop = m.hop := by
      funext u v p
      rcases source_endpoint high u p.1 p.2.val with hu | hw
      · exact hs u v p hu
      · have hsource := hw.trans (source_swap high u p.1 p.2.val)
        rw [hr u v p, hs p.1 v (otherHop hR width p) hsource]
        simp [m, otherHop, min_comm, max_comm]
    have hpad : n.padding = m.padding := funext hp
    change Messages.mk n.broadcast n.hop n.padding = Messages.mk m.broadcast m.hop m.padding
    rw [hprefix, hhop, hpad]

end Routing

end BorderVNP
end Computability
end OAI

end

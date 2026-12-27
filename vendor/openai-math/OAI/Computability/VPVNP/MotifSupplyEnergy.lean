-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.SpectralMidpointToCAT
import OAI.Computability.VPVNP.SpectralRealizable
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import OAI.Computability.VPVNP.SpectralSectorMap
import OAI.Computability.VPVNP.PermanentPadding
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log

-- OAI/Computability/VPVNP/NormRigidity.lean
section

/-!
# Norm rigidity from the shifted crossing

The two flattening bounds in Theorem 3.1 give a geometric inequality on the
cost of placing the auxiliary wire endpoints. This file derives Lemma 3.2's
inner-product conclusion from that inequality. If the dual quadratic bound
fails at smooth points, both costs strictly decrease along suitable directions.
Dense differentiability of the norm supplies supporting functionals and extends
the estimate to arbitrary vectors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NormRigidity

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm's derivative at the opposite vector is the opposite functional. -/
theorem norm_deriv_neg {y : E} {g : E →L[ℝ] ℝ} (hg : HasFDerivAt (‖·‖) g y) :
    HasFDerivAt (‖·‖) (-g) (-y) := by
  simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)

private theorem normAlongMotion {x z : E} {f : E →L[ℝ] ℝ}
    (hf : HasFDerivAt (‖·‖) f x) :
    HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
  have hl : HasDerivAt (fun ε : ℝ => x - ε • z) (-z) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_sub x
  simpa [Function.comp_def] using hf.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

/-- A negative derivative at zero forces a decrease for every sufficiently
small positive step, without any derivative assumptions away from zero. -/
theorem eventually_lt_of_deriv_neg {F : ℝ → ℝ} {d : ℝ}
    (hF : HasDerivAt F d 0) (hd : d < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε < F 0 := by
  filter_upwards [hF.tendsto_slope_zero_right.eventually (eventually_lt_nhds hd),
    self_mem_nhdsWithin] with ε hε hpos
  have hpos' : 0 < ε := hpos
  simp only [zero_add, smul_eq_mul] at hε
  by_contra! hle
  exact hε.not_ge (mul_nonneg (inv_nonneg.mpr hpos'.le) (sub_nonneg.mpr hle))

/-- A common movement of two endpoints decreases their weighted lengths even
after paying the linear cost for the new segment. -/
theorem weighted_norm_motion {x y : E} {f g : E →L[ℝ] ℝ}
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u b : ℝ} {z : E} (hlt : b * ‖z‖ < (t • f + u • g) z) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * b * ‖z‖ < t * ‖x‖ + u * ‖y‖ := by
  have hF := (((normAlongMotion (z := z) hf).const_mul t).add
    ((normAlongMotion (z := z) hg).const_mul u)).add
    (((hasDerivAt_id' (0 : ℝ)).mul_const b).mul_const ‖z‖)
  have hd : t * (-f z) + u * (-g z) + 1 * b * ‖z‖ < 0 := by
    simp only [add_apply, smul_apply, smul_eq_mul] at hlt
    linarith
  simpa using eventually_lt_of_deriv_neg hF hd

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Norm derivatives approximate the norm from below in every direction. -/
theorem exists_norm_derivative_approx (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : E) (f : E →L[ℝ] ℝ), HasFDerivAt (‖·‖) f z ∧
      f z = ‖z‖ ∧ ‖f‖ ≤ 1 ∧ ‖x‖ - ε ≤ f x := by
  obtain ⟨z, hz, hxz⟩ := (dense_differentiableAt_norm (E := E)).exists_dist_lt x (half_pos hε)
  change DifferentiableAt ℝ (‖·‖) z at hz
  let f := fderiv ℝ (fun v : E => ‖v‖) z
  have hf : ‖f‖ ≤ 1 := NNReal.coe_one ▸
    norm_fderiv_le_of_lipschitz ℝ (x₀ := z) lipschitzWith_one_norm
  refine ⟨z, f, hz.hasFDerivAt, hz.fderiv_norm_self, hf, ?_⟩
  have hfxz : f z - f x ≤ ‖z - x‖ := calc
    f z - f x = f (z - x) := (map_sub f z x).symm
    _ ≤ ‖f (z - x)‖ := _root_.le_abs_self _
    _ ≤ ‖f‖ * ‖z - x‖ := f.le_opNorm _
    _ ≤ 1 * ‖z - x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = _ := one_mul _
  have hnxz : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
  rw [norm_sub_rev] at hfxz
  have hfz : f z = ‖z‖ := hz.fderiv_norm_self
  rw [dist_eq_norm] at hxz
  linarith

end

/-- The two crossing cuts use opposite partners at the terminal marked by `y`.
The central-wire costs are the two square roots in Theorem 3.1. -/
def CrossingPlacement (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y zp zm : E) (t u δ : ℝ), 0 < t → 0 < u →
    -(t^2 + u^2) < δ → δ < t^2 + u^2 →
    t * ‖x‖ + u * ‖y‖ ≤ max
      (t * ‖x - zp‖ + u * ‖y - zp‖ + Real.sqrt (t^2 + u^2 + δ) * ‖zp‖)
      (t * ‖x - zm‖ + u * ‖-y - zm‖ + Real.sqrt (t^2 + u^2 - δ) * ‖zm‖)

private theorem witness_of_lt_norm (F : E →L[ℝ] ℝ) (c : ℝ) (hc : 0 ≤ c) (hF : c < ‖F‖) :
    ∃ z : E, c * ‖z‖ < F z := by
  by_contra! hall
  apply (not_lt_of_ge (F.opNorm_le_bound hc ?_)) hF
  intro z
  rw [Real.norm_eq_abs, abs_le]
  have hn := hall (-z)
  rw [map_neg, norm_neg] at hn
  exact ⟨by linarith, hall z⟩

private theorem choose_displacement {S A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hA₂ : A^2 ≤ 2*S) (hB₂ : B^2 ≤ 2*S)
    (hbad : 2*S < A^2 + B^2) :
    ∃ δ : ℝ, -S < δ ∧ δ < S ∧ Real.sqrt (S+δ) < A ∧ Real.sqrt (S-δ) < B := by
  let δ := (A^2 - B^2) / 2
  have h₁ : -S < δ := by dsimp [δ]; linarith
  have h₂ : δ < S := by dsimp [δ]; linarith
  refine ⟨δ, h₁, h₂, ?_, ?_⟩
  · apply (Real.sqrt_lt' (by nlinarith : 0 < A)).mpr
    dsimp [δ]
    linarith
  · apply (Real.sqrt_lt' (by nlinarith : 0 < B)).mpr
    dsimp [δ]
    linarith

private theorem norm_smul_le_scalar (f : E →L[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) (hf : ‖f‖ ≤ 1) :
    ‖t • f‖ ≤ t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  simpa using (mul_le_mul_of_nonneg_left hf ht)

/-- A strict failure of the dual norm inequality yields simultaneous strict descent
directions for the two crossing costs. -/
theorem crossing_descent_directions (f g : E →L[ℝ] ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hbad : 2 * (t^2 + u^2) < ‖t • f + u • g‖^2 + ‖t • f - u • g‖^2) :
    ∃ (δ : ℝ) (zp zm : E), -(t^2+u^2) < δ ∧ δ < t^2+u^2 ∧
      Real.sqrt (t^2+u^2+δ)*‖zp‖ < (t • f + u • g) zp ∧
      Real.sqrt (t^2+u^2-δ)*‖zm‖ < (t • f - u • g) zm := by
  have hn := add_le_add (norm_smul_le_scalar f ht.le hf) (norm_smul_le_scalar g hu.le hg)
  have hquad : (t+u)^2 ≤ 2*(t^2+u^2) := by nlinarith only [sq_nonneg (t-u)]
  have hplus : ‖t • f + u • g‖ ≤ t+u := (norm_add_le _ _).trans hn
  have hminus : ‖t • f - u • g‖ ≤ t+u := (norm_sub_le _ _).trans hn
  obtain ⟨δ, hδl, hδr, hp, hm⟩ := choose_displacement (norm_nonneg _) (norm_nonneg _)
    ((pow_le_pow_left₀ (norm_nonneg _) hplus 2).trans hquad)
    ((pow_le_pow_left₀ (norm_nonneg _) hminus 2).trans hquad) hbad
  obtain ⟨zp, hzp⟩ := witness_of_lt_norm _ _ (Real.sqrt_nonneg _) hp
  obtain ⟨zm, hzm⟩ := witness_of_lt_norm _ _ (Real.sqrt_nonneg _) hm
  exact ⟨δ, zp, zm, hδl, hδr, hzp, hzm⟩

/-- A placement satisfying the crossing inequality forces the dual quadratic
estimate on any two derivatives of the norm, as in equation (3.1). -/
theorem dual_bound_of_placement (hp : CrossingPlacement E) (x y : E)
    (f g : E →L[ℝ] ℝ) (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hf' : ‖f‖ ≤ 1) (hg' : ‖g‖ ≤ 1) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ‖t • f + u • g‖^2 + ‖t • f - u • g‖^2 ≤ 2 * (t^2 + u^2) := by
  rcases ht.eq_or_lt with h | ht
  · subst t
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le_scalar g hu hg') 2
    simpa only [zero_smul, zero_add, zero_sub, norm_neg, zero_pow (by decide : 2 ≠ 0), two_mul]
      using add_le_add hle hle
  rcases hu.eq_or_lt with h | hu
  · subst u
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le_scalar f ht.le hf') 2
    simpa only [zero_smul, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), two_mul]
      using add_le_add hle hle
  by_contra! hbad
  obtain ⟨δ, zp, zm, hδl, hδr, hz, hw⟩ := crossing_descent_directions f g ht hu hf' hg' hbad
  have hw' : √(t^2 + u^2 - δ) * ‖zm‖ < (t • f + u • (-g)) zm := by
    simpa [sub_eq_add_neg] using hw
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hplus, hminus⟩ :=
    (hnear.and ((weighted_norm_motion hf hg hz).and
      (weighted_norm_motion hf (norm_deriv_neg hg) hw'))).exists
  have hpos : 0 < ε := hε
  have hplacement := hp x y (ε • zp) (ε • zm) t u δ ht hu hδl hδr
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at hplacement
  rw [norm_neg] at hminus
  rw [le_max_iff] at hplacement
  rcases hplacement with h | h <;> linarith

section

private theorem eval_le_squares (f : E →L[ℝ] ℝ) (x : E) :
    f x ≤ ‖f‖ ^ 2 / 4 + ‖x‖ ^ 2 := by
  have h := (le_abs_self (f x)).trans (f.le_opNorm x)
  nlinarith only [h, sq_nonneg (‖f‖ - 2 * ‖x‖)]

variable (D : Set (E →L[ℝ] ℝ))
    (hD : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ f ∈ D, ‖f‖ ≤ 1 ∧ ‖x‖ - ε ≤ f x)
    (hdual : ∀ f ∈ D, ∀ g ∈ D, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))

include hD hdual in
/-- The two dual combinations bound the weighted evaluations at `a + b` and `a - b`.
Approximate support functionals then give the upper half of the parallelogram law. -/
theorem parallelogram_le_of_dual_bound (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  let t := ‖a + b‖
  let u := ‖a - b‖
  have ht : 0 ≤ t := norm_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  change t ^ 2 + u ^ 2 ≤ _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := ε / (2 * (t + u) + 1)
  have hpos : 0 < 2 * (t + u) + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hpos
  have hscale : δ * (2 * (t + u) + 1) = ε := div_mul_cancel₀ ε hpos.ne'
  obtain ⟨f, hf, _, hfx⟩ := hD (a + b) δ hδ
  obtain ⟨g, hg, _, hgy⟩ := hD (a - b) δ hδ
  change t - δ ≤ f (a + b) at hfx
  change u - δ ≤ g (a - b) at hgy
  have happrox := add_le_add (mul_le_mul_of_nonneg_left hfx ht)
    (mul_le_mul_of_nonneg_left hgy hu)
  have heval := add_le_add (eval_le_squares (t • f + u • g) a)
    (eval_le_squares (t • f - u • g) b)
  simp only [map_add, map_sub] at happrox
  simp only [add_apply, sub_apply,
    smul_apply, smul_eq_mul] at heval
  linarith only [happrox, heval, hdual f hf g hg t u ht hu, hscale, hδ]

include hD hdual in
/-- Applying the upper parallelogram estimate to the sum and difference gives equality. -/
theorem parallelogram_of_dual_bound (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  apply le_antisymm (parallelogram_le_of_dual_bound D hD hdual a b)
  have h := parallelogram_le_of_dual_bound D hD hdual (a + b) (a - b)
  have ha : a + b + (a - b) = (2 : ℝ) • a := by rw [two_smul]; abel
  have hb : a + b - (a - b) = (2 : ℝ) • b := by rw [two_smul]; abel
  rw [ha, hb, norm_smul, norm_smul] at h
  norm_num at h
  linarith only [h]

include hD hdual in
/-- The real norm comes from an inner product whenever its approximate support
functionals satisfy the dual estimate (3.1). -/
theorem innerProduct_of_dual_bound : Nonempty (InnerProductSpace ℝ E) := by
  exact ⟨InnerProductSpace.ofNorm ℝ fun a b ↦ by
    simpa only [sq] using parallelogram_of_dual_bound D hD hdual a b⟩

end

/-- The geometric implication of Lemma 3.2. In a finite-dimensional real
space the two crossing placement costs force the given norm to be Euclidean. -/
theorem innerProduct_of_placement [FiniteDimensional ℝ E] (hp : CrossingPlacement E) :
    Nonempty (InnerProductSpace ℝ E) := by
  let D : Set (E →L[ℝ] ℝ) := {f | ‖f‖ ≤ 1 ∧ ∃ x, HasFDerivAt (‖·‖) f x}
  apply innerProduct_of_dual_bound D
  · intro v ε hε
    obtain ⟨z, f, hz, _, hf, hv⟩ := exists_norm_derivative_approx v hε
    exact ⟨f, ⟨hf, z, hz⟩, hf, hv⟩
  · rintro f ⟨hf, x, hx⟩ g ⟨hg, y, hy⟩ t u ht hu
    exact dual_bound_of_placement hp x y f g hx hy hf hg ht hu

/-- The cost of adding two tensor summands contributes at most one bit beyond
the larger base-two exponent. -/
theorem exponent_le_max_add_one {A P Q : ℝ}
    (h : (2 : ℝ)^A ≤ (2 : ℝ)^P + (2 : ℝ)^Q) : A ≤ max P Q + 1 := by
  apply (Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).mp
  calc
    (2 : ℝ)^A ≤ (2 : ℝ)^P + (2 : ℝ)^Q := h
    _ ≤ (2 : ℝ)^(max P Q) + (2 : ℝ)^(max P Q) := add_le_add
      ((Real.rpow_le_rpow_left_iff (by norm_num)).mpr (le_max_left P Q))
      ((Real.rpow_le_rpow_left_iff (by norm_num)).mpr (le_max_right P Q))
    _ = (2 : ℝ)^(max P Q + 1) := by rw [Real.rpow_add_one (by norm_num)]; ring

/-- For two exponentially scaled wire costs, subadditivity implies that the
target rate is bounded by the larger limiting cost. -/
theorem limit_le_max_of_two_powers {A P Q : ℕ → ℝ} {a p q : ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hP : Tendsto P atTop (𝓝 p)) (hQ : Tendsto Q atTop (𝓝 q))
    (h : ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ) * A n) ≤
      (2 : ℝ)^((n : ℝ) * P n) + (2 : ℝ)^((n : ℝ) * Q n)) : a ≤ max p q := by
  have hlim : Tendsto (fun n : ℕ => max (P n) (Q n) + 1 / n) atTop (𝓝 (max p q)) := by
    simpa using (hP.max hQ).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply le_of_tendsto_of_tendsto hA hlim
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hbound := exponent_le_max_add_one hn
  rw [← mul_max_of_nonneg _ _ hn'.le] at hbound
  apply (mul_le_mul_iff_right₀ hn').mp
  rwa [mul_add, mul_one_div_cancel hn'.ne']

private theorem pow_scaled_log_rate {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : 0 < d) (c : ℝ) :
    (2 : ℝ)^((n : ℝ) * (c * (Real.logb 2 d / n))) = d^c := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (n : ℝ) * (c * (Real.logb 2 d / n)) = Real.logb 2 d * c by field_simp]
  rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hd]

/-- The four-terminal wire inequality at a common realization scale. The
two original wires have terminal-to-terminal lengths `2*x0` and `2*y0`. In each placement
the terminal links have lengths `xp,yp` or `xm,ym` and the two centers have
distances `2*ep` and `2*em`. The two crossing ranks may have different exponential rates. -/
theorem crossingPlacement_cost_limit {X Y Rplus Rminus : ℕ → ℕ}
    {t u rp rm σ x0 y0 ep em xp yp xm ym : ℝ} (hσ : 0 < σ)
    (hX : Tendsto (fun n : ℕ => Real.logb 2 (X n) / n) atTop (𝓝 t))
    (hY : Tendsto (fun n : ℕ => Real.logb 2 (Y n) / n) atTop (𝓝 u))
    (hp : Tendsto (fun n : ℕ => Real.logb 2 (Rplus n) / n) atTop (𝓝 rp))
    (hm : Tendsto (fun n : ℕ => Real.logb 2 (Rminus n) / n) atTop (𝓝 rm))
    (hpos : ∀ᶠ n in atTop, 0 < X n ∧ 0 < Y n ∧ 0 < Rplus n ∧ 0 < Rminus n)
    (hcost : ∀ᶠ n in atTop,
      (X n : ℝ)^(2*σ*x0) * (Y n : ℝ)^(2*σ*y0) ≤
      (X n : ℝ)^(2*σ*xp) * (Y n : ℝ)^(2*σ*yp) * (Rplus n : ℝ)^(2*σ*ep) +
      (X n : ℝ)^(2*σ*xm) * (Y n : ℝ)^(2*σ*ym) * (Rminus n : ℝ)^(2*σ*em)) :
    t * x0 + u * y0 ≤ max (t * xp + u * yp + ep * rp) (t * xm + u * ym + em * rm) := by
  have bound := limit_le_max_of_two_powers
    ((hX.const_mul (2*σ*x0)).add (hY.const_mul (2*σ*y0)))
    (((hX.const_mul (2*σ*xp)).add (hY.const_mul (2*σ*yp))).add (hp.const_mul (2*σ*ep)))
    (((hX.const_mul (2*σ*xm)).add (hY.const_mul (2*σ*ym))).add (hm.const_mul (2*σ*em))) (by
      filter_upwards [hpos, hcost, eventually_gt_atTop (0 : ℕ)] with n hn hc hnpos
      obtain ⟨hx, hy, hplus, hminus⟩ := hn
      have hx' : 0 < (X n : ℝ) := by exact_mod_cast hx
      have hy' : 0 < (Y n : ℝ) := by exact_mod_cast hy
      have hp' : 0 < (Rplus n : ℝ) := by exact_mod_cast hplus
      have hm' : 0 < (Rminus n : ℝ) := by exact_mod_cast hminus
      simpa only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, mul_add,
        Real.rpow_add (show (0 : ℝ) < 2 by norm_num), pow_scaled_log_rate hnpos hx',
        pow_scaled_log_rate hnpos hy', pow_scaled_log_rate hnpos hp', pow_scaled_log_rate hnpos hm']
        using hc)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*σ by positivity)).mp
  rw [mul_max_of_nonneg _ _ (show 0 ≤ 2*σ by positivity)]
  ring_nf at bound ⊢
  exact bound

/-- The spectral inequality for the two placements of a finite, integer crossing.
The shared scale belongs to the realization of the eight points. -/
def FiniteCrossingCost (x y zp zm : E) (σ : ℝ) : Prop :=
  ∀ {X Y P M : ℕ}, 0 < X → 0 < Y → 0 < P → 0 < M →
    Crossing.IntegralCrossing X Y P M →
    (X : ℝ)^(2*σ*‖x‖) * (Y : ℝ)^(2*σ*‖y‖) ≤
      (X : ℝ)^(2*σ*‖x-zp‖) * (Y : ℝ)^(2*σ*‖y-zp‖) * (P : ℝ)^(2*σ*‖zp‖) +
      (X : ℝ)^(2*σ*‖x-zm‖) * (Y : ℝ)^(2*σ*‖-y-zm‖) * (M : ℝ)^(2*σ*‖zm‖)

private theorem eventually_pos_of_log_rate {D : ℕ → ℕ} {d : ℝ} (hd : 0 < d)
    (hD : Tendsto (fun n : ℕ => Real.logb 2 (D n) / n) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, 0 < D n := by
  filter_upwards [hD.eventually_const_lt hd] with n hn
  by_contra! h
  rw [Nat.le_zero.mp h] at hn
  simp at hn

omit [NormedSpace ℝ E] in
/-- Theorem 3.1 turns the finite wire-cost inequality at one common realization
scale into the two geometric placement costs of Lemma 3.2. -/
theorem crossingPlacement_of_finiteCosts
    (hcost : ∀ x y zp zm : E, ∃ σ : ℝ, 0 < σ ∧ FiniteCrossingCost x y zp zm σ) :
    CrossingPlacement E := by
  intro x y zp zm t u δ ht hu hδl hδr
  obtain ⟨σ, hσ, hwire⟩ := hcost x y zp zm
  obtain ⟨X, Y, P, M, hX, hY, hP, hM, hfactors⟩ := Crossing.shiftedCrossing t u δ ht hu hδl hδr
  have hpos := (eventually_pos_of_log_rate ht hX).and ((eventually_pos_of_log_rate hu hY).and
    ((eventually_pos_of_log_rate (Real.sqrt_pos.mpr (by linarith)) hP).and
     (eventually_pos_of_log_rate (Real.sqrt_pos.mpr (by linarith)) hM)))
  have h := crossingPlacement_cost_limit (x0 := ‖x‖) (y0 := ‖y‖) (ep := ‖zp‖) (em := ‖zm‖)
    (xp := ‖x-zp‖) (yp := ‖y-zp‖) (xm := ‖x-zm‖) (ym := ‖-y-zm‖) hσ hX hY hP hM hpos (by
      filter_upwards [hpos] with n ⟨hx, hy, hp, hm⟩
      exact hwire hx hy hp hm (hfactors n).some)
  simpa only [mul_comm ‖zp‖, mul_comm ‖zm‖] using h

/-- A translate of one positive rescaling of a finite configuration lies
entirely in any prescribed nonempty open set. -/
theorem exists_homothety_mem {ι : Type*} [Finite ι] (p : ι → E) {U : Set E}
    (hU : IsOpen U) (hU' : U.Nonempty) :
    ∃ c : E, ∃ r : ℝ, 0 < r ∧ ∀ i, c + r • p i ∈ U := by
  obtain ⟨c, hc⟩ := hU'
  have hi (i : ι) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c + r • p i ∈ U := by
    have hcont : Continuous (fun r : ℝ => c + r • p i) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Tendsto (fun r : ℝ => c + r • p i) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
      simpa [ContinuousWithinAt] using hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
    exact hlim.eventually (hU.mem_nhds hc)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hp⟩ := (hpos.and (eventually_all.mpr hi)).exists
  exact ⟨c, r, hr, hp⟩

/-- A translated positive rescaling multiplies every pair distance by its scale. -/
theorem dist_homothety (c x y : E) {r : ℝ} (hr : 0 ≤ r) :
    dist (c + r • x) (c + r • y) = r * dist x y := by
  simp [dist_smul₀, Real.norm_of_nonneg hr]

/-- The two possible placements use eight roles. Roles 0 and 1 are the endpoints
of the first wire, 2 and 3 those of the second wire, and the last four are the
two pairs of auxiliary centers. The distances may vanish between distinct roles. -/
def EightPointCrossingCost (d : Fin 8 → Fin 8 → ℝ) : Prop :=
  ∀ {X Y P M : ℕ}, 0 < X → 0 < Y → 0 < P → 0 < M → Crossing.IntegralCrossing X Y P M →
    (X : ℝ)^(d 0 1) * (Y : ℝ)^(d 2 3) ≤
      (X : ℝ)^(d 0 4 + d 1 5) * (Y : ℝ)^(d 2 4 + d 3 5) * (P : ℝ)^(d 4 5) +
      (X : ℝ)^(d 0 6 + d 1 7) * (Y : ℝ)^(d 3 6 + d 2 7) * (M : ℝ)^(d 6 7)

private theorem dist_to_neg (x : E) : dist x (-x) = 2 * ‖x‖ := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul]
  norm_num

/-- From scaled spectral costs on every finite configuration in an open set,
obtain the two placement inequalities on the whole normed space. -/
theorem placement_of_local_costs {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hcost : ∀ p : Fin 8 → E, (∀ i, p i ∈ U) →
      ∃ σ : ℝ, 0 < σ ∧ EightPointCrossingCost (fun i j => σ * dist (p i) (p j))) :
    CrossingPlacement E := by
  apply crossingPlacement_of_finiteCosts
  intro x y zp zm
  let p : Fin 8 → E := ![x, -x, y, -y, zp, -zp, zm, -zm]
  obtain ⟨c, r, hr, hc⟩ := exists_homothety_mem p hU hne
  obtain ⟨σ, hσ, hp⟩ := hcost (fun i => c + r • p i) hc
  refine ⟨σ*r, mul_pos hσ hr, ?_⟩
  intro X Y P M hx hy hP hM factor
  have hh := hp hx hy hP hM factor
  simp only [dist_homothety c _ _ hr.le] at hh
  change (X : ℝ)^(σ*(r*dist x (-x))) * (Y : ℝ)^(σ*(r*dist y (-y))) ≤
    (X : ℝ)^(σ*(r*dist x zp)+σ*(r*dist (-x) (-zp))) *
      (Y : ℝ)^(σ*(r*dist y zp)+σ*(r*dist (-y) (-zp))) * (P : ℝ)^(σ*(r*dist zp (-zp))) +
    (X : ℝ)^(σ*(r*dist x zm)+σ*(r*dist (-x) (-zm))) *
      (Y : ℝ)^(σ*(r*dist (-y) zm)+σ*(r*dist y (-zm))) * (M : ℝ)^(σ*(r*dist zm (-zm))) at hh
  have hflip : dist y (-zm) = dist (-y) zm := by simpa using (dist_neg_neg y (-zm)).symm
  simp only [dist_to_neg, dist_neg_neg, hflip] at hh
  simp only [dist_eq_norm] at hh
  convert hh using 1 <;> ring_nf

/-- A finite-dimensional norm is Euclidean if some nonempty open set satisfies
the two finite crossing costs at a common scale for every eight-point configuration. -/
theorem innerProduct_of_local_costs [FiniteDimensional ℝ E] {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty)
    (hcost : ∀ p : Fin 8 → E, (∀ i, p i ∈ U) →
      ∃ σ : ℝ, 0 < σ ∧ EightPointCrossingCost (fun i j => σ * dist (p i) (p j))) :
    Nonempty (InnerProductSpace ℝ E) :=
  innerProduct_of_placement (placement_of_local_costs hU hne hcost)

/-- A spectral point bounds the finite cost at any eight labelled tensor parties. -/
theorem eightPointCost_of_spectrum {k J : Type*} [Field k] [Fintype J]
    (F : WireTensor.SpectralPoint k J) (label : Fin 8 → J) :
    EightPointCrossingCost (fun i j => F.wireDistance (label i) (label j)) := by
  intro X Y P M hx hy hp hm f
  let term : Crossing.Terminal → J :=
    Sum.elim (fun b => if b then label 1 else label 0) (fun b => if b then label 3 else label 2)
  let cp := fun b : Bool => if b then label 5 else label 4
  let cm := fun b : Bool => if b then label 7 else label 6
  exact Crossing.crossing_spectral_inequality F term cp cm hx hy hp hm f

/-- Lemma 3.2. If each finite subset of a nonempty open set in a real normed
space is realized up to scale by spectral wires over the fixed field, the
space's norm comes from an inner product. The proof works in every finite
dimension, including the real normed planes of the lemma. -/
theorem norm_rigidity (k : Type*) [Field k] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (hUn : U.Nonempty)
    (h : ∀ S : Finset E, (↑S : Set E) ⊆ U →
      WireTensor.RealizableUpToScale k (fun i j : S => dist i.val j.val)) :
    Nonempty (InnerProductSpace ℝ E) := by
  classical
  apply innerProduct_of_local_costs hU hUn
  intro p hp
  let S : Finset E := Finset.univ.image p
  have hSU : (↑S : Set E) ⊆ U := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hp i
  let l : Fin 8 → S := fun i => ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ _)⟩
  obtain ⟨w⟩ := (h S hSU).relabel l
  refine ⟨w.scale⁻¹, inv_pos.mpr w.scale_pos, ?_⟩
  have hd (i j : Fin 8) : w.scale⁻¹ * dist (p i) (p j) = w.spectrum.wireDistance (w.label i) (w.label j) := by
    have hd' : dist (p i) (p j) = w.scale * w.spectrum.wireDistance (w.label i) (w.label j) :=
      w.distances i j
    rw [hd', inv_mul_cancel_left₀ w.scale_pos.ne']
  simp only [hd]
  intro X Y P M hx hy hp hm f
  exact eightPointCost_of_spectrum w.spectrum w.label hx hy hp hm f

end NormRigidity

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralSectorQuadratic.lean
section

/-!
# Euclidean distances of possibly degenerate spectral sectors

Section 4.1 obtains a seminorm on the coordinate plane of a sector. Realizing
the distances on any nonempty open set forces its square to be a positive
semidefinite quadratic form, including when some directions have zero length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

universe u

/-- The separation quotient of a finite-dimensional seminormed space inherits an
inner product if its eight-point distances are realizable by spectral wires. -/
theorem exists_normPreserving_map_of_realizable
    {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (k : Type*) [Field k] (p : Seminorm ℝ E)
    (h : ∀ a : Fin 8 → E,
      WireTensor.RealizableUpToScale k (fun i j => p (a i - a j))) :
    ∃ (Q : Type u) (_ : NormedAddCommGroup Q) (_ : InnerProductSpace ℝ Q) (f : E →ₗ[ℝ] Q),
      ∀ x, ‖f x‖ = p x := by
  let : SeminormedAddCommGroup E := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ E := { norm_smul_le := fun a x => (map_smul_eq_mul p a x).le }
  let Q := SeparationQuotient E
  let f : E →ₗ[ℝ] Q := (SeparationQuotient.mkCLM ℝ E).toLinearMap
  have hsur : Function.Surjective f := SeparationQuotient.surjective_mk
  let : FiniteDimensional ℝ Q := FiniteDimensional.of_surjective f hsur
  have hf (x : E) : ‖f x‖ = p x := rfl
  obtain ⟨innerQ⟩ := NormRigidity.innerProduct_of_local_costs (E := Q) isOpen_univ Set.univ_nonempty (by
    intro a _
    choose x hx using fun i => hsur (a i)
    obtain ⟨w⟩ := h x
    refine ⟨w.scale⁻¹, inv_pos.mpr w.scale_pos, ?_⟩
    have hd (i j : Fin 8) : w.scale⁻¹ * dist (a i) (a j) =
        w.spectrum.wireDistance (w.label i) (w.label j) := by
      rw [dist_eq_norm, ← hx i, ← hx j, ← map_sub, hf, w.distances,
        inv_mul_cancel_left₀ w.scale_pos.ne']
    simp only [hd]
    intro X Y P M hX hY hP hM factor
    exact NormRigidity.eightPointCost_of_spectrum w.spectrum w.label hX hY hP hM factor)
  exact ⟨Q, inferInstance, innerQ, f, hf⟩

/-- The squared seminorm of a difference along two fixed directions has a
single mixed coefficient valid for every real parameter, including when one
or both directions lie in the kernel. -/
theorem seminorm_sq_smul_sub (k : Type*) [Field k] {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (p : Seminorm ℝ V)
    (h : ∀ n (x : Fin n → V),
      WireTensor.RealizableUpToScale k (fun i j ↦ p (x i - x j))) (u v : V) :
    ∃ c : ℝ, ∀ T : ℝ, p (T • u - v) ^ 2 = T ^ 2 * p u ^ 2 + p v ^ 2 - 2 * T * c := by
  obtain ⟨Q, qnorm, qinner, q, hn⟩ := exists_normPreserving_map_of_realizable k p (h 8)
  refine ⟨inner ℝ (q u) (q v), fun T ↦ ?_⟩
  rw [← hn, map_sub, map_smul, norm_sub_sq_real, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, hn, hn]
  ring

end WireGeometry

namespace SpectralGeometry

open scoped InnerProductSpace
open WireTensor

private theorem realizePlaneGlobally {k : Type*} [Field k] (p : Seminorm ℝ (ℝ × ℝ))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ f : Fin 8 → ℝ × ℝ, (∀ i, f i ∈ U) →
      RealizableUpToScale k (fun i j => p (f i - f j))) (f : Fin 8 → ℝ × ℝ) :
    RealizableUpToScale k (fun i j => p (f i - f j)) := by
  obtain ⟨c, r, hr, hmem⟩ := NormRigidity.exists_homothety_mem f hU hne
  have hr' := (h (fun i => c + r • f i) hmem).smul (inv_pos.mpr hr)
  simpa only [add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg hr.le, inv_mul_cancel_left₀ hr.ne'] using hr'

private theorem quadratic_of_normPreserving_map (p : Seminorm ℝ (ℝ × ℝ))
    {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (f : (ℝ × ℝ) →ₗ[ℝ] Q) (h : ∀ x, ‖f x‖ = p x) :
    ∃ L W B : ℝ, ∀ x : ℝ × ℝ, p x ^ 2 = x.1 ^ 2 * L + x.2 ^ 2 * W + x.1 * x.2 * B := by
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  refine ⟨‖f e₁‖ ^ 2, ‖f e₂‖ ^ 2, 2 * ⟪f e₁, f e₂⟫_ℝ, ?_⟩
  intro x
  have hcoord : x = x.1 • e₁ + x.2 • e₂ := by ext <;> simp [e₁, e₂]
  rw [← h, ← real_inner_self_eq_norm_sq, hcoord, map_add, map_smul, map_smul]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (f e₂) (f e₁), e₁, e₂, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The square of the pullback seminorm on the coordinate plane of a spectral
sector is a quadratic form. The topology in the open-set hypothesis is the
usual topology of the coordinate plane. -/
theorem sectorSeminorm_quadratic {k : Type*} [Field k] (p : Seminorm ℝ (ℝ × ℝ))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ f : Fin 8 → ℝ × ℝ, (∀ i, f i ∈ U) →
      RealizableUpToScale k (fun i j => p (f i - f j))) :
    ∃ L W B : ℝ, ∀ x : ℝ × ℝ, p x ^ 2 = x.1 ^ 2 * L + x.2 ^ 2 * W + x.1 * x.2 * B := by
  obtain ⟨Q, qnorm, qinner, f, hf⟩ := WireGeometry.exists_normPreserving_map_of_realizable
    k p (realizePlaneGlobally p hU hne h)
  exact quadratic_of_normPreserving_map p f hf

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralSectorDistance.lean
section

/-!
# Euclidean coordinates on a spectral sector

The pullback seminorm from Section 4.1 has a quadratic square on the coordinate
plane. Its three coefficients are determined by the two unit axis lengths and
the length of the chord between their endpoints. The calculation includes
boundary points and degenerate sectors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

private theorem sectorDomain_interior {S : Set ℝ} (hS : Convex ℝ S) (h0 : 0 ∈ S) (h1 : 1 ∈ S) :
    ((1/4, 1/4) : ℝ × ℝ) ∈ interior (sectorDomain S) := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
  have hopen : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
       (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hsub : U ⊆ sectorDomain S := by
    intro p hp
    have hr₀ : 0 ≤ p.1 + p.2 := add_nonneg hp.1.le hp.2.1.le
    have hr₁ : p.1 + p.2 ≤ 1 := hp.2.2.le
    refine ⟨hp.1.le, hp.2.1.le, ?_⟩
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using
      hS h0 h1 (sub_nonneg.mpr hr₁) hr₀ (show 1-(p.1+p.2)+(p.1+p.2)=1 by ring)
  apply interior_maximal hsub hopen
  change 0 < (1/4 : ℝ) ∧ 0 < (1/4 : ℝ) ∧ (1/4 : ℝ) + 1/4 < 1
  norm_num

private theorem dist_congr_zero {X : Type*} [PseudoMetricSpace X] {x y x' y' : X}
    (hx : dist x x' = 0) (hy : dist y y' = 0) : dist x y = dist x' y' := by
  rw [dist_comm x y, PseudoMetricSpace.dist_eq_of_dist_zero y hx, dist_comm y x',
    PseudoMetricSpace.dist_eq_of_dist_zero x' hy]

/-- The sector of two rays or segments with a linear equal-parameter distance
has exactly the Euclidean squared distances determined by its three side lengths. -/
theorem sectorPoint_dist_sq {X : Type*} [PseudoMetricSpace X]
    (k : Type*) [Field k] (hf : HasFractions X) (hT : FractionTransport X)
    (hX : RealizableConfigurations k X)
    {a b : ℝ → X} {A B c : ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r-s|)
    (hb : ∀ r ∈ S, ∀ s ∈ S, dist (b r) (b s) = B * |r-s|)
    (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain S) (hq : q ∈ sectorDomain S) :
    dist (sectorPoint hf a b p) (sectorPoint hf a b q)^2 =
      (p.1-q.1)^2*A^2 + (p.2-q.2)^2*B^2 + (p.1-q.1)*(p.2-q.2)*(A^2+B^2-c^2) := by
  let H := sectorPoint hf a b
  let D := sectorDomain S
  have hbase := sectorDomain_interior hS h0 h1
  obtain ⟨P, hP⟩ := exists_sector_seminorm (H := H) (sectorDomain_convex hS) hT
    (fun {x y} hx hy {t} ht ht' => sectorPoint_atFraction hf hT hS ha hb hc hx hy ht ht') hbase
  have hr (f : Fin 8 → ℝ × ℝ) (hf' : ∀ i, f i ∈ interior D) :
      WireTensor.RealizableUpToScale k (fun i j => P (f i - f j)) := by
    have hdist (i j : Fin 8) : dist (H (f i)) (H (f j)) = P (f i - f j) :=
      (dist_comm _ _).trans (hP _ (interior_subset (hf' j)) _ (interior_subset (hf' i)))
    simpa only [hdist] using hX 8 (fun i => H (f i))
  obtain ⟨L, W, C, hquad⟩ :=
    SpectralGeometry.sectorSeminorm_quadratic P isOpen_interior ⟨_, hbase⟩ hr
  have hdist (s t : ℝ × ℝ) (hs : s ∈ D) (ht : t ∈ D) :
      dist (H s) (H t)^2 = (s.1-t.1)^2*L + (s.2-t.2)^2*W + (s.1-t.1)*(s.2-t.2)*C := by
    rw [dist_comm, hP t ht s hs, hquad]
    rfl
  have ho : (0, 0) ∈ D := ⟨le_rfl, le_rfl, by simpa using h0⟩
  have he : (1, 0) ∈ D := ⟨zero_le_one, le_rfl, by simpa using h1⟩
  have hg : (0, 1) ∈ D := ⟨le_rfl, zero_le_one, by simpa using h1⟩
  obtain ⟨ho₁, ho₂⟩ := sectorPoint_boundary_distances hf a b hc ho
  obtain ⟨he₁, _⟩ := sectorPoint_boundary_distances hf a b hc he
  obtain ⟨_, hg₂⟩ := sectorPoint_boundary_distances hf a b hc hg
  have o₁ : dist (H (0,0)) (a 0) = 0 := by simpa [H, dist_comm] using ho₁
  have o₂ : dist (H (0,0)) (b 0) = 0 := by simpa [H] using ho₂
  have e₁ : dist (H (1,0)) (a 1) = 0 := by simpa [H, dist_comm] using he₁
  have g₂ : dist (H (0,1)) (b 1) = 0 := by simpa [H] using hg₂
  have hL := hdist _ _ ho he
  rw [dist_congr_zero o₁ e₁, ha 0 h0 1 h1] at hL
  norm_num at hL
  have hW := hdist _ _ ho hg
  rw [dist_congr_zero o₂ g₂, hb 0 h0 1 h1] at hW
  norm_num at hW
  have hC := hdist _ _ he hg
  rw [dist_congr_zero e₁ g₂, hc 1 h1] at hC
  norm_num at hC
  have heq : C = A^2+B^2-c^2 := by linarith only [hC, hL, hW]
  rw [← hL, ← hW, heq] at hdist
  exact hdist p q hp hq

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MotifGrid.lean
section

/-!
# Rational width grids for a fixed wire motif

In Theorem 6.1 of *VP and VNP differ over every field*, the spectral distances
on the demand and supply edges obey a weighted quadratic inequality. The
width grids below work simultaneously for every distance pattern satisfying
that inequality. All entries have one common denominator.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifGrid

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Width norm for edges with positive masses `p`. -/
noncomputable def widthNorm (p x : I → ℝ) : ℝ := √(∑ i, x i ^ 2 / p i)

/-- Squared distance in the dual weighted norm. -/
noncomputable def distanceEnergy (p d : I → ℝ) : ℝ := ∑ i, p i * d i ^ 2

/-- Logarithmic spectral value of a collection of wires. -/
noncomputable def wireValue (x d : I → ℝ) : ℝ := ∑ i, x i * d i

/-- Weighted Cauchy–Schwarz for the primal width norm and dual distance norm. -/
theorem wireValue_le (p x d : I → ℝ) (hp : ∀ i, 0 < p i) :
    wireValue x d ≤ widthNorm p x * √(distanceEnergy p d) := by
  have hroot (i : I) : 0 < √(p i) := Real.sqrt_pos.mpr (hp i)
  have cross (i : I) : x i / √(p i) * (√(p i) * d i) = x i * d i := by
    field_simp [(hroot i).ne']
  have left (i : I) : (x i / √(p i)) ^ 2 = x i ^ 2 / p i := by
    rw [div_pow, Real.sq_sqrt (hp i).le]
  have right (i : I) : (√(p i) * d i) ^ 2 = p i * d i ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hp i).le]
  simpa only [wireValue, widthNorm, distanceEnergy, cross, left, right] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ x i / √(p i)) (fun i ↦ √(p i) * d i)

/-- Squaring the width norm recovers its weighted energy. -/
theorem norm_sq (p x : I → ℝ) (hp : ∀ i, 0 < p i) :
    widthNorm p x ^ 2 = ∑ i, x i ^ 2 / p i :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hp i).le)

/-- A single edge contributes at most the full width norm. -/
theorem coordinate_le (p x : I → ℝ) (hp : ∀ i, 0 < p i) (i : I) :
    x i ≤ √(p i) * widthNorm p x := by
  have h := Finset.single_le_sum (f := fun j ↦ x j ^ 2 / p j)
    (fun j _ ↦ div_nonneg (sq_nonneg _) (hp j).le) (Finset.mem_univ i)
  rw [← norm_sq _ _ hp] at h
  have hle := (div_le_iff₀ (hp i)).mp h
  have hsq : (√(p i) * widthNorm p x) ^ 2 = p i * widthNorm p x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hp i).le]
  by_contra! hlt
  have hpos : 0 ≤ √(p i) * widthNorm p x := mul_nonneg (Real.sqrt_nonneg (p i)) (Real.sqrt_nonneg _)
  nlinarith only [hsq, hle, mul_self_lt_mul_self hpos hlt]

private theorem wireValue_mono (x y d : I → ℝ) (hxy : ∀ i, x i ≤ y i)
    (hd : ∀ i, 0 ≤ d i) : wireValue x d ≤ wireValue y d :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hxy i) (hd i)

/-- The width norm is monotone on nonnegative widths. -/
theorem norm_mono (p x y : I → ℝ) (hp : ∀ i, 0 < p i)
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : widthNorm p x ≤ widthNorm p y :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (hx i) (hxy i) _) (hp i).le)

private theorem add_error_value (x d : I → ℝ) (ε : ℝ) :
    wireValue (fun i ↦ x i + ε) d = wireValue x d + ε * wireValue (fun _ ↦ 1) d := by
  simp [wireValue, add_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-- Coordinatewise upward rounding by at most `ε` increases the norm by at most
`ε` times the width norm of the all-ones vector. -/
theorem widthNorm_round_le (p x z : I → ℝ) (hp : ∀ i, 0 < p i) {ε : ℝ} (hε : 0 ≤ ε)
    (hz : ∀ i, 0 ≤ z i) (hxz : ∀ i, z i ≤ x i + ε) :
    widthNorm p z ≤ widthNorm p x + ε * widthNorm p (fun _ ↦ 1) := by
  let d := fun i ↦ z i / p i
  have hd i : 0 ≤ d i := div_nonneg (hz i) (hp i).le
  have henergy : √(distanceEnergy p d) = widthNorm p z := by
    unfold distanceEnergy widthNorm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [d]
    field_simp [(hp i).ne']
  have hval : wireValue z d = widthNorm p z ^ 2 := by
    rw [norm_sq _ _ hp]
    unfold wireValue
    apply Finset.sum_congr rfl
    intro i _
    dsimp [d]
    ring
  have hr := wireValue_mono z (fun i ↦ x i + ε) d hxz hd
  rw [hval, add_error_value] at hr
  have hx := wireValue_le p x d hp
  have h1 := wireValue_le p (fun _ ↦ 1) d hp
  rw [henergy] at hx h1
  by_cases hzero : widthNorm p z = 0
  · rw [hzero]
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hε (Real.sqrt_nonneg _))
  · have hpos : 0 < widthNorm p z := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    apply (le_of_mul_le_mul_right _ hpos)
    nlinarith only [hr, hx, mul_le_mul_of_nonneg_left h1 hε]

/-- One finite box of vectors on a common rational mesh. -/
private noncomputable def boxGrid (B : ℕ) (K : I → ℝ) : Finset (I → ℚ) := by
  classical
  exact Finset.univ.image (fun f : (i : I) → Fin (⌈(B : ℝ) * K i⌉₊ + 1) ↦
    fun i ↦ (f i).val / (B : ℚ))

private theorem zero_mem_boxGrid (B : ℕ) (K : I → ℝ) : (fun _ ↦ 0) ∈ boxGrid B K := by
  classical
  refine Finset.mem_image.mpr ⟨fun _ ↦ 0, Finset.mem_univ _, ?_⟩
  ext i
  simp

private theorem boxGrid_nonneg {B : ℕ} {K : I → ℝ} {r : I → ℚ} (hr : r ∈ boxGrid B K) :
    ∀ i, 0 ≤ r i := by
  classical
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hr
  intro i
  dsimp
  positivity

private theorem boxGrid_integral {B : ℕ} {K : I → ℝ} {r : I → ℚ} (hr : r ∈ boxGrid B K) :
    ∃ k : I → ℕ, ∀ i, r i = (k i : ℚ) / B := by
  classical
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hr
  exact ⟨fun i ↦ (f i).val, fun _ ↦ rfl⟩

private theorem round_box {B : ℕ} (hB : (0 : ℝ) < B) (K x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hK : ∀ i, x i ≤ K i) :
    ∃ u ∈ boxGrid B K, ∃ l ∈ boxGrid B K, ∀ i,
      (x i ≤ (u i : ℝ) ∧ (u i : ℝ) ≤ x i + 1 / B) ∧
      ((l i : ℝ) ≤ x i ∧ x i ≤ (l i : ℝ) + 1 / B) := by
  classical
  let k := fun i ↦ (B : ℝ) * x i
  have hcap i : ⌈k i⌉₊ ≤ ⌈(B : ℝ) * K i⌉₊ := Nat.ceil_mono (mul_le_mul_of_nonneg_left (hK i) hB.le)
  let u := fun i ↦ (⟨⌈k i⌉₊, Nat.lt_succ_of_le (hcap i)⟩ : Fin (⌈(B : ℝ) * K i⌉₊ + 1))
  let l := fun i ↦ (⟨⌊k i⌋₊, Nat.lt_succ_of_le ((Nat.floor_le_ceil _).trans (hcap i))⟩ :
    Fin (⌈(B : ℝ) * K i⌉₊ + 1))
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ u),
    _, Finset.mem_image_of_mem _ (Finset.mem_univ l), ?_⟩
  intro i
  have hk : 0 ≤ k i := mul_nonneg hB.le (hx i)
  simp only [u, l, Rat.cast_div, Rat.cast_natCast, ← add_div]
  constructor
  · constructor
    · exact (le_div_iff₀ hB).mpr (by simpa [k, mul_comm] using Nat.le_ceil (k i))
    · apply (div_le_iff₀ hB).mpr
      have := Nat.ceil_lt_add_one hk
      dsimp [k] at this ⊢
      rw [add_mul, div_mul_cancel₀ _ hB.ne']
      linarith
  · constructor
    · exact (div_le_iff₀ hB).mpr (by simpa [k, mul_comm] using Nat.floor_le hk)
    · exact (le_div_iff₀ hB).mpr (by simpa [k, mul_comm] using (Nat.lt_floor_add_one (k i)).le)

/-- Optimal supply widths at dual distances `d`. -/
private noncomputable def maximizer (q d : I → ℝ) (R : ℝ) : I → ℝ :=
  fun i ↦ (R / √(distanceEnergy q d)) * (q i * d i)

private theorem maximizer_value (q d : I → ℝ) (R : ℝ) (hE : 0 < distanceEnergy q d) :
    wireValue (maximizer q d R) d = R * √(distanceEnergy q d) := by
  have he := Real.sq_sqrt hE.le
  have hs := (Real.sqrt_pos.mpr hE).ne'
  calc
    _ = R / √(distanceEnergy q d) * distanceEnergy q d := by
      unfold wireValue maximizer distanceEnergy
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = R / √(distanceEnergy q d) * (√(distanceEnergy q d)) ^ 2 := by rw [he]
    _ = _ := by field_simp [hs]

private theorem maximizer_norm (q d : I → ℝ) (hq : ∀ i, 0 < q i) {R : ℝ} (hR : 0 ≤ R)
    (hE : 0 < distanceEnergy q d) : widthNorm q (maximizer q d R) = R := by
  have hsq : widthNorm q (maximizer q d R) ^ 2 = R ^ 2 := by
    rw [norm_sq _ _ hq]
    calc
      _ = (R / √(distanceEnergy q d)) ^ 2 * distanceEnergy q d := by
        rw [show (R / √(distanceEnergy q d)) ^ 2 * distanceEnergy q d =
          ∑ i, (R / √(distanceEnergy q d)) ^ 2 * (q i * d i ^ 2) by
            unfold distanceEnergy; rw [Finset.mul_sum]]
        apply Finset.sum_congr rfl
        intro i _
        unfold maximizer
        rw [mul_pow, mul_pow]
        field_simp [(hq i).ne']
      _ = _ := by rw [div_pow, Real.sq_sqrt hE.le, div_mul_cancel₀ _ hE.ne']
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · exact heq
  · have hnorm : 0 ≤ widthNorm q (maximizer q d R) := Real.sqrt_nonneg _
    linarith

/-- Cast a rational width vector into the real weighted space. -/
def realWidths (z : I → ℚ) : I → ℝ := fun i ↦ z i

private theorem zero_norm (m : I → ℝ) : widthNorm m (realWidths (fun _ ↦ 0)) = 0 :=
  by simp [realWidths, widthNorm]

variable {D S : Type*} [Fintype D] [Fintype S]

/-- The two finite grids, their common denominator, and their approximation and
comparison properties. The supply witness may depend on the spectral point. -/
structure StrictGrids (p : D → ℝ) (q : S → ℝ) (H R : ℝ) where
  /-- Positive integer giving the common mesh size through its reciprocal on both rational
  grids. -/
  denominator : ℕ
  denominator_pos : 0 < denominator
  /-- Finite rational demand-width vectors that cover every nonnegative demand of weighted norm
  at most one by coordinatewise rounding up. -/
  demands : Finset (D → ℚ)
  /-- Finite rational supply-width vectors of weighted norm at most the supply radius, among
  which strict domination is witnessed. -/
  supplies : Finset (S → ℚ)
  zero_mem_demands : (fun _ ↦ 0) ∈ demands
  zero_mem_supplies : (fun _ ↦ 0) ∈ supplies
  demand_integral : ∀ z ∈ demands, ∃ k : D → ℕ, ∀ i, z i = (k i : ℚ) / denominator
  supply_integral : ∀ w ∈ supplies, ∃ k : S → ℕ, ∀ i, w i = (k i : ℚ) / denominator
  slack : (1 + (1 / denominator : ℝ) * widthNorm p (fun _ ↦ 1)) * √H +
    (1 / denominator : ℝ) * widthNorm q (fun _ ↦ 1) < R
  demand_norm : ∀ z ∈ demands, widthNorm p (realWidths z) ≤
    1 + (1 / denominator : ℝ) * widthNorm p (fun _ ↦ 1)
  supply_norm : ∀ w ∈ supplies, widthNorm q (realWidths w) ≤ R
  cover : ∀ x : D → ℝ, (∀ i, 0 ≤ x i) → widthNorm p x ≤ 1 →
    ∃ z ∈ demands, ∀ i, x i ≤ z i ∧ (z i : ℝ) ≤ x i + 1 / denominator
  strict : ∀ z ∈ demands, ∀ (d : D → ℝ) (e : S → ℝ), (∀ i, 0 ≤ e i) →
    0 < distanceEnergy q e → distanceEnergy p d ≤ H * distanceEnergy q e →
    ∃ w ∈ supplies, wireValue (realWidths z) d < wireValue (realWidths w) e

/-- Uniform finite rational approximation in the first part of Theorem 6.1.
The grid is independent of the demand widths and of the spectral point. -/
theorem exists_strict_grids (p : D → ℝ) (q : S → ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) {H R : ℝ} (hH : 0 ≤ H) (hR : √H < R) : Nonempty (StrictGrids p q H R) := by
  classical
  let P := widthNorm p (fun _ ↦ 1)
  let Q := widthNorm q (fun _ ↦ 1)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hgap : 0 < R - √H := sub_pos.mpr hR
  obtain ⟨B, hB⟩ := exists_nat_gt ((√H * P + Q) / (R - √H))
  have hpos : (0 : ℝ) < B := (div_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hP) hQ)
    hgap.le).trans_lt hB
  let ε : ℝ := 1 / B
  have hε : 0 ≤ ε := div_nonneg zero_le_one hpos.le
  have hslack : (1 + ε * P) * √H + ε * Q < R := by
    have ht : (√H * P + Q) / B < R - √H := (div_lt_iff₀ hpos).mpr (by
      linarith only [(div_lt_iff₀ hgap).mp hB])
    dsimp [ε]
    rw [show (1 + 1 / (B : ℝ) * P) * √H + 1 / B * Q = √H + (√H * P + Q) / B by ring]
    linarith
  let Z := (boxGrid B (fun i ↦ √(p i))).filter fun z ↦ widthNorm p (realWidths z) ≤ 1 + ε * P
  let W := (boxGrid B (fun i ↦ √(q i) * R)).filter fun w ↦ widthNorm q (realWidths w) ≤ R
  refine ⟨⟨B, Nat.cast_pos.mp hpos, Z, W,
    Finset.mem_filter.mpr ⟨zero_mem_boxGrid _ _, (zero_norm _).trans_le
      (add_nonneg zero_le_one (mul_nonneg hε hP))⟩,
    Finset.mem_filter.mpr ⟨zero_mem_boxGrid _ _,
      (zero_norm _).trans_le ((Real.sqrt_nonneg H).trans hR.le)⟩,
    fun _ hz ↦ boxGrid_integral (Finset.mem_filter.mp hz).1,
    fun _ hw ↦ boxGrid_integral (Finset.mem_filter.mp hw).1, hslack,
    fun _ hz ↦ (Finset.mem_filter.mp hz).2, fun _ hw ↦ (Finset.mem_filter.mp hw).2, ?_, ?_⟩⟩
  · intro x hx hnorm
    have hcap i : x i ≤ √(p i) := (coordinate_le p x hp i).trans <| by
      simpa using mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg (p i))
    obtain ⟨z, hz, _, _, happrox⟩ := round_box hpos _ x hx hcap
    refine ⟨z, Finset.mem_filter.mpr ⟨hz, ?_⟩, fun i ↦ (happrox i).1⟩
    have hz0 i : 0 ≤ realWidths z i := Rat.cast_nonneg.mpr (boxGrid_nonneg hz i)
    exact (widthNorm_round_le p x _ hp hε hz0 (fun i ↦ (happrox i).1.2)).trans
      (add_le_add_left hnorm _)
  · intro z hz d e he hE hcomp
    let wstar := maximizer q e R
    have hR0 := (Real.sqrt_nonneg H).trans hR.le
    have hw i : 0 ≤ wstar i := mul_nonneg (div_nonneg hR0 (Real.sqrt_nonneg _))
      (mul_nonneg (hq i).le (he i))
    have hnorm : widthNorm q wstar = R := maximizer_norm q e hq hR0 hE
    have hcap i : wstar i ≤ √(q i) * R := by simpa [hnorm] using coordinate_le q wstar hq i
    obtain ⟨_, _, w, hwmem, happrox⟩ := round_box hpos _ wstar hw hcap
    have hw0 i : 0 ≤ realWidths w i := Rat.cast_nonneg.mpr (boxGrid_nonneg hwmem i)
    refine ⟨w, Finset.mem_filter.mpr ⟨hwmem, (norm_mono q _ _ hq hw0
      (fun i ↦ (happrox i).2.1)).trans hnorm.le⟩, ?_⟩
    let L := √(distanceEnergy q e)
    have hL : 0 < L := Real.sqrt_pos.mpr hE
    have hdual : √(distanceEnergy p d) ≤ √H * L := by
      rw [← Real.sqrt_mul hH]; exact Real.sqrt_le_sqrt hcomp
    have hzbound : widthNorm p (realWidths z) ≤ 1 + ε * P := (Finset.mem_filter.mp hz).2
    have hzvalue : wireValue (realWidths z) d ≤ (1 + ε * P) * (√H * L) :=
      (wireValue_le _ _ _ hp).trans (mul_le_mul hzbound hdual (Real.sqrt_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg hε hP)))
    have hwvalue := wireValue_mono wstar (fun i ↦ realWidths w i + ε) e
      (fun i ↦ (happrox i).2.2) he
    rw [add_error_value, show wireValue wstar e = R * L from maximizer_value q e R hE] at hwvalue
    have hones := wireValue_le q (fun _ ↦ 1) e hq
    change wireValue (fun _ ↦ 1) e ≤ Q * L at hones
    nlinarith only [hzvalue, hwvalue, mul_le_mul_of_nonneg_left hones hε,
      mul_lt_mul_of_pos_right hslack hL]

/-- Scaling all widths by a nonnegative factor scales their norm by that factor. -/
theorem widthNorm_scale (p x : I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    widthNorm p (fun i ↦ a * x i) = a * widthNorm p x := by
  unfold widthNorm
  simp_rw [mul_pow, mul_div_assoc]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- Scaling all widths scales the logarithmic wire value. -/
theorem wireValue_scale (x d : I → ℝ) (a : ℝ) :
    wireValue (fun i ↦ a * x i) d = a * wireValue x d := by
  simp [wireValue, Finset.mul_sum, mul_assoc]

namespace StrictGrids

variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ} (G : StrictGrids p q H R)

/-- Demand bit widths when the base scale is `t * G.denominator`. -/
noncomputable def demandWidths (t : ℕ) (z : G.demands) (i : D) : ℕ :=
  t * (G.demand_integral _ z.property).choose i

/-- Supply bit widths on the same base scale. -/
noncomputable def supplyWidths (t : ℕ) (w : G.supplies) (i : S) : ℕ :=
  t * (G.supply_integral _ w.property).choose i

@[simp] theorem cast_demandWidths (t : ℕ) (z : G.demands) (i : D) :
    (G.demandWidths t z i : ℝ) = ((t * G.denominator : ℕ) : ℝ) * (z.val i : ℝ) := by
  rw [(G.demand_integral _ z.property).choose_spec i]
  unfold demandWidths
  push_cast
  field_simp [show (G.denominator : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr G.denominator_pos.ne']

@[simp] theorem cast_supplyWidths (t : ℕ) (w : G.supplies) (i : S) :
    (G.supplyWidths t w i : ℝ) = ((t * G.denominator : ℕ) : ℝ) * (w.val i : ℝ) := by
  rw [(G.supply_integral _ w.property).choose_spec i]
  unfold supplyWidths
  push_cast
  field_simp [show (G.denominator : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr G.denominator_pos.ne']

/-- The finite supply list has the required integral norm bound at every multiple. -/
theorem supplyWidths_norm_le (t : ℕ) (w : G.supplies) :
    widthNorm q (fun i ↦ (G.supplyWidths t w i : ℝ)) ≤ (t * G.denominator : ℕ) * R := by
  simp_rw [cast_supplyWidths]
  rw [widthNorm_scale _ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (G.supply_norm _ w.property) (by positivity)

/-- At any positive multiple of the mesh denominator the integer widths retain
strict comparison. The supply index is chosen after the two distance patterns. -/
theorem integer_strict {t : ℕ} (ht : 0 < t) (z : G.demands) (d : D → ℝ) (e : S → ℝ)
    (he : ∀ i, 0 ≤ e i) (hE : 0 < distanceEnergy q e)
    (hcomp : distanceEnergy p d ≤ H * distanceEnergy q e) :
    ∃ w : G.supplies, wireValue (fun i ↦ (G.demandWidths t z i : ℝ)) d <
      wireValue (fun i ↦ (G.supplyWidths t w i : ℝ)) e := by
  obtain ⟨w, hw, hval⟩ := G.strict z z.property d e he hE hcomp
  refine ⟨⟨w, hw⟩, ?_⟩
  simp_rw [cast_demandWidths, cast_supplyWidths, wireValue_scale]
  exact mul_lt_mul_of_pos_left hval (Nat.cast_pos.mpr (Nat.mul_pos ht G.denominator_pos))

/-- Multiples of the common denominator can exceed any prescribed base size. -/
theorem exists_large_scale (b : ℕ) : ∃ t : ℕ, 0 < t ∧ b < t * G.denominator := by
  refine ⟨b + 1, Nat.succ_pos _, (Nat.lt_succ_self _).trans_le ?_⟩
  simpa using Nat.mul_le_mul_left (b + 1) G.denominator_pos

end StrictGrids

end MotifGrid

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MotifWidths.lean
section

/-!
# Selector and payload widths in a fixed motif

Theorem 6.1 of *VP and VNP differ over every field* first fixes a denominator
multiple and then a power of the base identity. This order matters because the
number of direct-sum copies can depend on the chosen multiple. Every subsequent
input uses repetitions of that single base block. Its selector overhead can
be made arbitrarily small, and its padding costs a constant in squared width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifWidths

open MotifGrid

/-- The least number of bits for a base selector, indexing a direct-sum
copy and the `h` independent choices of supply grid point. -/
def selectorBits (K n h : ℕ) : ℕ := Nat.clog 2 (K * n ^ h)

theorem selector_capacity (K n h : ℕ) : K * n ^ h ≤ 2 ^ selectorBits K n h :=
  Nat.le_pow_clog (by decide) _

private theorem selectorBits_le (K n h : ℕ) :
    selectorBits K n h ≤ Nat.clog 2 K + h * Nat.clog 2 n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add, Nat.mul_comm h, pow_mul]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

/-- Arbitrarily small selector fraction, with an arbitrary dependence of the
number `K t` of direct-sum copies on the denominator multiple `t`. -/
theorem exists_selector_block (den n : ℕ) (hd : 0 < den) (K : ℕ → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t h : ℕ, 0 < t ∧ 0 < h ∧
      (selectorBits (K t) n h : ℝ) / (h * (t * den) : ℝ) < δ := by
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * (Nat.clog 2 n : ℝ) / δ)
  have ht0 : 0 < t := Nat.cast_pos.mp ((by positivity : 0 ≤ 2 * (Nat.clog 2 n : ℝ) / δ).trans_lt ht)
  obtain ⟨h, hh⟩ := exists_nat_gt (2 * (Nat.clog 2 (K t) : ℝ) / δ)
  have hh0 : 0 < h :=
    Nat.cast_pos.mp ((by positivity : 0 ≤ 2 * (Nat.clog 2 (K t) : ℝ) / δ).trans_lt hh)
  let B : ℝ := t * den
  have htB : (t : ℝ) ≤ B := by
    change (t : ℝ) ≤ t * den
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have hB1 : 1 ≤ B := (show (1 : ℝ) ≤ t by exact_mod_cast ht0).trans htB
  have hn : 2 * (Nat.clog 2 n : ℝ) < B * δ :=
    ((div_lt_iff₀ hδ).mp ht).trans_le (mul_le_mul_of_nonneg_right htB hδ.le)
  have hK := (div_lt_iff₀ hδ).mp hh
  have hs : (selectorBits (K t) n h : ℝ) ≤ (Nat.clog 2 (K t) : ℝ) + h * (Nat.clog 2 n : ℝ) :=
    by exact_mod_cast selectorBits_le (K t) n h
  have hhB : 0 < (h : ℝ) * B := mul_pos (Nat.cast_pos.mpr hh0) (zero_lt_one.trans_le hB1)
  refine ⟨t, h, ht0, hh0, (div_lt_iff₀ hhB).mpr ?_⟩
  have hK' := hK.trans_le (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg h) hδ.le) hB1)
  nlinarith only [hs, hK', mul_lt_mul_of_pos_left hn (Nat.cast_pos.mpr hh0)]

/-- A single strictly positive tolerance leaves room for the selector bits
inside the prescribed squared energy coefficient. -/
theorem exists_selector_tolerance (R Q H' : ℝ) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hR' : R < √H') : ∃ δ > 0, ∀ x : ℝ, 0 ≤ x → x < δ → (R + x * Q) ^ 2 < H' := by
  have hq1 : 0 < Q + 1 := by linarith only [hQ]
  refine ⟨(√H' - R) / (Q + 1), div_pos (sub_pos.mpr hR') hq1, fun x hx hxt => ?_⟩
  have hlt := (lt_div_iff₀ hq1).mp hxt
  have hsq := (sq_lt_sq₀ (add_nonneg hR (mul_nonneg hx hQ)) (Real.sqrt_nonneg H')).mpr
    (show R + x * Q < √H' by linarith only [hx, hlt])
  rwa [Real.sq_sqrt (Real.sqrt_pos.mp (hR.trans_lt hR')).le] at hsq

variable {I : Type*} [Fintype I]

/-- Triangle inequality for the aggregate payload over any finite selector list. -/
theorem widthNorm_sum_le {T : Type*} [Fintype T] (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (x : T → I → ℝ) :
    widthNorm p (fun i => ∑ t, x t i) ≤ ∑ t, widthNorm p (x t) := by
  let y := fun i => ∑ t, x t i
  let d := fun i => y i / p i
  have he : √(distanceEnergy p d) = widthNorm p y := by
    unfold distanceEnergy widthNorm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [d]
    field_simp [(hp i).ne']
  have hy : wireValue y d = widthNorm p y ^ 2 := by
    rw [norm_sq _ _ hp]
    unfold wireValue
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [d]
    ring
  have hval : wireValue y d = ∑ t, wireValue (x t) d := by
    unfold wireValue y
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun t _ => wireValue_le p (x t) d hp)
  rw [he, ← Finset.sum_mul, ← hval, hy, sq] at hn
  rcases (Real.sqrt_nonneg (∑ i, y i ^ 2 / p i)).eq_or_lt with h0 | hpos
  · change widthNorm p y ≤ _
    rw [show widthNorm p y = 0 from h0.symm]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  · exact le_of_mul_le_mul_right hn hpos

/-- Number of repetitions of a block of width scale `L`. -/
noncomputable def copies (t : ℝ) (L : ℕ) : ℕ := ⌈t / L⌉₊

theorem copies_spec {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : 0 < L) :
    t ≤ (copies t L : ℝ) * L ∧ (copies t L : ℝ) * L ≤ t + L := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  constructor
  · exact (div_le_iff₀ hL').mp (Nat.le_ceil _)
  · have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ht hL'.le)).le hL'.le
    rwa [add_mul, div_mul_cancel₀ _ hL'.ne', one_mul] at h

/-- The surplus demand bits can be fixed at both endpoints. -/
theorem copies_dominate (p : I → ℝ) (b base : I → ℕ) {L : ℕ} (hL : 0 < L)
    (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hcover : ∀ i, (b i : ℝ) ≤ widthNorm p (fun j => b j) * z i)
    (hbase : ∀ i, (base i : ℝ) = L * z i) :
    ∀ i, b i ≤ copies (widthNorm p (fun j => b j)) L * base i := by
  intro i
  have hn : 0 ≤ widthNorm p (fun j => b j) := Real.sqrt_nonneg _
  have h := mul_le_mul_of_nonneg_right (copies_spec hn hL).1 (hz i)
  exact_mod_cast (show (b i : ℝ) ≤ (copies (widthNorm p (fun j => b j)) L : ℝ) * base i by
    rw [hbase, ← mul_assoc]; exact (hcover i).trans h)

/-- Given any admitted total payload vector, add the selector bits on every
supply edge. The linear term from rounding the number of blocks is absorbed
by the strict margin in the quadratic coefficient. -/
theorem padded_energy_le (q : I → ℝ) (hq : ∀ i, 0 < q i) {L s : ℕ} (hL : 0 < L)
    {R H' : ℝ} (hR : 0 ≤ R)
    (hgap : (R + s / (L : ℝ) * widthNorm q (fun _ => 1)) ^ 2 < H') :
    ∃ C : ℝ, ∀ (t : ℝ) (v : I → ℕ), 0 ≤ t →
      widthNorm q (fun i => v i) ≤ (copies t L : ℝ) * L * R →
      widthNorm q (fun i => (v i + copies t L * s : ℕ)) ^ 2 ≤ H' * t ^ 2 + C := by
  let A := R + s / (L : ℝ) * widthNorm q (fun _ => 1)
  have hA : 0 ≤ A := add_nonneg hR (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hg : 0 < H' - A ^ 2 := sub_pos.mpr hgap
  refine ⟨H' * A ^ 2 * L ^ 2 / (H' - A ^ 2), fun t v ht hv => ?_⟩
  let u := copies t L
  let c := fun i => ((v i + u * s : ℕ) : ℝ)
  have hnorm : widthNorm q c ≤
      widthNorm q (fun i => v i) + (u * s : ℝ) * widthNorm q (fun _ => 1) :=
    widthNorm_round_le q _ c hq (by positivity) (fun i => Nat.cast_nonneg _) (fun i => by simp [c])
  have hpad : widthNorm q c ≤ (t + L) * A := by
    calc
      _ ≤ (u : ℝ) * L * R + (u * s : ℝ) * widthNorm q (fun _ => 1) :=
        hnorm.trans (add_le_add hv le_rfl)
      _ = ((u : ℝ) * L) * A := by unfold A; field_simp [Nat.cast_ne_zero.mpr hL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (copies_spec ht hL).2 hA
  have hpadded : 0 ≤ (t + L) * A := mul_nonneg (add_nonneg ht (Nat.cast_nonneg L)) hA
  apply ((sq_le_sq₀ (Real.sqrt_nonneg _) hpadded).mpr hpad).trans
  rw [← sub_le_iff_le_add']
  apply (le_div_iff₀ hg).mpr
  nlinarith only [sq_nonneg ((H' - A ^ 2) * t - A ^ 2 * L)]

variable {D S : Type*} [Fintype D] [Fintype S]
variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ}

/-- Choosing the upper demand grid point makes the repeated integer base
widths large enough at every edge, including when all demand widths vanish. -/
theorem exists_padded_grid (G : StrictGrids p q H R) (hp : ∀ i, 0 < p i)
    (t h : ℕ) (ht : 0 < t) (hh : 0 < h) (b : D → ℕ) :
    ∃ z : G.demands, ∀ i,
      b i ≤ copies (widthNorm p (fun j => b j)) (h * (t * G.denominator)) *
        (h * G.demandWidths t z i) := by
  let N := widthNorm p (fun j => (b j : ℝ))
  have hn : 0 ≤ N := Real.sqrt_nonneg _
  let x := fun i => N⁻¹ * (b i : ℝ)
  have hx i : 0 ≤ x i := mul_nonneg (inv_nonneg.mpr hn) (Nat.cast_nonneg _)
  have hnorm : widthNorm p x ≤ 1 := by
    rw [show x = (fun i => N⁻¹ * (b i : ℝ)) from rfl, widthNorm_scale _ _ (inv_nonneg.mpr hn)]
    change N⁻¹ * N ≤ 1
    rcases eq_or_ne N 0 with he | he <;> simp [he]
  obtain ⟨z, hz, hcover⟩ := G.cover x hx hnorm
  refine ⟨⟨z, hz⟩, copies_dominate p b _ (Nat.mul_pos hh (Nat.mul_pos ht G.denominator_pos))
    (realWidths z) (fun i => (hx i).trans (hcover i).1) ?_ ?_⟩
  · intro i
    rcases hn.eq_or_lt with hn0 | hn0
    · have h := coordinate_le p (fun j => (b j : ℝ)) hp i
      change (b i : ℝ) ≤ √(p i) * N at h
      change (b i : ℝ) ≤ N * _
      simpa [← hn0] using h
    · have h := mul_le_mul_of_nonneg_left (hcover i).1 hn
      dsimp only [x] at h
      rwa [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at h
  · intro i
    simp [realWidths, mul_assoc]

/-- Adding the `h` supply grid points for a base selector costs at most `hBR`. -/
theorem base_payload_bound (G : StrictGrids p q H R) (hq : ∀ i, 0 < q i)
    (t h : ℕ) (w : Fin h → G.supplies) :
    widthNorm q (fun i => ((∑ j, G.supplyWidths t (w j) i : ℕ) : ℝ)) ≤
      (h * (t * G.denominator) : ℕ) * R := by
  push_cast
  calc
    _ ≤ ∑ j, widthNorm q (fun i => (G.supplyWidths t (w j) i : ℝ)) := widthNorm_sum_le _ hq _
    _ ≤ ∑ _j : Fin h, ((t * G.denominator : ℕ) : ℝ) * R :=
      Finset.sum_le_sum fun j _ => G.supplyWidths_norm_le t (w j)
    _ = _ := by simp [mul_assoc]

/-- The number of base copies and every coordinate of every admitted outer
payload are bounded linearly in the largest input width. -/
theorem outer_indices_linear (p : D → ℝ) (q : S → ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ (M : ℕ) (b : D → ℕ) (v : S → ℕ), (∀ i, b i ≤ M) →
      widthNorm q (fun i => v i) ≤ (copies (widthNorm p (fun i => b i)) L : ℝ) * L * R →
      (copies (widthNorm p (fun i => b i)) L : ℝ) ≤ C * (M + 1) ∧
      ∀ i, (v i : ℝ) ≤ C * (M + 1) := by
  let P := widthNorm p (fun _ => 1)
  let Q := ∑ i, √(q i)
  let C := max (P + L) (Q * R * (P + L))
  refine ⟨C, fun M b v hb hv => ?_⟩
  let N := widthNorm p (fun i => (b i : ℝ))
  let u := copies N L
  have hN : N ≤ M * P := by
    calc
      N ≤ widthNorm p (fun _ => (M : ℝ) * 1) := norm_mono p _ _ hp
        (fun i => Nat.cast_nonneg _) (fun i => by simpa using hb i)
      _ = M * P := widthNorm_scale _ _ (Nat.cast_nonneg _)
  have hp0 : 0 ≤ P := Real.sqrt_nonneg _
  have hu : (u : ℝ) * L ≤ (P + L) * (M + 1) := by
    have h := (copies_spec (show 0 ≤ N from Real.sqrt_nonneg _) hL).2
    change (u : ℝ) * L ≤ N + L at h
    nlinarith only [h, hN, hp0, mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) (Nat.cast_nonneg L)]
  constructor
  · have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    exact (le_mul_of_one_le_right (Nat.cast_nonneg u) h1).trans
      (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · intro i
    have hi : √(q i) ≤ Q := Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (q j))
      (Finset.mem_univ i)
    have hq0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    calc
      (v i : ℝ) ≤ √(q i) * widthNorm q (fun j => v j) := coordinate_le q (fun j => (v j : ℝ)) hq i
      _ ≤ Q * ((u : ℝ) * L * R) := mul_le_mul hi hv (Real.sqrt_nonneg _) hq0
      _ = Q * R * ((u : ℝ) * L) := by ring
      _ ≤ Q * R * ((P + L) * (M + 1)) := mul_le_mul_of_nonneg_left hu (mul_nonneg hq0 hR)
      _ ≤ C * (M + 1) := by rw [← mul_assoc]; gcongr; exact le_max_right _ _

end MotifWidths

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MotifSupplyEnergy.lean
section

/-!
# Positive spectral energy of a connected supply motif

In Theorem 6.1 the binary supply network restricts to the two-entry diagonal:
at each party the local map selects the same output color on every incident
wire. The selected coefficient is one precisely when the coloring is
constant along every edge. Connectivity therefore forces the sum of the
supply wire distances to be at least one at each spectral point.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector.Supply

/-- Edgewise agreement of colors propagates along paths of the supply graph. -/
theorem color_eq_of_connected {J E I : Type*} (G : MotifSelector.Supply J E) (color : J → I)
    (h : ∀ e, color (G.src e) = color (G.dst e)) (j l : J) : color j = color l := by
  induction G.connected j l with
  | refl => rfl
  | tail _ step ih =>
    rcases step with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ih.trans (h e)
    · exact ih.trans (h e).symm

end MotifSelector.Supply

namespace WireTensor

variable {k J : Type*} [Fintype J] [Nonempty J]

/-- A connected network of equality wires realizes the diagonal by selecting
the output color on every incident half-wire. -/
theorem connectedNetwork_restricts_diagonal [CommSemiring k] {E I : Type*}
    [Fintype E] [Fintype I] (a b : E → J)
    (hconn : ∀ x : J → I, (∀ e, x (a e) = x (b e)) → ∀ i j, x i = x j) :
    Restricts (wireNetwork (k := k) a b (fun _ ↦ I)) (diagonal I) := by
  classical
  let W := wireNetwork (k := k) a b (fun _ ↦ I)
  let select (j : J) (i : I) : W.Basis j := ⟨fun _ _ ↦ i, fun _ _ ↦ i⟩
  refine ⟨_, (applyLocal_pullback select W.coeff).trans ?_⟩
  funext x
  simp only [W, select, wireNetwork, diagonal, Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    let j : J := Classical.ofNonempty
    exact ⟨x j, fun i ↦ hconn x h i j⟩
  · rintro ⟨c, hc⟩ e
    exact (hc (a e)).trans (hc (b e)).symm

namespace SpectralPoint

variable [Field k] {E : Type} [Fintype E] (F : SpectralPoint k J) (a b : E → J)
variable (hconn : ∀ x : J → Fin 2, (∀ e, x (a e) = x (b e)) → ∀ i j, x i = x j)
include hconn

/-- The binary supply network has value at least two, giving a logarithmic
lower bound on the sum of the edge distances. -/
theorem one_le_sum_connected_wireDistance : 1 ≤ ∑ e, F.wireDistance (a e) (b e) := by
  have h := F.monotone (connectedNetwork_restricts_diagonal (k := k) a b hconn)
  rw [F.value_diagonal_fin] at h
  have hreal : (2 : ℝ) ≤ F.value (wireNetwork a b (fun _ ↦ Fin 2)) := by exact_mod_cast h
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hreal
  have hsum := F.log2_value_binary_wireNetwork a b (fun _ ↦ 1)
  simpa only [pow_one, Nat.cast_one, one_mul] using
    ((one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2 hlog).trans_eq hsum

/-- Some supply edge has positive spectral distance. -/
theorem exists_pos_connected_wireDistance : ∃ e, 0 < F.wireDistance (a e) (b e) := by
  by_contra! h
  have hnonpos := Finset.sum_nonpos (s := Finset.univ) (fun e _ ↦ h e)
  linarith [F.one_le_sum_connected_wireDistance a b hconn]

/-- The weighted supply energy in Theorem 6.1 is positive for every
spectral point when all edge masses are positive. -/
theorem connected_distanceEnergy_pos (q : E → ℝ) (hq : ∀ e, 0 < q e) :
    0 < MotifGrid.distanceEnergy q (fun e ↦ F.wireDistance (a e) (b e)) := by
  obtain ⟨e, he⟩ := F.exists_pos_connected_wireDistance a b hconn
  apply (mul_pos (hq e) (sq_pos_of_pos he)).trans_le
  exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hq i).le (sq_nonneg (F.wireDistance (a i) (b i))))
    (Finset.mem_univ e)

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI

end

module

public import specs.«2609.11588».RealRankSteps
public import proofs.«2609.11588».RankCoordinateMaps

/-! Proofs of the source sign-dependent real rank steps specified
in `specs/2609.11588/RealRankSteps.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs

theorem negative_real_one_call_formula : Statements.NegativeRealOneCallFormula := by
  intro μ n hn htop u v s t γ δ hu hv hs ht
  dsimp only
  let a : ℝ := Real.sqrt (-μ (n + 1))
  let ρ : ℂ := (a : ℂ) * Complex.I
  let π₁ : ℂ →ₗ[ℝ] ℝ := a⁻¹ • Complex.imLm
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hasq : a * a = -μ (n + 1) := by
    simpa only [pow_two] using Real.sq_sqrt (show 0 ≤ -μ (n + 1) by linarith)
  have hρ : ρ * ρ = algebraMap ℝ ℂ (μ (n + 1)) := by
    apply Complex.ext <;> simp [ρ, Complex.mul_re, Complex.mul_im, hasq]
  have hπ₀ : ∀ r r' : ℝ,
      Complex.reLm (algebraMap ℝ ℂ r + ρ * algebraMap ℝ ℂ r') = r := by
    intro r r'
    simp [ρ, Complex.mul_re, Complex.mul_im]
  have hπ₁ : ∀ r r' : ℝ,
      π₁ (algebraMap ℝ ℂ r + ρ * algebraMap ℝ ℂ r') = r' := by
    intro r r'
    simp [π₁, ρ, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt ha)]
  have h := one_call_root (S := ℂ) μ (1 / 2) (by norm_num) n ρ Complex.reLm π₁
    hρ hπ₀ hπ₁ u v s t γ δ hu hv hs ht
  dsimp only at h
  have hhalf : algebraMap ℝ ℂ (1 / 2 : ℝ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf] at h
  have hproj (z : Coordinates ℂ n) :
      projectCoefficients π₁ n z = a⁻¹ • projectCoefficients Complex.imLm n z := by
    funext i
    rfl
  rw [hproj] at h
  exact h

theorem two_call_alternating_rank_step : Statements.TwoCallAlternatingRankStep := by
  intro μ n hn ρ ρinv r hρ hinv hr
  obtain ⟨layout⟩ := packed_tower_layout_exists
  let f := fun x y : NonunitIndex n → ℝ => alternating μ (1 / 2) n (insertNonunit n x) (insertNonunit n y)
  let outPlus := rankRealOutput n (1 / 2 : ℝ) (-((1 / 2) * ρinv))
  let outMinus := rankRealOutput n (1 / 2 : ℝ) ((1 / 2) * ρinv)
  let g := fun x y : NonunitIndex (n + 1) → ℝ =>
    outPlus (f (rankRealChild layout n ρ x) (rankRealChild layout n ρ y)) +
      outMinus (f (rankRealChild layout n (-ρ) x) (rankRealChild layout n (-ρ) y))
  have hp := bilinear_rank_linear_composition f r hr (rankRealChild layout n ρ) (rankRealChild layout n ρ) outPlus
  have hm := bilinear_rank_linear_composition f r hr (rankRealChild layout n (-ρ)) (rankRealChild layout n (-ρ)) outMinus
  have hg : HasBilinearRankAtMost (R := ℝ) g (r + r) := bilinear_rank_addition _ _ r r hp hm
  have h := bilinear_rank_addition _ g (6 * (2 ^ n - 1)) (r + r) (nonrecursive_imaginary_rank μ n hn) hg
  have he : (fun x y : NonunitIndex (n + 1) → ℝ =>
      alternating μ (1 / 2) (n + 1) (insertNonunit (n + 1) x) (insertNonunit (n + 1) y)) =
      fun x y => nonrecursive μ n (insertNonunit (n + 1) x) (insertNonunit (n + 1) y) + g x y := by
    funext x y
    have hc := recombine_correct μ (1 / 2) (by norm_num) n ρ ρinv
      (insertNonunit (n + 1) x) (insertNonunit (n + 1) y) hρ hinv
      (insert_nonunit_is_imaginary (n + 1) x) (insert_nonunit_is_imaginary (n + 1) y)
    dsimp only [recombine, twoCalls] at hc
    rw [rank_two_call_output_sum, ← rank_real_child_decode layout n ρ x,
      ← rank_real_child_decode layout n ρ y, ← rank_real_child_decode layout n (-ρ) x,
      ← rank_real_child_decode layout n (-ρ) y] at hc
    exact hc.symm
  rw [he]
  exact h

theorem one_call_alternating_rank_step : Statements.OneCallAlternatingRankStep := by
  intro μ n hn ρ π₀ π₁ r hρ hπ₀ hπ₁ hr
  obtain ⟨layout⟩ := packed_tower_layout_exists
  let f := fun x y : NonunitIndex n → ℂ =>
    alternating (fun k => (μ k : ℂ)) (1 / 2) n (insertNonunit n x) (insertNonunit n y)
  let g := fun x y : NonunitIndex (n + 1) → ℝ =>
    rankComplexOutput n π₀ π₁ (f (rankComplexChild layout n ρ x) (rankComplexChild layout n ρ y))
  have hg : HasBilinearRankAtMost (R := ℝ) g r :=
    bilinear_rank_linear_composition f r hr (rankComplexChild layout n ρ) (rankComplexChild layout n ρ)
      (rankComplexOutput n π₀ π₁)
  have h := bilinear_rank_addition _ g (6 * (2 ^ n - 1)) r (nonrecursive_imaginary_rank μ n hn) hg
  have he : (fun x y : NonunitIndex (n + 1) → ℝ =>
      alternating μ (1 / 2) (n + 1) (insertNonunit (n + 1) x) (insertNonunit (n + 1) y)) =
      fun x y => nonrecursive μ n (insertNonunit (n + 1) x) (insertNonunit (n + 1) y) + g x y := by
    funext x y
    dsimp only [g, f]
    rw [rank_complex_output_decode, rank_complex_child_decode, rank_complex_child_decode]
    let X := insertNonunit (n + 1) x
    let Y := insertNonunit (n + 1) y
    have hx : IsImaginary X := insert_nonunit_is_imaginary (n + 1) x
    have hy : IsImaginary Y := insert_nonunit_is_imaginary (n + 1) y
    have hone := one_call_root (S := ℂ) μ (1 / 2) (by norm_num) n ρ π₀ π₁ hρ hπ₀ hπ₁
      (left X) (left Y) (imaginaryPart (right X)) (imaginaryPart (right Y))
      (realPart (right X)) (realPart (right Y)) (imaginary_left n X hx) (imaginary_left n Y hy)
      (imaginary_part_is_imaginary n (right X)) (imaginary_part_is_imaginary n (right Y))
    dsimp only at hone
    have hhalf : algebraMap ℝ ℂ (1 / 2 : ℝ) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf, ← scalar_imaginary_split n (right X), ← scalar_imaginary_split n (right Y), pair_halves, pair_halves] at hone
    rw [show alternating μ (1 / 2) (n + 1) (insertNonunit (n + 1) x) (insertNonunit (n + 1) y) = _ from hone]
    apply halves_ext n <;> simp [nonrecursive] <;> abel
  rw [he]
  exact h

theorem positive_parameter_rank_step : Statements.PositiveParameterRankStep := by
  intro μ n hn htop r hr
  let ρ := Real.sqrt (μ (n + 1))
  have hρ : ρ * ρ = μ (n + 1) := by simpa only [pow_two] using Real.sq_sqrt (le_of_lt htop)
  have hρn : ρ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 htop)
  exact two_call_alternating_rank_step μ n hn ρ ρ⁻¹ r hρ (mul_inv_cancel₀ hρn) hr

theorem negative_parameter_rank_step : Statements.NegativeParameterRankStep := by
  intro μ n hn htop r hr
  let ρ := realCoefficientRoot (μ (n + 1))
  have hρ : ρ * ρ = algebraMap ℝ ℂ (μ (n + 1)) := real_coefficient_root_square _
  have hns : ¬IsSquare (μ (n + 1)) := by
    rintro ⟨a, ha⟩
    nlinarith [mul_self_nonneg a]
  obtain ⟨π₀, π₁, hproj⟩ := nonsquare_root_projections ℝ ℂ (μ (n + 1)) ρ hns hρ
  exact one_call_alternating_rank_step μ n hn ρ π₀ π₁ r hρ
    (fun a b => (hproj a b).1) (fun a b => (hproj a b).2) hr

end MachineProofs.CayleyDickson.Proofs

module

public import specs.«2609.11588».SharpFields
public import proofs.«2609.11588».PackedOneMultiplication
public import proofs.«2609.11588».Fields
public import proofs.«2609.11588».CoefficientFormula
public import proofs.«2609.11588».QuadraticRanks
public import proofs.«2609.11588».SharpArithmetic

/-! Proofs of the sharp field specializations specified in
`specs/2609.11588/SharpFields.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic
universe u v

theorem quadratic_coefficient_model_exists (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K]
    [Module.Finite F K] : Statements.QuadraticCoefficientModelExists F K := by
  intro ε θ hε hθ hdeg
  let vectors : Fin 2 → K := ![1, θ]
  have hv : LinearIndependent F vectors := nonsquare_root_independent F K ε θ hε hθ
  have hs : Submodule.span F (Set.range vectors) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank (by simpa only [Fintype.card_fin] using hdeg.symm)
  have hsurj := (span_range_eq_top_iff_surjective_fintypeLinearCombination F vectors).mp hs
  let model : CoefficientModel F K := {
    dimension := 2
    dimension_pos := by decide
    generator := vectors
    represent := fun s => Classical.choose (hsurj s)
    represent_correct := fun s => Classical.choose_spec (hsurj s)
  }
  let unit : CoefficientUnit model := { index := 0, generator_eq_one := rfl }
  have hformula : Nonempty (CoefficientFormula model 3) := quadratic_coefficient_formula_exists model
    (Equiv.refl (Fin 2)) ε θ rfl rfl hθ
  exact ⟨model, rfl, ⟨unit⟩, hformula⟩

theorem quadratic_extension_sharp_ranks (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K]
    [Module.Finite F K] : Statements.QuadraticExtensionSharpRanks F K := by
  intro ε θ hε hθ hdeg μ hchar hμ hroots
  obtain ⟨model, _hdim, ⟨unit⟩, ⟨formula⟩⟩ := quadratic_coefficient_model_exists F K ε θ hε hθ hdeg
  obtain ⟨ρ, hρ⟩ := hroots
  obtain ⟨half, ρinv, hh, hp⟩ := choose_kernel_parameters μ ρ
    (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero hchar)) (fun k hk => isUnit_iff_ne_zero.mpr (hμ k hk)) hρ
  obtain ⟨choices⟩ := packed_kernel_choices_exist
  let kernel : PackedKernelData model := {
    choices := choices
    beta := 3
    beta_pos := by decide
    formula := formula
    parameter := μ
    half := half
    root := ρ
    rootInv := ρinv
  }
  obtain ⟨π, hπ⟩ := field_retraction F K
  let direct : PackedOneRootData model := {
    kernel := kernel
    unit := unit
    projectionZero := fun _ => 0
    projectionOne := fun _ => 0
  }
  have hsmall : ∀ n : ℕ, 1 ≤ n → n ≤ 2 → HasBilinearRankAtMost (R := F) (multiply μ n)
      (((9 * (n : ℤ) - 15) * (2 : ℤ) ^ (n - 1) + 10).toNat) := fun n hn h2 =>
    packed_one_multiplication_quadratic_rank model direct rfl hh hp n hn (fun h3 => absurd h3 (by omega))
  constructor
  · let data : PackedRootData model := { kernel := kernel, unit := unit, projection := π, projection_one := hπ }
    intro n hn
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · obtain rfl : n = 1 := by omega
      have h := hsmall 1 le_rfl (by norm_num)
      have e : ((9 * ((1 : ℕ) : ℤ) - 15) * (2 : ℤ) ^ (1 - 1) + 10).toNat =
          ((9 * ((1 : ℕ) : ℤ) - 21) * (2 : ℤ) ^ 1 + 28).toNat := by norm_num
      rwa [e] at h
    · exact packed_multiplication_quadratic_rank model data rfl hh hp n hge
  · intro n hn
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · exact hsmall n hn (by omega)
    · have hhalf : (1 / 2 : F) * 2 = 1 := by
        have := Ring.two_ne_zero hchar
        field_simp
      have hC := quadratic_root_ranks F K ε θ hε hθ hdeg μ hchar hμ ⟨ρ, hρ⟩ n (by omega)
      have h := full_multiplication_rank_step μ (1 / 2) hhalf n hn _ hC
      refine Arithmetic.Proofs.bilinear_rank_monotone _ _ _ (le_of_eq ?_) h
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 3 := ⟨n - 3, by omega⟩
      have hP : 2 ≤ 3 * 2 ^ (j + 3) := by have := Nat.one_le_two_pow (n := j + 3); omega
      have e₁ : (9 * ((j + 3 : ℕ) : ℤ) - 21) * 2 ^ (j + 3 - 1) + 12 =
          (((9 * j + 6) * 2 ^ (j + 2) + 12 : ℕ) : ℤ) := by
        rw [show j + 3 - 1 = j + 2 by omega]
        push_cast
        ring
      have e₂ : (9 * ((j + 3 : ℕ) : ℤ) - 15) * 2 ^ (j + 3 - 1) + 10 =
          ((((9 * j + 6) * 2 ^ (j + 2) + 12) + (3 * 2 ^ (j + 3) - 2) : ℕ) : ℤ) := by
        rw [show j + 3 - 1 = j + 2 by omega]
        push_cast [Nat.cast_sub hP]
        ring
      rw [e₁, e₂, Int.toNat_natCast, Int.toNat_natCast]

theorem quadratic_extension_arithmetic_bounds (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] [Module.Finite F K] : Statements.QuadraticExtensionArithmeticBounds F K := by
  intro ε θ hε hθ hdeg μ hchar hμ ρ hρ
  obtain ⟨model, hdim, ⟨unit⟩, ⟨formula⟩⟩ := quadratic_coefficient_model_exists F K ε θ hε hθ hdeg
  obtain ⟨π, hπ⟩ := field_retraction F K
  obtain ⟨data, _hunit, hβ, _hformula, hpar, _hroot, _hproj, hc, hcounts, _hspace⟩ :=
    sharp_arithmetic_source_evaluation model unit 3 (by decide) formula μ ρ π
      (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero hchar)) (fun k hk => isUnit_iff_ne_zero.mpr (hμ k hk))
      hρ hπ
  refine ⟨model, data, hdim, hβ, hpar, hc, fun n hn => ?_⟩
  have h := hcounts n hn
  rw [hdim] at h
  exact h

theorem real_tower_sharp_ranks : Statements.RealTowerSharpRanks := by
  intro μ hμ
  have hns : ¬IsSquare (-1 : ℝ) := by
    rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
  exact quadratic_extension_sharp_ranks ℝ ℂ (-1) Complex.I hns (by simp) Complex.finrank_real_complex
    μ (by norm_num [ringChar.eq_iff]) hμ
    ⟨fun k => realCoefficientRoot (μ k), fun k _ => real_coefficient_root_square (μ k)⟩

theorem standard_real_sharp_rank : Statements.StandardRealSharpRank := by
  intro n hn
  exact (real_tower_sharp_ranks (fun _ => (-1 : ℝ)) (fun _ _ => by norm_num)).2 n hn

theorem finite_field_tower_sharp_ranks (F : Type u) [Field F] [Finite F] :
    Statements.FiniteFieldTowerSharpRanks F := by
  intro hchar μ hμ
  let : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let K := FiniteField.Extension F (ringChar F) 2
  have hdeg : Module.finrank F K = 2 := FiniteField.finrank_extension F (ringChar F) 2
  obtain ⟨ε, hε⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨θ, hθ⟩ := finite_quadratic_squares F K hchar hdeg ε
  have hroot (k : ℕ) : ∃ r : K, r * r = algebraMap F K (μ k) := by
    obtain ⟨r, hr⟩ := finite_quadratic_squares F K hchar hdeg (μ k)
    exact ⟨r, hr.symm⟩
  choose ρ hρ using hroot
  exact quadratic_extension_sharp_ranks F K ε θ hε hθ.symm hdeg μ hchar hμ ⟨ρ, fun k _ => hρ k⟩

theorem standard_finite_field_sharp_rank (F : Type u) [Field F] [Finite F] :
    Statements.StandardFiniteFieldSharpRank F := by
  intro hchar n hn
  exact (finite_field_tower_sharp_ranks F hchar (fun _ => (-1 : F))
    (fun _ _ => neg_ne_zero.mpr one_ne_zero)).2 n hn

end MachineProofs.CayleyDickson.Proofs

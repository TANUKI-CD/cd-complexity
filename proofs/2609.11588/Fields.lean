module

public import specs.«2609.11588».Fields
public import proofs.«2609.11588».Main

/-! Proofs of the field specializations specified in
`specs/2609.11588/Fields.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u v

theorem field_retraction (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K] :
    Statements.FieldRetraction F K := by
  exact Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K) ≠ 0)

theorem field_extension_resources (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] [Module.Finite F K] : Statements.FieldExtensionResources F K := by
  intro μ hchar hμ hroots
  obtain ⟨ρ, hρ⟩ := hroots
  obtain ⟨π, hπ⟩ := field_retraction F K
  exact quasilinear_multiplication (R := F) (S := K) μ (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero hchar))
    (fun k hk => isUnit_iff_ne_zero.mpr (hμ k hk)) ⟨ρ, π, hρ, hπ⟩

theorem real_coefficient_root_square : Statements.RealCoefficientRootSquare := by
  intro r
  by_cases hr : 0 ≤ r
  · simp only [realCoefficientRoot, hr, ite_true]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
    rfl
  · simp only [realCoefficientRoot, hr, ite_false]
    change (Complex.I * (Real.sqrt (-r) : ℂ)) * (Complex.I * (Real.sqrt (-r) : ℂ)) = (r : ℂ)
    calc
      _ = (Complex.I * Complex.I) * ((Real.sqrt (-r) : ℂ) * (Real.sqrt (-r) : ℂ)) := by ring
      _ = -1 * ((-r : ℝ) : ℂ) := by
        rw [Complex.I_mul_I, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith : 0 ≤ -r)]
      _ = (r : ℂ) := by simp

theorem real_tower_resources : Statements.RealTowerResources := by
  intro μ hμ
  exact field_extension_resources ℝ ℂ μ (by norm_num [ringChar.eq_iff]) hμ
    ⟨fun k => realCoefficientRoot (μ k), fun k _ => real_coefficient_root_square (μ k)⟩

theorem quadratic_square_exponent : Statements.QuadraticSquareExponent := by
  intro q hq
  have h₁ : q = 2 * (q / 2) + 1 := by omega
  have h₂ : (q + 1) / 2 = q / 2 + 1 := by omega
  have h₃ : q - 1 = 2 * (q / 2) := by omega
  have he : q ^ 2 = 2 * ((q - 1) * ((q + 1) / 2)) + 1 := by
    calc
      q ^ 2 = (2 * (q / 2) + 1) ^ 2 := congrArg (· ^ 2) h₁
      _ = 2 * ((2 * (q / 2)) * (q / 2 + 1)) + 1 := by ring
      _ = _ := by rw [h₃, h₂]
  omega

theorem finite_quadratic_squares (F : Type u) (K : Type v) [Field F] [Field K]
    [Finite F] [Finite K] [Algebra F K] [Module.Finite F K] :
    Statements.FiniteQuadraticSquares F K := by
  intro hchar hdeg a
  classical
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  by_cases ha : a = 0
  · simp [ha]
  · have hK : ringChar K ≠ 2 := by rwa [← Algebra.ringChar_eq F K]
    have hcard : Fintype.card K = Fintype.card F ^ 2 := by rw [Module.card_eq_pow_finrank (K := F), hdeg]
    have haK : algebraMap F K a ≠ 0 := by simpa only [_root_.map_zero] using (algebraMap F K).injective.ne ha
    apply (FiniteField.isSquare_iff hK haK).2
    rw [hcard, quadratic_square_exponent _ (FiniteField.odd_card_of_char_ne_two hchar), pow_mul,
      ← _root_.map_pow, FiniteField.pow_card_sub_one_eq_one a ha, _root_.map_one, one_pow]

theorem finite_field_tower_resources (F : Type u) [Field F] [Finite F] :
    Statements.FiniteFieldTowerResources F := by
  intro hchar μ hμ
  let : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let K := FiniteField.Extension F (ringChar F) 2
  have hdeg : Module.finrank F K = 2 := FiniteField.finrank_extension F (ringChar F) 2
  have hroot (k : ℕ) : ∃ r : K, r * r = algebraMap F K (μ k) := by
    obtain ⟨r, hr⟩ := finite_quadratic_squares F K hchar hdeg (μ k)
    exact ⟨r, hr.symm⟩
  choose ρ hρ using hroot
  exact field_extension_resources F K μ hchar hμ ⟨ρ, fun k _ => hρ k⟩

theorem nonsquare_root_independent (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K] :
    Statements.NonsquareRootIndependent F K := by
  intro a ρ ha hρ
  rw [LinearIndependent.pair_iff' (one_ne_zero : (1 : K) ≠ 0)]
  intro r hr
  have he : algebraMap F K r = ρ := by simpa only [Algebra.smul_def, mul_one] using hr
  have hs : algebraMap F K (r * r) = algebraMap F K a := by rw [_root_.map_mul, he, hρ]
  exact ha ⟨r, (algebraMap F K).injective hs.symm⟩

theorem nonsquare_root_projections (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K] :
    Statements.NonsquareRootProjections F K := by
  intro a ρ ha hρ
  let f := Fintype.linearCombination F (![1, ρ] : Fin 2 → K)
  have hinj : Function.Injective f := (nonsquare_root_independent F K a ρ ha hρ).fintypeLinearCombination_injective
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨(LinearMap.proj 0).comp g, (LinearMap.proj 1).comp g, ?_⟩
  intro r s
  have hcoords := DFunLike.congr_fun hg (![r, s] : Fin 2 → F)
  change g (f (![r, s])) = ![r, s] at hcoords
  have he : f (![r, s]) = algebraMap F K r + ρ * algebraMap F K s := by
    simp [f, Fintype.linearCombination_apply, Fin.sum_univ_succ, Algebra.smul_def, mul_comm]
  rw [he] at hcoords
  exact ⟨congrFun hcoords 0, congrFun hcoords 1⟩

theorem quadratic_three_products {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (ε : R) (ρ : S) : Statements.QuadraticThreeProducts ε ρ := by
  intro hρ a₁ a₂ b₁ b₂
  simp only [_root_.map_mul, _root_.map_add]
  linear_combination (algebraMap R S a₂ * algebraMap R S b₂) * hρ

theorem finite_field_neg_one_square (F : Type u) [Field F] [Finite F] :
    Statements.FiniteFieldNegOneSquare F := by
  intro hchar
  let := Fintype.ofFinite F
  have hodd := FiniteField.odd_card_of_char_ne_two hchar
  have hs : IsSquare (-1 : F) ↔ Fintype.card F % 4 = 1 := by
    rw [FiniteField.isSquare_iff hchar (neg_ne_zero.mpr one_ne_zero),
      neg_one_pow_eq_one_iff_even (Ring.neg_one_ne_one_of_char_ne_two hchar), Nat.even_iff]
    omega
  rw [Nat.card_eq_fintype_card]
  exact ⟨hs, by rw [hs]; omega⟩

end MachineProofs.CayleyDickson.Proofs

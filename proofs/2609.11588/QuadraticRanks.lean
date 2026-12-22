module

public import specs.«2609.11588».QuadraticRanks
public import proofs.«2609.11588».ExtensionRankSteps
public import proofs.«2609.11588».ParameterizedBenchmarkRank

/-! Proofs of the field bounds specified in
`specs/2609.11588/QuadraticRanks.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v

theorem quadratic_kernel_product_ranks (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Statements.QuadraticKernelProductRanks F K := by
  intro ν θ hν hθ hdeg μ hchar hμ ρ hρ k hk
  have h2 : (2 : K) ≠ 0 := by
    have h := (map_ne_zero (algebraMap F K)).mpr (Ring.two_ne_zero hchar)
    rwa [map_ofNat] at h
  have hp : KernelParameters (fun j => algebraMap F K (μ j)) (1 / 2 : K) ρ (fun j => (ρ j)⁻¹) := by
    refine ⟨by field_simp, fun j hj => ⟨hρ j hj, ?_⟩⟩
    apply mul_inv_cancel₀
    intro h0
    have h := hρ j hj
    rw [h0, zero_mul] at h
    exact hμ j (by omega) ((algebraMap F K).injective (by simpa using h.symm))
  have hK := kernel_level_two_ranks K _ ρ _ (1 / 2 : K) hp k hk
  have h := bilinear_rank_restrict_scalars (R := F) (S := K) _ _ 3 hK
    (quadratic_extension_product_rank F K ν θ hν hθ hdeg)
  refine bilinear_rank_monotone _ _ _ (le_of_eq ?_) h
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 2 := ⟨k - 2, by omega⟩
  have e₁ : (3 * ((j + 2 : ℕ) : ℤ) - 6) * 2 ^ (j + 2) + 6 = ((3 * j * 2 ^ (j + 2) + 6 : ℕ) : ℤ) := by
    push_cast
    ring
  have e₂ : (9 * ((j + 2 : ℕ) : ℤ) - 18) * 2 ^ (j + 2) + 18 =
      (((3 * j * 2 ^ (j + 2) + 6) * 3 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [e₁, e₂, Int.toNat_natCast, Int.toNat_natCast]

theorem quadratic_root_ranks (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Statements.QuadraticRootRanks F K := by
  intro ν θ hν hθ hdeg μ hchar hμ hroots n hn
  obtain ⟨ρ, hρ⟩ := hroots
  have hhalf : (1 / 2 : F) * 2 = 1 := by
    have := Ring.two_ne_zero hchar
    field_simp
  have hhalfK : algebraMap F K (1 / 2) = (1 / 2 : K) := by
    rw [map_div₀, map_one, map_ofNat]
  have hK := quadratic_kernel_product_ranks F K ν θ hν hθ hdeg μ hchar hμ ρ hρ
  have step : ∀ (j m c b : ℕ), 2 ≤ j →
      HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex j → K =>
        alternating (fun i => algebraMap F K (μ i)) (1 / 2) j (insertNonunit j x) (insertNonunit j y)) m →
      HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex j → F =>
        alternating μ (1 / 2) j (insertNonunit j x) (insertNonunit j y)) c →
      6 * (2 ^ j - 1) + m ≤ b → 6 * (2 ^ j - 1) + (c + c) ≤ b →
      HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex (j + 1) → F =>
        alternating μ (1 / 2) (j + 1) (insertNonunit (j + 1) x) (insertNonunit (j + 1) y)) b := by
    intro j m c b hj hm hc hbm hbc
    by_cases hsq : IsSquare (μ (j + 1))
    · obtain ⟨r, hr'⟩ := hsq
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hμ (j + 1) (by omega) (by simpa using hr')
      exact bilinear_rank_monotone _ _ _ hbc (general_two_call_rank_step F μ (1 / 2) j hhalf
        (by omega) r r⁻¹ _ hr'.symm (mul_inv_cancel₀ hr0) hc)
    · obtain ⟨π₀, π₁, hproj⟩ := nonsquare_root_projections F K (μ (j + 1)) (ρ (j + 1)) hsq
        (hρ (j + 1) (by omega))
      rw [← hhalfK] at hm
      exact bilinear_rank_monotone _ _ _ hbm (general_one_call_rank_step μ (1 / 2) j hhalf
        (by omega) (ρ (j + 1)) π₀ π₁ _ (hρ (j + 1) (by omega)) (fun a b => (hproj a b).1)
        (fun a b => (hproj a b).2) hm)
  have hM : ∀ j : ℕ, HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex (j + 2) → K =>
      alternating (fun i => algebraMap F K (μ i)) (1 / 2) (j + 2) (insertNonunit (j + 2) x)
        (insertNonunit (j + 2) y)) (9 * j * 2 ^ (j + 2) + 18) := by
    intro j
    have h := hK (j + 2) (by omega)
    have e : ((9 * ((j + 2 : ℕ) : ℤ) - 18) * 2 ^ (j + 2) + 18).toNat = 9 * j * 2 ^ (j + 2) + 18 := by
      have : (9 * ((j + 2 : ℕ) : ℤ) - 18) * 2 ^ (j + 2) + 18 = ((9 * j * 2 ^ (j + 2) + 18 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [this, Int.toNat_natCast]
    rwa [e] at h
  have hC2 := level_two_alternating_rank F μ (1 / 2) hhalf
  have key : ∀ j : ℕ, HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex (j + 3) → F =>
      alternating μ (1 / 2) (j + 3) (insertNonunit (j + 3) x) (insertNonunit (j + 3) y))
      ((9 * j + 6) * 2 ^ (j + 2) + 12) := by
    intro j
    induction j with
    | zero => exact step 2 18 6 36 le_rfl (hM 0) hC2 (by norm_num) (by norm_num)
    | succ j ih =>
      rw [show j + 1 + 3 = j + 3 + 1 by omega]
      have hP : 1 ≤ 2 ^ (j + 3) := Nat.one_le_two_pow
      refine step (j + 3) _ _ _ (by omega) (hM (j + 1)) ih ?_ ?_
      · apply le_of_eq
        rw [show j + 1 + 2 = j + 3 by omega]
        zify [hP]
        ring
      · rw [show j + 1 + 2 = j + 3 by omega]
        zify [hP]
        have h1 : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        rw [show (2 : ℤ) ^ (j + 3) = 8 * 2 ^ j by ring, show (2 : ℤ) ^ (j + 2) = 4 * 2 ^ j by ring]
        nlinarith
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · obtain rfl : n = 2 := by omega
    have e2 : ((9 * ((2 : ℕ) : ℤ) - 21) * (2 : ℤ) ^ (2 - 1) + 12).toNat = 6 := by norm_num
    rw [e2]
    exact hC2
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 3 := ⟨n - 3, by omega⟩
    have e : ((9 * ((j + 3 : ℕ) : ℤ) - 21) * 2 ^ (j + 3 - 1) + 12).toNat = (9 * j + 6) * 2 ^ (j + 2) + 12 := by
      have : (9 * ((j + 3 : ℕ) : ℤ) - 21) * 2 ^ (j + 3 - 1) + 12 =
          (((9 * j + 6) * 2 ^ (j + 2) + 12 : ℕ) : ℤ) := by
        rw [show j + 3 - 1 = j + 2 by omega]
        push_cast
        ring
      rw [this, Int.toNat_natCast]
    rw [e]
    exact key j

theorem square_parameter_root_ranks (F : Type u) [Field F] :
    Statements.SquareParameterRootRanks F := by
  intro μ hchar hμ hsq n hn
  have hhalf : (1 / 2 : F) * 2 = 1 := by
    have := Ring.two_ne_zero hchar
    field_simp
  have key : ∀ j : ℕ, HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex (j + 2) → F =>
      alternating μ (1 / 2) (j + 2) (insertNonunit (j + 2) x) (insertNonunit (j + 2) y))
      (3 * j * 2 ^ (j + 2) + 6) := by
    intro j
    induction j with
    | zero => simpa using level_two_alternating_rank F μ (1 / 2) hhalf
    | succ j ih =>
      obtain ⟨r, hr'⟩ := hsq (j + 3) (by omega)
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hμ (j + 3) (by omega) (by simpa using hr')
      have h := general_two_call_rank_step F μ (1 / 2) (j + 2) hhalf (by omega) r r⁻¹ _
        hr'.symm (mul_inv_cancel₀ hr0) ih
      have hP : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
      have he : 6 * (2 ^ (j + 2) - 1) + (3 * j * 2 ^ (j + 2) + 6 + (3 * j * 2 ^ (j + 2) + 6)) =
          3 * (j + 1) * 2 ^ (j + 1 + 2) + 6 := by
        zify [hP]
        ring
      rw [show j + 1 + 2 = j + 2 + 1 by omega] at he ⊢
      rw [← he]
      exact h
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 2 := ⟨n - 2, by omega⟩
  have e : ((3 * ((j + 2 : ℕ) : ℤ) - 6) * 2 ^ (j + 2) + 6).toNat = 3 * j * 2 ^ (j + 2) + 6 := by
    have : (3 * ((j + 2 : ℕ) : ℤ) - 6) * 2 ^ (j + 2) + 6 = ((3 * j * 2 ^ (j + 2) + 6 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [this, Int.toNat_natCast]
  rw [e]
  exact key j

theorem square_parameter_recurrence : Statements.SquareParameterRecurrence := by
  refine ⟨by norm_num, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 3 := ⟨n - 3, by omega⟩
  rw [show j + 3 - 1 = j + 2 by omega]
  push_cast
  ring

theorem square_parameter_ranks (F : Type u) [Field F] : Statements.SquareParameterRanks F := by
  intro μ hchar hμ hsq n hn
  have hhalf : (1 / 2 : F) * 2 = 1 := by
    have := Ring.two_ne_zero hchar
    field_simp
  have hC := square_parameter_root_ranks F μ hchar hμ hsq n hn
  have h := full_multiplication_rank_step μ (1 / 2) hhalf n (by omega) _ hC
  refine bilinear_rank_monotone _ _ _ (le_of_eq ?_) h
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 2 := ⟨n - 2, by omega⟩
  have hP : 2 ≤ 3 * 2 ^ (j + 2) := by have := Nat.one_le_two_pow (n := j + 2); omega
  have e₁ : (3 * ((j + 2 : ℕ) : ℤ) - 6) * 2 ^ (j + 2) + 6 = ((3 * j * 2 ^ (j + 2) + 6 : ℕ) : ℤ) := by
    push_cast
    ring
  have e₂ : (3 * ((j + 2 : ℕ) : ℤ) - 3) * 2 ^ (j + 2) + 4 =
      (((3 * j * 2 ^ (j + 2) + 6) + (3 * 2 ^ (j + 2) - 2) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hP]
    ring
  rw [e₁, e₂, Int.toNat_natCast, Int.toNat_natCast]

theorem real_positive_parameter_ranks : Statements.RealPositiveParameterRanks := by
  intro μ hμ hpos n hn
  refine square_parameter_ranks ℝ μ (by norm_num [ringChar.eq_iff]) hμ (fun k hk => ?_) n hn
  refine ⟨Real.sqrt (μ k), ?_⟩
  exact (Real.mul_self_sqrt (le_of_lt (hpos k hk))).symm

theorem standard_finite_field_square_rank (F : Type u) [Field F] [Finite F] :
    Statements.StandardFiniteFieldSquareRank F := by
  intro hchar
  have hneg := finite_field_neg_one_square F hchar
  refine ⟨⟨fun h => hneg.1.mp (h 3 le_rfl), fun h k _ => hneg.1.mpr h⟩, fun hq n hn => ?_⟩
  exact square_parameter_ranks F (fun _ => (-1 : F)) hchar (fun _ _ => neg_ne_zero.mpr one_ne_zero)
    (fun _ _ => hneg.1.mpr hq) n hn

theorem octonion_leaf_theorem (K : Type v) [Field K] : Statements.OctonionLeafTheorem K := by
  intro hchar ι hι X Y hX hY
  have hhalf : (1 / 2 : K) * 2 = 1 := by
    have := Ring.two_ne_zero hchar
    field_simp
  have hX' : octonionInsert (octonionRead X) = X :=
    octonion_read_insert X ((imaginary_iff (1 / 2 : K) hhalf 3 X).mp hX)
  have hY' : octonionInsert (octonionRead Y) = Y :=
    octonion_read_insert Y ((imaginary_iff (1 / 2 : K) hhalf 3 Y).mp hY)
  have h := octonion_leaf_correct ι (1 / 2) hι hhalf (octonionRead X) (octonionRead Y)
  rw [hX', hY'] at h
  exact h

theorem base_case_transport (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K] :
    Statements.BaseCaseTransport F K := by
  intro μ τ hτ k hk
  let τinv : ℕ → K := fun j => (τ j)⁻¹
  have hinv : ∀ j : ℕ, 1 ≤ j → j ≤ k → τ j * τinv j = 1 :=
    fun j hj hjk => mul_inv_cancel₀ (hτ j hj (by omega)).1
  have hparam : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (fun _ => (-1 : K)) j * (τ j * τ j) = (fun j => algebraMap F K (μ j)) j := by
    intro j hj hjk
    simp only [(hτ j hj (by omega)).2]
    ring
  obtain ⟨e, he, hes, hconj, hmul⟩ := rescale_tower_equivalence τ τinv
    (fun j => algebraMap F K (μ j)) (fun _ => (-1 : K)) k hinv hparam
  have hdiag : ∀ (σ : ℕ → K) (m : ℕ) (x : Coordinates K m) (i : Fin m → Bool),
      rescaleTower σ m x i = rescaleTower σ m (fun _ => 1) i * x i := by
    intro σ m
    induction m with
    | zero => intro x i; simp [rescaleTower]
    | succ m ih =>
      intro x i
      have hi : Fin.cons (i 0) (Fin.tail i) = i := Fin.cons_self_tail i
      cases h0 : i 0
      · rw [h0] at hi
        simp only [rescaleTower, pair, h0, Bool.false_eq_true, ite_false]
        rw [ih (left x)]
        simp only [left, hi]
        rfl
      · rw [h0] at hi
        simp only [rescaleTower, pair, h0, ite_true, Pi.smul_apply, smul_eq_mul]
        rw [ih (right x)]
        simp only [right, hi]
        change σ (m + 1) * (rescaleTower σ m (fun _ => 1) (Fin.tail i) * x i) =
          σ (m + 1) * rescaleTower σ m (fun _ => 1) (Fin.tail i) * x i
        ring
  refine ⟨e, he, ?_, fun x y => hmul x y, hconj, ⟨rescaleTower τ k (fun _ => 1),
    rescaleTower τinv k (fun _ => 1), fun x i => by rw [he, hdiag], fun x i => by rw [hes, hdiag]⟩, ?_⟩
  · rw [he]
    exact rescale_tower_scalar τ k 1
  · intro x
    constructor
    · intro hx
      rw [he]
      exact rescale_tower_imaginary τ k x hx
    · intro hx
      have h := rescale_tower_imaginary τinv k (e x) hx
      rwa [← hes, e.symm_apply_apply] at h

theorem quadratic_leaf_kernel_ranks (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Statements.QuadraticLeafKernelRanks F K := by
  intro ν θ hν hθ hdeg μ hchar hμ ι τ ρ hι hτ hρ k hk
  have h2 : (2 : K) ≠ 0 := by
    have h := (map_ne_zero (algebraMap F K)).mpr (Ring.two_ne_zero hchar)
    rwa [map_ofNat] at h
  have hhalf : (1 / 2 : K) * 2 = 1 := by field_simp
  have hμK (j : ℕ) (hj : 1 ≤ j) : algebraMap F K (μ j) ≠ 0 :=
    fun h => hμ j hj ((algebraMap F K).injective (by simpa using h))
  have hp : KernelParameters (fun j => algebraMap F K (μ j)) (1 / 2 : K) ρ (fun j => (ρ j)⁻¹) := by
    refine ⟨hhalf, fun j hj => ⟨hρ j hj, mul_inv_cancel₀ ?_⟩⟩
    intro h0
    have h := hρ j hj
    rw [h0, zero_mul] at h
    exact hμK j (by omega) h.symm
  have hτ0 (j : ℕ) (hj : 1 ≤ j) (hj3 : j ≤ 3) : τ j ≠ 0 := by
    intro h0
    have h := hτ j hj hj3
    rw [h0, zero_mul] at h
    exact hμK j hj (neg_eq_zero.mp h.symm)
  have hstd := octonion_leaf_coefficient_rank K ι (1 / 2) hι hhalf
  have h3 := general_alternating_rank_transport (K := K) K τ (fun j => (τ j)⁻¹)
    (fun j => algebraMap F K (μ j)) (fun _ => (-1 : K)) (1 / 2) 3 24 hhalf
    (fun j hj hj3 => mul_inv_cancel₀ (hτ0 j hj hj3))
    (fun j hj hj3 => by simp only [hτ j hj hj3]; ring) hstd
  have hK := kernel_level_three_ranks K _ ρ _ (1 / 2 : K) 24 hp h3 k hk
  have h := bilinear_rank_restrict_scalars (R := F) (S := K) _ _ 3 hK
    (quadratic_extension_product_rank F K ν θ hν hθ hdeg)
  refine bilinear_rank_monotone _ _ _ (le_of_eq ?_) h
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 3 := ⟨k - 3, by omega⟩
  have e₁ : (((24 : ℕ) : ℤ) + 24 * ((j + 3 : ℕ) : ℤ) - 78) * 2 ^ (j + 3 - 3) + 6 =
      (((18 + 24 * j) * 2 ^ j + 6 : ℕ) : ℤ) := by
    rw [show j + 3 - 3 = j by omega]
    push_cast
    ring
  have e₂ : (36 * ((j + 3 : ℕ) : ℤ) - 81) * 2 ^ (j + 3 - 2) + 18 =
      ((((18 + 24 * j) * 2 ^ j + 6) * 3 : ℕ) : ℤ) := by
    rw [show j + 3 - 2 = j + 1 by omega]
    push_cast
    ring
  rw [e₁, e₂, Int.toNat_natCast, Int.toNat_natCast]

theorem quadratic_leaf_root_ranks (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Statements.QuadraticLeafRootRanks F K := by
  intro ν θ hν hθ hdeg μ hchar hμ ι τ ρ hι hτ hρ
  have hhalf : (1 / 2 : F) * 2 = 1 := by
    have := Ring.two_ne_zero hchar
    field_simp
  have hhalfK : algebraMap F K (1 / 2) = (1 / 2 : K) := by
    rw [map_div₀, map_one, map_ofNat]
  have hM2 := quadratic_kernel_product_ranks F K ν θ hν hθ hdeg μ hchar hμ ρ hρ
  have hM3 := quadratic_leaf_kernel_ranks F K ν θ hν hθ hdeg μ hchar hμ ι τ ρ hι hτ hρ
  have hC := quadratic_root_ranks F K ν θ hν hθ hdeg μ hchar hμ ⟨ρ, hρ⟩
  -- one step at level `j+1 ≥ 3`, with a kernel budget `m` and a lower base-ring budget `c`
  have step : ∀ (j m c b : ℕ), 2 ≤ j →
      HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex j → K =>
        alternating (fun i => algebraMap F K (μ i)) (1 / 2) j (insertNonunit j x) (insertNonunit j y)) m →
      HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex j → F =>
        alternating μ (1 / 2) j (insertNonunit j x) (insertNonunit j y)) c →
      6 * (2 ^ j - 1) + m ≤ b → 6 * (2 ^ j - 1) + (c + c) ≤ b →
      HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex (j + 1) → F =>
        alternating μ (1 / 2) (j + 1) (insertNonunit (j + 1) x) (insertNonunit (j + 1) y)) b := by
    intro j m c b hj hm hc hbm hbc
    by_cases hsq : IsSquare (μ (j + 1))
    · obtain ⟨r, hr'⟩ := hsq
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hμ (j + 1) (by omega) (by simpa using hr')
      exact bilinear_rank_monotone _ _ _ hbc (general_two_call_rank_step F μ (1 / 2) j hhalf
        (by omega) r r⁻¹ _ hr'.symm (mul_inv_cancel₀ hr0) hc)
    · obtain ⟨π₀, π₁, hproj⟩ := nonsquare_root_projections F K (μ (j + 1)) (ρ (j + 1)) hsq
        (hρ (j + 1) (by omega))
      rw [← hhalfK] at hm
      exact bilinear_rank_monotone _ _ _ hbm (general_one_call_rank_step μ (1 / 2) j hhalf
        (by omega) (ρ (j + 1)) π₀ π₁ _ (hρ (j + 1) (by omega)) (fun a b => (hproj a b).1)
        (fun a b => (hproj a b).2) hm)
  have hM2' : HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex 2 → K =>
      alternating (fun i => algebraMap F K (μ i)) (1 / 2) 2 (insertNonunit 2 x) (insertNonunit 2 y)) 18 := by
    have h := hM2 2 le_rfl
    have e : ((9 * ((2 : ℕ) : ℤ) - 18) * (2 : ℤ) ^ 2 + 18).toNat = 18 := by norm_num
    rwa [e] at h
  have hC2 := level_two_alternating_rank F μ (1 / 2) hhalf
  have h3 : HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex 3 → F =>
      alternating μ (1 / 2) 3 (insertNonunit 3 x) (insertNonunit 3 y)) 36 :=
    step 2 18 6 36 le_rfl hM2' hC2 (by norm_num) (by norm_num)
  have hM3' : HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex 3 → K =>
      alternating (fun i => algebraMap F K (μ i)) (1 / 2) 3 (insertNonunit 3 x) (insertNonunit 3 y)) 72 := by
    have h := hM3 3 le_rfl
    have e : ((36 * ((3 : ℕ) : ℤ) - 81) * (2 : ℤ) ^ (3 - 2) + 18).toNat = 72 := by norm_num
    rwa [e] at h
  have h4 : HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex 4 → F =>
      alternating μ (1 / 2) 4 (insertNonunit 4 x) (insertNonunit 4 y)) 114 :=
    step 3 72 36 114 (by norm_num) hM3' h3 (by norm_num) (by norm_num)
  refine ⟨h3, ?_⟩
  have key : ∀ j : ℕ, HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex (j + 4) → F =>
      alternating μ (1 / 2) (j + 4) (insertNonunit (j + 4) x) (insertNonunit (j + 4) y))
      ((36 * j + 51) * 2 ^ (j + 1) + 12) := by
    intro j
    induction j with
    | zero => exact h4
    | succ j ih =>
      have hm := hM3 (j + 4) (by omega)
      have em : ((36 * ((j + 4 : ℕ) : ℤ) - 81) * 2 ^ (j + 4 - 2) + 18).toNat =
          (36 * j + 63) * 2 ^ (j + 2) + 18 := by
        have : (36 * ((j + 4 : ℕ) : ℤ) - 81) * 2 ^ (j + 4 - 2) + 18 =
            (((36 * j + 63) * 2 ^ (j + 2) + 18 : ℕ) : ℤ) := by
          rw [show j + 4 - 2 = j + 2 by omega]
          push_cast
          ring
        rw [this, Int.toNat_natCast]
      rw [em] at hm
      have hP : 1 ≤ 2 ^ (j + 4) := Nat.one_le_two_pow
      rw [show j + 1 + 4 = j + 4 + 1 by omega]
      refine step (j + 4) _ _ _ (by omega) hm ih ?_ ?_
      · apply le_of_eq
        zify [hP]
        ring
      · zify [hP]
        have h1 : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        rw [show (2 : ℤ) ^ (j + 4) = 16 * 2 ^ j by ring, show (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j by ring,
          show (2 : ℤ) ^ (j + 1 + 1) = 4 * 2 ^ j by ring]
        nlinarith
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 4 := ⟨n - 4, by omega⟩
  have e : ((36 * ((j + 4 : ℕ) : ℤ) - 93) * 2 ^ (j + 4 - 3) + 12).toNat =
      (36 * j + 51) * 2 ^ (j + 1) + 12 := by
    have : (36 * ((j + 4 : ℕ) : ℤ) - 93) * 2 ^ (j + 4 - 3) + 12 =
        (((36 * j + 51) * 2 ^ (j + 1) + 12 : ℕ) : ℤ) := by
      rw [show j + 4 - 3 = j + 1 by omega]
      push_cast
      ring
    rw [this, Int.toNat_natCast]
  rw [e]
  exact key j

theorem leaf_improved_bilinear_bound (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Statements.LeafImprovedBilinearBound F K := by
  intro ν θ hν hθ hdeg μ hchar hμ ι τ ρ hι hτ hρ n hn
  have hhalf : (1 / 2 : F) * 2 = 1 := by
    have := Ring.two_ne_zero hchar
    field_simp
  have hC := (quadratic_leaf_root_ranks F K ν θ hν hθ hdeg μ hchar hμ ι τ ρ hι hτ hρ).2 n hn
  have h := full_multiplication_rank_step μ (1 / 2) hhalf n (by omega) _ hC
  refine bilinear_rank_monotone _ _ _ (le_of_eq ?_) h
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 4 := ⟨n - 4, by omega⟩
  have hP : 2 ≤ 3 * 2 ^ (j + 4) := by have := Nat.one_le_two_pow (n := j + 4); omega
  have e₁ : (36 * ((j + 4 : ℕ) : ℤ) - 93) * 2 ^ (j + 4 - 3) + 12 =
      (((36 * j + 51) * 2 ^ (j + 1) + 12 : ℕ) : ℤ) := by
    rw [show j + 4 - 3 = j + 1 by omega]
    push_cast
    ring
  have e₂ : (36 * ((j + 4 : ℕ) : ℤ) - 69) * 2 ^ (j + 4 - 3) + 10 =
      ((((36 * j + 51) * 2 ^ (j + 1) + 12) + (3 * 2 ^ (j + 4) - 2) : ℕ) : ℤ) := by
    rw [show j + 4 - 3 = j + 1 by omega]
    push_cast [Nat.cast_sub hP]
    ring
  rw [e₁, e₂, Int.toNat_natCast, Int.toNat_natCast]

theorem real_leaf_hypotheses : Statements.RealLeafHypotheses := by
  intro μ hμ
  refine ⟨-1, Complex.I, Complex.I, fun k => realCoefficientRoot (-μ k),
    fun k => realCoefficientRoot (μ k), ?_, by simp, Complex.finrank_real_complex,
    Complex.I_mul_I, fun k _ _ => ?_, fun k _ => real_coefficient_root_square (μ k)⟩
  · rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
  · have h := real_coefficient_root_square (-μ k)
    simpa using h

theorem finite_field_leaf_hypotheses (F : Type u) [Field F] [Finite F] :
    Statements.FiniteFieldLeafHypotheses F := by
  intro hchar
  let : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let K := FiniteField.Extension F (ringChar F) 2
  have hdeg : Module.finrank F K = 2 := FiniteField.finrank_extension F (ringChar F) 2
  have hcard : Nat.card K = Nat.card F ^ 2 := by
    rw [← hdeg]
    exact Module.natCard_eq_pow_finrank
  refine ⟨K, inferInstance, inferInstance, inferInstance, hcard, hdeg, fun μ => ?_⟩
  obtain ⟨ν, hν⟩ := FiniteField.exists_nonsquare hchar
  have hroot (a : F) : ∃ r : K, r * r = algebraMap F K a := by
    obtain ⟨r, hr⟩ := finite_quadratic_squares F K hchar hdeg a
    exact ⟨r, hr.symm⟩
  obtain ⟨θ, hθ⟩ := hroot ν
  obtain ⟨ι, hι⟩ := hroot (-1)
  choose τ hτ using fun k => hroot (-μ k)
  choose ρ hρ using fun k => hroot (μ k)
  refine ⟨ν, θ, ι, τ, ρ, hν, hθ, by simpa using hι, fun k _ _ => by simpa using hτ k,
    fun k _ => hρ k⟩

theorem finite_field_leaf_improved_ranks (F : Type u) [Field F] [Finite F] :
    Statements.FiniteFieldLeafImprovedRanks F := by
  intro hchar μ hμ n hn
  obtain ⟨K, _, _, _, _, hdeg, hK⟩ := finite_field_leaf_hypotheses F hchar
  obtain ⟨ν, θ, ι, τ, ρ, hν, hθ, hι, hτ, hρ⟩ := hK μ
  exact leaf_improved_bilinear_bound F K ν θ hν hθ hdeg μ hchar hμ ι τ ρ hι hτ hρ n hn

theorem leaf_rank_remark : Statements.LeafRankRemark := by
  refine ⟨fun n hn => ?_, by norm_num, by norm_num, fun n hn => ?_, by norm_num, by norm_num,
    by norm_num⟩
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 4 := ⟨n - 4, by omega⟩
    rw [show j + 4 - 3 = j + 1 by omega, show j + 4 - 1 = j + 3 by omega]
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 4 := ⟨n - 4, by omega⟩
    rw [show j + 4 - 4 = j by omega, show j + 4 - 3 = j + 1 by omega]
    ring

end MachineProofs.CayleyDickson.Proofs

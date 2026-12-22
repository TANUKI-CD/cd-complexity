module

public import specs.«2609.11588».ExtensionRankSteps
public import proofs.«2609.11588».RealRankSteps
public import proofs.«2609.11588».ParameterizedOctonion

/-! Proofs of the rank steps specified in
`specs/2609.11588/ExtensionRankSteps.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v w
variable {F : Type u} {K : Type v} [CommRing F] [CommRing K] [Algebra F K]

theorem rank_extension_child_decode : Statements.RankExtensionChildDecode (F := F) (K := K) := by
  intro layout n ρ x
  change insertNonunit n ((fun i => algebraMap F K (rankUpperPart layout n x i)) +
    ρ • (fun i => algebraMap F K (rankLowerPart layout n x i))) = _
  rw [(insertNonunit (R := K) n).map_add, (insertNonunit (R := K) n).map_smul,
    ← map_insert_nonunit, ← map_insert_nonunit, (rank_split_halves layout n x).1,
    (rank_split_halves layout n x).2]

theorem rank_extension_output_decode : Statements.RankExtensionOutputDecode (F := F) (K := K) := by
  intro n π₀ π₁ z
  funext i
  cases hi : i 0 <;> simp [rankExtensionOutput, pair, hi, projectCoefficients]

theorem general_two_call_rank_step (R : Type w) [CommRing R] :
    Statements.GeneralTwoCallRankStep R := by
  intro μ half n hhalf hn ρ ρinv r hρ hinv hr
  obtain ⟨layout⟩ := packed_tower_layout_exists
  let f := fun x y : NonunitIndex n → R => alternating μ half n (insertNonunit n x) (insertNonunit n y)
  let outPlus := rankRealOutput n half (-(half * ρinv))
  let outMinus := rankRealOutput n half (half * ρinv)
  let g := fun x y : NonunitIndex (n + 1) → R =>
    outPlus (f (rankRealChild layout n ρ x) (rankRealChild layout n ρ y)) +
      outMinus (f (rankRealChild layout n (-ρ) x) (rankRealChild layout n (-ρ) y))
  have hp := bilinear_rank_linear_composition f r hr (rankRealChild layout n ρ)
    (rankRealChild layout n ρ) outPlus
  have hm := bilinear_rank_linear_composition f r hr (rankRealChild layout n (-ρ))
    (rankRealChild layout n (-ρ)) outMinus
  have hg : HasBilinearRankAtMost (R := R) g (r + r) := bilinear_rank_addition _ _ r r hp hm
  have h := bilinear_rank_addition _ g (6 * (2 ^ n - 1)) (r + r) (nonrecursive_imaginary_rank μ n hn) hg
  have he : (fun x y : NonunitIndex (n + 1) → R =>
      alternating μ half (n + 1) (insertNonunit (n + 1) x) (insertNonunit (n + 1) y)) =
      fun x y => nonrecursive μ n (insertNonunit (n + 1) x) (insertNonunit (n + 1) y) + g x y := by
    funext x y
    have hc := recombine_correct μ half hhalf n ρ ρinv
      (insertNonunit (n + 1) x) (insertNonunit (n + 1) y) hρ hinv
      (insert_nonunit_is_imaginary (n + 1) x) (insert_nonunit_is_imaginary (n + 1) y)
    dsimp only [recombine, twoCalls] at hc
    rw [rank_two_call_output_sum, ← rank_real_child_decode layout n ρ x,
      ← rank_real_child_decode layout n ρ y, ← rank_real_child_decode layout n (-ρ) x,
      ← rank_real_child_decode layout n (-ρ) y] at hc
    exact hc.symm
  rw [he]
  exact h

theorem general_one_call_rank_step : Statements.GeneralOneCallRankStep (F := F) (K := K) := by
  intro μ half n hhalf hn ρ π₀ π₁ r hρ hπ₀ hπ₁ hr
  obtain ⟨layout⟩ := packed_tower_layout_exists
  let f := fun x y : NonunitIndex n → K =>
    alternating (fun k => algebraMap F K (μ k)) (algebraMap F K half) n
      (insertNonunit n x) (insertNonunit n y)
  let g := fun x y : NonunitIndex (n + 1) → F =>
    rankExtensionOutput n π₀ π₁ (f (rankExtensionChild layout n ρ x) (rankExtensionChild layout n ρ y))
  have hg : HasBilinearRankAtMost (R := F) g r :=
    bilinear_rank_linear_composition f r hr (rankExtensionChild layout n ρ)
      (rankExtensionChild layout n ρ) (rankExtensionOutput n π₀ π₁)
  have h := bilinear_rank_addition _ g (6 * (2 ^ n - 1)) r (nonrecursive_imaginary_rank μ n hn) hg
  have he : (fun x y : NonunitIndex (n + 1) → F =>
      alternating μ half (n + 1) (insertNonunit (n + 1) x) (insertNonunit (n + 1) y)) =
      fun x y => nonrecursive μ n (insertNonunit (n + 1) x) (insertNonunit (n + 1) y) + g x y := by
    funext x y
    dsimp only [g, f]
    rw [rank_extension_output_decode, rank_extension_child_decode, rank_extension_child_decode]
    let X := insertNonunit (n + 1) x
    let Y := insertNonunit (n + 1) y
    have hx : IsImaginary X := insert_nonunit_is_imaginary (n + 1) x
    have hy : IsImaginary Y := insert_nonunit_is_imaginary (n + 1) y
    have hone := one_call_root (S := K) μ half hhalf n ρ π₀ π₁ hρ hπ₀ hπ₁
      (left X) (left Y) (imaginaryPart (right X)) (imaginaryPart (right Y))
      (realPart (right X)) (realPart (right Y)) (imaginary_left n X hx) (imaginary_left n Y hy)
      (imaginary_part_is_imaginary n (right X)) (imaginary_part_is_imaginary n (right Y))
    dsimp only at hone
    rw [← scalar_imaginary_split n (right X), ← scalar_imaginary_split n (right Y),
      pair_halves, pair_halves] at hone
    rw [show alternating μ half (n + 1) (insertNonunit (n + 1) x) (insertNonunit (n + 1) y) = _
      from hone]
    apply halves_ext n <;> simp [nonrecursive] <;> abel
  rw [he]
  exact h

theorem general_alternating_rank_transport (R : Type w) [CommRing R] [Algebra R K] :
    Statements.GeneralAlternatingRankTransport (K := K) R := by
  intro τ τinv μ ν half n r hhalf hinv hparam hr
  obtain ⟨e, he, _, _, _⟩ := rescale_tower_equivalence τ τinv μ ν n hinv hparam
  let P : (NonunitIndex n → K) →ₗ[K] (NonunitIndex n → K) :=
    (restrictNonunit n).comp (e.toLinearMap.comp (insertNonunit n))
  have hP (x : NonunitIndex n → K) : insertNonunit n (P x) = e (insertNonunit n x) := by
    apply imaginary_insert_restrict half hhalf n
    change IsImaginary (e (insertNonunit n x))
    rw [he]
    exact rescale_tower_imaginary τ n _ (insert_nonunit_is_imaginary n x)
  have h := bilinear_rank_linear_composition (R := R)
    (fun x y : NonunitIndex n → K => alternating ν half n (insertNonunit n x) (insertNonunit n y)) r hr
    (P.restrictScalars R) (P.restrictScalars R) (e.symm.toLinearMap.restrictScalars R)
  have hf : (fun x y : NonunitIndex n → K =>
      alternating μ half n (insertNonunit n x) (insertNonunit n y)) =
      fun x y => (e.symm.toLinearMap.restrictScalars R)
        (alternating ν half n (insertNonunit n (P x)) (insertNonunit n (P y))) := by
    funext x y
    apply e.injective
    change e (alternating μ half n (insertNonunit n x) (insertNonunit n y)) =
      e (e.symm (alternating ν half n (insertNonunit n (P x)) (insertNonunit n (P y))))
    rw [e.apply_symm_apply, hP, hP]
    simp only [he]
    exact rescale_tower_alternating τ μ ν half n hparam _ _
  rw [hf]
  exact h

theorem quadratic_extension_product_rank (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Statements.QuadraticExtensionProductRank F K := by
  intro ν θ hν hθ hdeg
  have hv : LinearIndependent F (![1, θ] : Fin 2 → K) := nonsquare_root_independent F K ν θ hν hθ
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have hs : Submodule.span F (Set.range (![1, θ] : Fin 2 → K)) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank (by simpa only [Fintype.card_fin] using hdeg.symm)
  let b : Module.Basis (Fin 2) F K := Module.Basis.mk hv hs.ge
  let c₀ : K →ₗ[F] F := b.coord 0
  let c₁ : K →ₗ[F] F := b.coord 1
  have hrepr (a : K) : a = algebraMap F K (c₀ a) + algebraMap F K (c₁ a) * θ := by
    conv_lhs => rw [← b.sum_repr a]
    simp [Fin.sum_univ_two, c₀, c₁, b, Algebra.smul_def]
  let A : Fin 3 → K →ₗ[F] F := ![c₀, c₁, c₀ + c₁]
  refine ⟨A, A, ![1 - θ, algebraMap F K ν - θ, θ], ?_⟩
  intro a a'
  have h3 := quadratic_three_products ν θ hθ (c₀ a) (c₁ a) (c₀ a') (c₁ a')
  calc a * a' = (algebraMap F K (c₀ a) + algebraMap F K (c₁ a) * θ) *
        (algebraMap F K (c₀ a') + algebraMap F K (c₁ a') * θ) := by
          rw [← hrepr a, ← hrepr a']
    _ = _ := h3
    _ = _ := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, A, Matrix.cons_val_zero,
        Matrix.cons_val_succ, LinearMap.add_apply, Algebra.smul_def, map_mul]
      ring

theorem level_two_alternating_rank (R : Type w) [CommRing R] :
    Statements.LevelTwoAlternatingRank R := by
  intro μ half hhalf
  have h := nonrecursive_imaginary_rank μ 1 le_rfl
  have he : (fun x y : NonunitIndex 2 → R =>
      alternating μ half 2 (insertNonunit 2 x) (insertNonunit 2 y)) =
      fun x y => nonrecursive μ 1 (insertNonunit 2 x) (insertNonunit 2 y) := by
    funext x y
    exact (base_two_correct μ half hhalf _ _ (insert_nonunit_is_imaginary 2 x)
      (insert_nonunit_is_imaginary 2 y)).symm
  rw [he]
  simpa using h

theorem kernel_level_two_ranks (R : Type w) [CommRing R] : Statements.KernelLevelTwoRanks R := by
  intro μ ρ ρinv half hp k hk
  have key : ∀ j : ℕ, HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex (j + 2) → R =>
      alternating μ half (j + 2) (insertNonunit (j + 2) x) (insertNonunit (j + 2) y))
      (3 * j * 2 ^ (j + 2) + 6) := by
    intro j
    induction j with
    | zero => simpa using level_two_alternating_rank R μ half hp.1
    | succ j ih =>
      have hroot := hp.2 (j + 3) (by omega)
      have h := general_two_call_rank_step R μ half (j + 2) hp.1 (by omega) (ρ (j + 3))
        (ρinv (j + 3)) _ hroot.1 hroot.2 ih
      have hP : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
      have he : 6 * (2 ^ (j + 2) - 1) + (3 * j * 2 ^ (j + 2) + 6 + (3 * j * 2 ^ (j + 2) + 6)) =
          3 * (j + 1) * 2 ^ (j + 1 + 2) + 6 := by
        zify [hP]
        ring
      rw [show j + 1 + 2 = j + 2 + 1 by omega] at he ⊢
      rw [← he]
      exact h
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 2 := ⟨k - 2, by omega⟩
  have e : ((3 * ((j + 2 : ℕ) : ℤ) - 6) * 2 ^ (j + 2) + 6).toNat = 3 * j * 2 ^ (j + 2) + 6 := by
    have : (3 * ((j + 2 : ℕ) : ℤ) - 6) * 2 ^ (j + 2) + 6 = ((3 * j * 2 ^ (j + 2) + 6 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [this, Int.toNat_natCast]
  rw [e]
  exact key j

theorem kernel_level_three_ranks (R : Type w) [CommRing R] : Statements.KernelLevelThreeRanks R := by
  intro μ ρ ρinv half r₃ hp h3 k hk
  have hr₃ : (0 : ℤ) ≤ (r₃ : ℤ) := Nat.cast_nonneg r₃
  have key : ∀ j : ℕ, 0 ≤ ((r₃ : ℤ) + 24 * (j : ℤ) - 6) * 2 ^ j + 6 ∧
      HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex (j + 3) → R =>
        alternating μ half (j + 3) (insertNonunit (j + 3) x) (insertNonunit (j + 3) y))
        ((((r₃ : ℤ) + 24 * (j : ℤ) - 6) * 2 ^ j + 6).toNat) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by norm_num, ?_⟩
      have e : ((((r₃ : ℤ) + 24 * ((0 : ℕ) : ℤ) - 6) * 2 ^ 0 + 6).toNat) = r₃ := by simp
      rw [e]
      exact h3
    | succ j ih =>
      obtain ⟨hE, hr⟩ := ih
      have hroot := hp.2 (j + 4) (by omega)
      have h := general_two_call_rank_step R μ half (j + 3) hp.1 (by omega) (ρ (j + 4))
        (ρinv (j + 4)) _ hroot.1 hroot.2 hr
      have hP : 1 ≤ 2 ^ (j + 3) := Nat.one_le_two_pow
      have hcast : ((6 * (2 ^ (j + 3) - 1) + ((((r₃ : ℤ) + 24 * (j : ℤ) - 6) * 2 ^ j + 6).toNat +
          (((r₃ : ℤ) + 24 * (j : ℤ) - 6) * 2 ^ j + 6).toNat) : ℕ) : ℤ) =
          ((r₃ : ℤ) + 24 * ((j + 1 : ℕ) : ℤ) - 6) * 2 ^ (j + 1) + 6 := by
        push_cast [Nat.cast_sub hP, Int.toNat_of_nonneg hE]
        ring
      refine ⟨by rw [← hcast]; positivity, ?_⟩
      rw [show j + 1 + 3 = j + 3 + 1 by omega, ← hcast, Int.toNat_natCast]
      exact h
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 3 := ⟨k - 3, by omega⟩
  have e : ((r₃ : ℤ) + 24 * ((j + 3 : ℕ) : ℤ) - 78) * 2 ^ (j + 3 - 3) + 6 =
      ((r₃ : ℤ) + 24 * (j : ℤ) - 6) * 2 ^ j + 6 := by
    rw [show j + 3 - 3 = j by omega]
    push_cast
    ring
  rw [e]
  exact (key j).2

theorem octonion_leaf_coefficient_rank (R : Type w) [CommRing R] :
    Statements.OctonionLeafCoefficientRank R := by
  intro ι half hι hhalf
  let E : (Fin 7 → R) →ₗ[R] Coordinates R 3 :=
    { toFun := octonionInsert
      map_add' := fun x y => (octonion_insert_linear 0 x y).1
      map_smul' := fun r x => (octonion_insert_linear r x 0).2 }
  let Q : Coordinates R 3 →ₗ[R] (Fin 7 → R) :=
    { toFun := octonionRead
      map_add' := by intro x y; funext k; fin_cases k <;> rfl
      map_smul' := by intro r x; funext k; fin_cases k <;> rfl }
  let P : (NonunitIndex 3 → R) →ₗ[R] (Fin 7 → R) := Q.comp (insertNonunit 3)
  have hP (x : NonunitIndex 3 → R) : octonionInsert (P x) = insertNonunit 3 x :=
    octonion_read_insert _ (insert_nonunit_real_part 3 x)
  have h := bilinear_rank_linear_composition (R := R) (octonionLeaf ι half) 24
    (octonion_leaf_bilinear_rank ι half) P P E
  have hf : (fun x y : NonunitIndex 3 → R =>
      alternating (fun _ => (-1 : R)) half 3 (insertNonunit 3 x) (insertNonunit 3 y)) =
      fun x y => E (octonionLeaf ι half (P x) (P y)) := by
    funext x y
    rw [← hP x, ← hP y]
    exact octonion_leaf_correct ι half hι hhalf (P x) (P y)
  rw [hf]
  exact h

theorem base_ring_transformed_operands (R : Type w) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] : Statements.BaseRingTransformedOperands R S := by
  intro n r x hx
  have hl := imaginary_left n x hx
  have hs := imaginary_part_is_imaginary n (right x)
  have hsub : left x - r • imaginaryPart (right x) = left x + (-r) • imaginaryPart (right x) := by
    rw [neg_smul, sub_eq_add_neg]
  have hadd := Proofs.map_add (algebraMap R S) n
  have hsmul := Proofs.map_smul (algebraMap R S) n
  refine ⟨imaginary_add n _ _ hl (imaginary_smul n r _ hs), ?_, ?_, ?_⟩
  · rw [hsub]
    exact imaginary_add n _ _ hl (imaginary_smul n (-r) _ hs)
  · rw [hadd, hsmul]
  · rw [hsub, hadd, hsmul, RingHom.map_neg, neg_smul, sub_eq_add_neg]

end MachineProofs.CayleyDickson.Proofs

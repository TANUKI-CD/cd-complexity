module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace OctonionRank

open Module

variable {F V A Z : Type*} [Field F]
  [AddCommGroup V] [Module F V] [Module.Finite F V]
  [AddCommGroup A] [Module F A] [Module.Finite F A]
  [AddCommGroup Z] [Module F Z] [Module.Finite F Z]

theorem nilpotentPencil_factor_dimension (B : V →ₗ[F] A) (C : A →ₗ[F] V)
    (B₀ : V →ₗ[F] Z) (C₀ : Z →ₗ[F] V) (D : A →ₗ[F] A)
    (m : ℕ) (hV : finrank F V = 2 * m) (hN : finrank F (LinearMap.range (C.comp B)) = m)
    (hNil : LinearMap.ker (C.comp B) = LinearMap.range (C.comp B))
    (hI : C.comp (D.comp B) + C₀.comp B₀ = LinearMap.id) :
    3 * m ≤ finrank F A + finrank F Z := by
  let E := LinearMap.range C
  let G := E.mkQ.comp C₀
  have hEq (x : V) : C (D (B x)) + C₀ (B₀ x) = x := LinearMap.congr_fun hI x
  have hSurj : Function.Surjective G := by
    intro q
    obtain ⟨x, rfl⟩ := E.mkQ_surjective q
    refine ⟨B₀ x, ?_⟩
    have hx : E.mkQ (C (D (B x))) = 0 :=
      (Submodule.Quotient.mk_eq_zero E).2 ⟨D (B x), rfl⟩
    have h := congrArg E.mkQ (hEq x)
    rw [map_add, hx, zero_add] at h
    exact h
  have hp (x : B.ker) : C₀ (B₀ x) = (x : V) := by
    have hx := hEq x
    have hz : B x = 0 := x.2
    rwa [hz, map_zero, map_zero, zero_add] at hx
  have hE (x : B.ker) : (x : V) ∈ E := by
    have hx : (x : V) ∈ LinearMap.ker (C.comp B) := by
      change C (B x) = 0
      rw [show B x = 0 from x.2, map_zero]
    rw [hNil] at hx
    rcases hx with ⟨v, hv⟩
    exact ⟨B v, hv⟩
  let f : B.ker →ₗ[F] G.ker := (B₀.domRestrict B.ker).codRestrict G.ker (by
    intro x
    change E.mkQ (C₀ (B₀ x)) = 0
    rw [hp]
    exact (Submodule.Quotient.mk_eq_zero E).2 (hE x))
  have hInj : Function.Injective f := by
    intro x y h
    have he : B₀ x = B₀ y := congrArg Subtype.val h
    exact Subtype.ext ((hp x).symm.trans ((congrArg C₀ he).trans (hp y)))
  have hK := LinearMap.finrank_le_finrank_of_injective hInj
  have hQ := G.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSurj, finrank_top] at hQ
  have hE' := E.finrank_quotient_add_finrank
  have hB := B.finrank_range_add_finrank_ker
  have hC := C.finrank_range_add_finrank_ker
  have hComp := (C.comp B).finrank_range_add_finrank_ker
  have hKer : finrank F (C.comp B).ker ≤ finrank F C.ker + finrank F B.ker := by
    have h := B.lift_rank_comap_le C.ker
    simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at h
    exact_mod_cast h
  change finrank F (V ⧸ E) + finrank F C.range = finrank F V at hE'
  omega

theorem nilpotentPencil_length {r : ℕ} (N : V →ₗ[F] V) (m : ℕ)
    (hV : finrank F V = 2 * m) (hRank : finrank F N.range = m) (hNil : N.ker = N.range)
    (a b : Fin r → F) (β : Fin r → (V →ₗ[F] F)) (γ : Fin r → V)
    (hI : ∀ x, x = ∑ i, (a i * β i x) • γ i)
    (hN : ∀ x, N x = ∑ i, (b i * β i x) • γ i) :
    3 * m ≤ r := by
  classical
  let S := Finset.univ.filter fun i => b i ≠ 0
  let S₀ := Finset.univ \ S
  let B : V →ₗ[F] (S → F) := LinearMap.pi fun i => β i.1
  let C : (S → F) →ₗ[F] V := Fintype.linearCombination F (fun i : S => b i.1 • γ i.1)
  let B₀ : V →ₗ[F] (S₀ → F) := LinearMap.pi fun i => β i.1
  let C₀ : (S₀ → F) →ₗ[F] V := Fintype.linearCombination F (fun i : S₀ => a i.1 • γ i.1)
  let D : (S → F) →ₗ[F] (S → F) := LinearMap.pi fun i => (a i.1 / b i.1) • LinearMap.proj i
  have hf (i : Fin r) : i ∈ S ↔ b i ≠ 0 := by simp [S]
  have hC (x : S → F) : C x = ∑ i : S, (x i * b i.1) • γ i.1 := by
    dsimp only [C]
    rw [Fintype.linearCombination_apply]
    simp only [smul_smul]
  have hC₀ (x : S₀ → F) : C₀ x = ∑ i : S₀, (x i * a i.1) • γ i.1 := by
    dsimp only [C₀]
    rw [Fintype.linearCombination_apply]
    simp only [smul_smul]
  have hNeq : C.comp B = N := by
    apply LinearMap.ext
    intro x
    change C (B x) = N x
    rw [hC, hN]
    simp only [B, LinearMap.pi_apply, mul_comm (β _ _)]
    rw [Finset.sum_coe_sort S (fun i => (b i * β i x) • γ i)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hzero : b i = 0 := by simpa only [hf, not_not] using hi
    simp [hzero]
  have hIeq : C.comp (D.comp B) + C₀.comp B₀ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change C (D (B x)) + C₀ (B₀ x) = x
    rw [hC, hC₀]
    conv_rhs => rw [hI x]
    have hDiag (i : S) : D (B x) i * b i.1 = a i.1 * β i.1 x := by
      change (a i.1 / b i.1 * β i.1 x) * b i.1 = a i.1 * β i.1 x
      rw [mul_right_comm, div_mul_cancel₀ _ ((hf i.1).1 i.2)]
    simp only [hDiag, B₀, LinearMap.pi_apply, mul_comm (β _ _)]
    rw [Finset.sum_coe_sort S (fun i => (a i * β i x) • γ i),
      Finset.sum_coe_sort S₀ (fun i => (a i * β i x) • γ i),
      add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have h := nilpotentPencil_factor_dimension B C B₀ C₀ D m hV
    (hNeq.symm ▸ hRank) (hNeq.symm ▸ hNil) hIeq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, Fintype.card_coe] at h
  have hCard : S₀.card = r - S.card := by
    simp [S₀, Finset.card_sdiff]
  have hS : S.card ≤ r := by simpa using Finset.card_le_card (Finset.subset_univ S)
  omega

end OctonionRank

module

public import OctonionRank.Reductions.Restriction
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! The Koszul estimate for any presentation on a three-space.

We keep the full kernels of the two matching maps. Killing a local common
kernel line therefore adds three dimensions to the corresponding match count.
This convention also treats silent first rows without any choices of lifts.
-/

namespace OctonionRank.RankTwenty
open Module LinearMap Matrix

noncomputable section
variable {F : Type*} [Field F]

section Packing
variable {X Y V : Type*} [AddCommGroup X] [Module F X] [Module.Finite F X]
  [AddCommGroup Y] [Module F Y] [Module.Finite F Y]
  [AddCommGroup V] [Module F V] [Module.Finite F V]

omit [Module.Finite F Y] in
/-- Rank-nullity for a restriction, with the kernel viewed in the ambient space. -/
theorem dim_map_inf (g : V →ₗ[F] Y) (U : Submodule F V) :
    finrank F (U.map g) + finrank F ↥(U ⊓ g.ker) = finrank F U := by
  have he : ((g.domRestrict U).ker.map U.subtype) = U ⊓ g.ker := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.2,hv⟩
    · rintro ⟨hu,hk⟩
      exact ⟨⟨x,hu⟩,hk,rfl⟩
  rw [← he, Submodule.finrank_map_subtype_eq, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- Frobenius rank inequality with a skew middle map. -/
theorem kernel_packing (ω : V →ₗ[F] Dual F V)
    (hω : ∀ v w, ω v w = -ω w v) (f : X →ₗ[F] V) (g : Y →ₗ[F] V) :
    finrank F (g.dualMap.comp (ω.comp f)).ker + finrank F Y ≤
      finrank F (ω.comp f).ker + finrank F (ω.comp g).ker + finrank F ω.range := by
  have hsub : (ω.comp g).dualMap.range ≤ (g.dualMap.comp ω).range := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨v,rfl⟩ := (Module.evalEquiv F V).surjective p
    refine ⟨-v, ?_⟩
    apply LinearMap.ext
    intro y
    change ω (-v) (g y) = ω (g y) v
    rw [map_neg, LinearMap.neg_apply, hω v, neg_neg]
  have hab := Submodule.finrank_mono hsub
  rw [finrank_range_dualMap_eq_finrank_range, range_comp ω g.dualMap] at hab
  have hf : (ω.comp f).range ≤ ω.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  have hc := Submodule.finrank_mono (inf_le_inf hf (le_refl g.dualMap.ker))
  have h₁ := dim_map_inf g.dualMap (ω.comp f).range
  have h₂ := dim_map_inf g.dualMap ω.range
  have h₃ := (g.dualMap.comp (ω.comp f)).finrank_range_add_finrank_ker
  rw [range_comp] at h₃
  have h₄ := (ω.comp f).finrank_range_add_finrank_ker
  have h₅ := (ω.comp g).finrank_range_add_finrank_ker
  omega
end Packing

section Rows
variable {ι : Type*} [Fintype ι]

def rowPairing (a : ι → Vec 3 F) : (ι → Vec 3 F) →ₗ[F] Dual F (ι → Vec 3 F) :=
  LinearMap.mk₂ F (fun p q => ∑ i, (a i ⨯₃ p i) ⬝ᵥ q i)
    (by intros; simp [add_dotProduct, Finset.sum_add_distrib])
    (by intros; simp [smul_dotProduct, Finset.mul_sum])
    (by intros; simp [dotProduct_add, Finset.sum_add_distrib])
    (by intros; simp [dotProduct_smul, Finset.mul_sum])

theorem rowPairing_apply (a p q : ι → Vec 3 F) :
    rowPairing a p q = ∑ i, (a i ⨯₃ p i) ⬝ᵥ q i := rfl

theorem rowPairing_skew (a p q : ι → Vec 3 F) :
    rowPairing a p q = -rowPairing a q p := by
  rw [rowPairing_apply, rowPairing_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dotProduct_comm, triple_product_permutation, ← cross_anticomm (q i) (p i),
    dotProduct_neg, dotProduct_comm (a i ⨯₃ q i), triple_product_permutation (p i)]

theorem rowPairing_zero_iff (a p : ι → Vec 3 F) :
    rowPairing a p = 0 ↔ ∀ i, a i ⨯₃ p i = 0 := by
  classical
  constructor
  · intro h i
    funext j
    have hh := DFunLike.congr_fun h (Pi.single i (Pi.single j 1))
    rw [rowPairing_apply, Finset.sum_eq_single i] at hh
    · simpa [dotProduct, Pi.single_apply, mul_ite] using hh
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · simp
  · intro h
    apply LinearMap.ext
    intro q
    simp [rowPairing_apply, h]

theorem rowPairing_rank_le (a : ι → Vec 3 F) :
    finrank F (rowPairing a).range ≤ 2 * Fintype.card ι := by
  classical
  let v (i : ι) := if a i = 0 then (Pi.single 0 1 : Vec 3 F) else a i
  have hv (i : ι) : v i ≠ 0 := by
    unfold v
    split
    · intro h
      exact one_ne_zero (by simpa using congrFun h 0 : (1 : F) = 0)
    · assumption
  let j : (ι → F) →ₗ[F] ↥(rowPairing a).ker := {
    toFun d := ⟨fun i => d i • v i, by
      rw [mem_ker, rowPairing_zero_iff]
      intro i
      by_cases h : a i = 0
      · simp [h]
      · simp [v,h]⟩
    map_add' d e := by
      apply Subtype.ext
      funext i
      exact add_smul (d i) (e i) _
    map_smul' r d := by
      apply Subtype.ext
      funext i
      exact mul_smul r (d i) _
  }
  have hj : Function.Injective j := by
    intro x y h
    funext i
    exact smul_left_injective F (hv i) (congrFun (congrArg Subtype.val h) i)
  have hx := LinearMap.finrank_le_finrank_of_injective hj
  rw [Module.finrank_pi] at hx
  have h := (rowPairing a).finrank_range_add_finrank_ker
  have hd : finrank F (ι → Vec 3 F) = Fintype.card ι * 3 := by
    rw [Module.finrank_pi_fintype]
    simp [Vec]
  rw [hd] at h
  omega
end Rows

end
end OctonionRank.RankTwenty

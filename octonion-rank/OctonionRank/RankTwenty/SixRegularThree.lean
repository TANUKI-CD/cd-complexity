module

public import OctonionRank.RankTwenty.SixDoubleRows

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {l : Fin 3 → Labels} {r t : Fin 3 → Vec 8 F}


variable {d : Fin 3 → Z}

theorem three_cover (G H : LabelSet) (h : D ⊆ G ∪ H)
    (hg : ∀ i ∈ G, ∀ j ∈ G, i ∈ D → j ∈ D → i = j)
    (hh : ∀ i ∈ H, ∀ j ∈ H, i ∈ D → j ∈ D → i = j) : D.card ≤ 2 := by
  have h₁ : (G ∩ D).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    hg _ (Finset.mem_inter.mp hi).1 _ (Finset.mem_inter.mp hj).1
      (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2
  have h₂ : (H ∩ D).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    hh _ (Finset.mem_inter.mp hi).1 _ (Finset.mem_inter.mp hj).1
      (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2
  have hl : D ⊆ G ∩ D ∪ H ∩ D := by
    intro i hi
    rcases Finset.mem_union.mp (h hi) with hg|hh
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hg,hi⟩)
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hh,hi⟩)
  exact (Finset.card_le_card hl).trans ((Finset.card_union_le _ _).trans (by omega))

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (hz : z ∉ Z) (e : BThree a b W z s l r) (hy : zornPolar x y = 1)
include hz e hy


theorem C_on_supported (f : DualRows Z r y d) {k : Fin 3}
    (hi : i ∈ group a W (l k)) : c i (d k) = 0 := by
  obtain ⟨j,_,hkj,_⟩ := three_away k
  have hl := h.diagonal_equal hz e hy f (h.active.le (group_sub _ _ _ hi)) k j
  rw [group_kill (e.basis.mem j) (e.basis.off hkj) hi,zero_mul] at hl
  exact (mul_eq_zero.mp hl).resolve_left
    (mem_supp.mp (group_subset_supp (e.basis.mem k) (mem_supp.mpr (e.basis.on k)) hi))

theorem C_outside (f : DualRows Z r y d) (hi : i ∈ s) (ho : ∀ k, i ∉ group a W (l k))
    (k : Fin 3) : c i (d k) ≠ 0 := by
  obtain ⟨m,hm⟩ := f.value_ne (h.Z_full.ge hi)
  have he := h.diagonal_equal hz e hy f hi k m
  exact (mul_ne_zero_iff.mp (he.symm ▸ mul_ne_zero (h.B_outside hz e hi ho m) hm :
    a i (r k) * c i (d k) ≠ 0)).2

theorem outside_group (f : DualRows Z r y d) {n : Labels}
    (hi : i ∈ group c Z n) (ho : ∀ k, i ∉ group a W (l k)) :
    group c Z n ⊆ group a W i := by
  intro j hj
  have his := h.Z_full.le (group_sub _ _ _ hi)
  have hjs := h.Z_full.le (group_sub _ _ _ hj)
  obtain ⟨p,hp,he⟩ := group_scalars hj hi
  have hh (k : Fin 3) : a j (r k) * a i (r 0) = a i (r k) * a j (r 0) := by
    have hj' := h.diagonal_equal hz e hy f hjs k 0
    rw [he _ (d k).property,he _ (d 0).property] at hj'
    have hi' := h.diagonal_equal hz e hy f his k 0
    apply mul_left_cancel₀ (mul_ne_zero hp (h.C_outside hz e hy f his ho k))
    linear_combination a i (r 0) * hj' - p * a j (r 0) * hi'
  apply group_of_kernel (h.active.ge his) (h.active.ge hjs)
  intro w hw hzero
  apply (mul_eq_zero.mp (show a j w * a i (r 0) = 0 from ?_)).resolve_right
    (h.B_outside hz e his ho 0)
  rw [← show a i w * a j (r 0) = 0 from by rw [hzero,zero_mul],e.basis.expand hw,
    map_sum,map_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc,mul_assoc,hh]

theorem opposite_small (f : DualRows Z r y d) (hi : i ∈ used c Z)
    (hr : 2 ≤ projDim a W (group c Z i)) : (group c Z i).card ≤ 2 := by
  obtain ⟨k,hk⟩ := f.value_ne hi
  obtain ⟨m,n,hkm,hkn,hmn⟩ := three_away k
  apply three_cover (group a W (l m)) (group a W (l n)) _
    (fun _ hj _ hl => h.B_no_double hz e hy (e.basis.active m) hj hl)
    (fun _ hj _ hl => h.B_no_double hz e hy (e.basis.active n) hj hl)
  intro j hj
  by_contra ht
  have h₀ : ∀ p, j ∉ group a W (l p) := by
    intro p hp
    by_cases he : p = k
    · subst p
      exact hk (((mem_group.mp hj).2.le
        (show (d k : Vec 8 F) ∈ Z ⊓ (c j).ker from
          ⟨(d k).property,h.C_on_supported hz e hy f hp⟩)).2)
    rcases (show p = m ∨ p = n by omega) with rfl|rfl
    · exact ht (Finset.mem_union_left _ hp)
    exact ht (Finset.mem_union_right _ hp)
  have hl := hr.trans (projDim_sub _ _ (h.outside_group hz e hy f hj h₀))
  rw [group_one_rank (h.active.ge (h.Z_full.le (group_sub _ _ _ hj)))] at hl
  omega

omit hy e in
theorem regular_matches :
    matchDim a b W (prevKernel z) s = 2 ∧ matchDim a c W (nextKernel x) s = 2 := by
  apply h.match_options.resolve_left
  intro hh
  obtain ⟨l,r,e⟩ := h.B_three hh.1.ge
  obtain ⟨y,hy⟩ := exists_polar_eq_one h.flag.first.1
  obtain ⟨d,f⟩ := h.dual_rows hz e hy
  obtain ⟨i,hi,hl,hr⟩ := h.opposite_large hz
  have := h.opposite_small hz e hy f hi hr
  omega


end SixCut

end
end OctonionRank.RankTwenty

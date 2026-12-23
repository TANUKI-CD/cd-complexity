module

public import OctonionRank.RankTwenty.FixedTen

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem kill_two_of_three {τ : Type*} [Fintype τ] {R : Submodule F (τ → F)}
    (hh : 3 ≤ finrank F R) (i j : τ) : ∃ d ∈ R, d ≠ 0 ∧ d i = 0 ∧ d j = 0 := by
  obtain ⟨V,hl,hv,hj⟩ := cut_space (d := 2) R hh (LinearMap.proj i)
  obtain ⟨d,hd,hn,he⟩ := kill_of_two hv.ge j
  exact ⟨d,hl hd,hn,hj d hd,he⟩

namespace FixedTen
variable (h : FixedTen a b c x I s D Z)
include h


theorem three [Infinite F] : 3 ≤ matchDim c a Z (prevKernel x) s := by
  obtain ⟨y,f⟩ := nullFlag_of_next h.base h.right h.dimZ
  have h₈ : localRank a s = 8 := by
    obtain ⟨hl,hh⟩ := f.rankB h.law.rot.rot h.live.le
    have := localRank_add8 a s
    by_contra hn
    have := local_kill_bound h.law f.first.1 (h.H_labels (mem_prev.mpr f.product))
      (hh.mp (by omega)) h.sub h.card
    have := h.size
    omega
  have hh := f.koszul h.law.rot.rot h.two h.live
  have hl := f.localC h.law.rot.rot h.live.le
  have hm := matchDim_proj b (nextKernel y) h.live
  have := (f.rankC h.law.rot.rot h.live.le).1
  have := h.size
  omega

theorem choose [Infinite F] :
    ∃ d ∈ multiplierSpace c a Z (prevKernel x) s,
      (lanes s d ∩ D).Nonempty ∧ (D \ lanes s d).Nonempty := by
  have hc := Finset.card_sdiff_add_card_eq_card h.area
  have := h.ten
  have := h.size
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (s \ D).card by omega)
  obtain ⟨d,hd,hn,hi',hj'⟩ := kill_two_of_three h.three
    ⟨i,h.area hi⟩ ⟨j,(Finset.mem_sdiff.mp hj).1⟩
  have hmi : i ∉ lanes s d := fun h => (mem_lanes.mp h).2 hi'
  have hmj : j ∉ lanes s d := fun h => (mem_lanes.mp h).2 hj'
  refine ⟨_,hd,?_,⟨i,Finset.mem_sdiff.mpr ⟨hi,hmi⟩⟩⟩
  have hv := projDim_pos_of_active ((lanes_sub _ _).trans h.live.ge) (lanes_nonempty hn)
  have hl := hv.trans_le ((match_short_rank hd).trans (projDim_le_dim _ _ _))
  obtain ⟨v,hv,hnv⟩ := exists_nonzero_of_dim hl
  have hb := local_kill_bound h.law hnv (h.H_labels hv.1) hv.2
    (Finset.sdiff_subset.trans h.sub) h.card
  have hl' := Finset.card_sdiff_add_card_eq_card (lanes_sub s d)
  by_contra he
  have hs : insert j (lanes s d) ⊆ s \ D := by
    apply Finset.insert_subset hj
    exact fun k hk => Finset.mem_sdiff.mpr ⟨lanes_sub _ _ hk,fun h' =>
      he ⟨k,Finset.mem_inter.mpr ⟨hk,h'⟩⟩⟩
  have hu := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hmj] at hu
  omega

theorem two_parts {d₀ : s → F} (hd : d₀ ∈ multiplierSpace c a Z (prevKernel x) s) :
    projDim a (prevKernel x) (lanes s d₀ ∩ D) + projDim a (prevKernel x) (D \ lanes s d₀) ≤ 3 := by
  let H := lanes s d₀ ∩ D
  let G := D \ lanes s d₀
  have he : H ∪ G = D := by ext; simp [H,G]; tauto
  have hl := (h.compare H Finset.inter_subset_right).trans (match_subrank hd Finset.inter_subset_left)
  have hh : shortened a (prevKernel x) s (lanes s d₀) ≤ prevKernel x ⊓ (evaluate a G).ker :=
    le_inf (short_le _ _ _ _) (short_kernel (Finset.sdiff_subset.trans h.area) Finset.sdiff_disjoint)
  have hm := hl.trans (projDim_mono _ hh _)
  have hm' := projDim_union a (prevKernel x) H G
  rw [he] at hm'
  change projDim a (prevKernel x) H + projDim a (prevKernel x) G ≤ 3
  have := h.small
  omega

theorem impossible [Infinite F] : False := by
  obtain ⟨d,hd,he,hf⟩ := h.choose
  let H := lanes s d ∩ D
  let G := D \ lanes s d
  have hh : H ⊆ I := Finset.inter_subset_right.trans (h.area.trans h.sub)
  have hg : G ⊆ I := Finset.sdiff_subset.trans (h.area.trans h.sub)
  have h₁ := projDim_pos_of_active (hh.trans h.active.ge) he
  have h₂ := projDim_pos_of_active (hg.trans h.active.ge) hf
  have hr : projDim a (prevKernel x) H + projDim a (prevKernel x) G ≤ 3 := h.two_parts hd
  have hc : H.card + G.card = 10 := by
    unfold H G
    rw [Finset.inter_comm,Finset.card_inter_add_card_sdiff,h.ten]
  by_cases hm : projDim a (prevKernel x) H ≤ 1
  · have := h.no_triple hh hm
    have := h.line_six hg (by omega)
    omega
  have := h.line_six hh (by omega)
  have := h.no_triple hg (by omega)
  omega

end FixedTen

end
end OctonionRank.RankTwenty

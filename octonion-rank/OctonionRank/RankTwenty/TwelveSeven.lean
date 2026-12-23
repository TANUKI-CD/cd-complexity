module

public import OctonionRank.RankTwenty.GroupKernels

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


variable {w : Vec 8 F}

theorem ker_inf_at_six (h : Law a b c) (hx : Point x) (hw : w ∈ prevKernel x)
    (hp : Point w) (hr : localRank c (supp a w) = 5) :
    2 ≤ finrank F ↥(nextKernel x ⊓ (evaluate c (supp a w)).ker) := by
  have hle : (evaluate c (supp a w)).ker ≤ prevKernel w := fun _ hv => h.kerC hv
  have hh := dim_inf_in (show nextKernel x ⊓ prevKernel w ≤ prevKernel w from inf_le_right) hle
  have he : nextKernel x ⊓ prevKernel w ⊓ (evaluate c (supp a w)).ker =
      nextKernel x ⊓ (evaluate c (supp a w)).ker := by rw [inf_assoc,inf_eq_right.mpr hle]
  rw [he,pair_inter_next hx hw hp.1,prev_dim hp] at hh
  have := localRank_add8 c (supp a w)
  omega

theorem lower5_opp [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0)
    (hx : x ≠ 0) (hw : 6 ≤ (supp a x).card) :
    5 ≤ localRank b (supp a x) ∧ 5 ≤ localRank c (supp a x) := by
  have := h.opp_ranks hx (h.rot.four_fourteen h2) (h.rot.rot.four_fourteen h2) (by omega)
  omega

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem point_six (hw : w ∈ W) (hp : Point w) (hs : (supp a w).card = 6) :
    ∃ v ∈ Z, v ≠ 0 ∧ v ∈ (evaluate c (supp a w)).ker := by
  have hr := (h.six.law.six_ranks h.six.two hp hs).2
  have h₁ := ker_inf_at_six h.six.law h.six.point (h.flag.left hw) hp hr
  have hd := dim_inf_in h.right
    (show nextKernel x ⊓ (evaluate c (supp a w)).ker ≤ nextKernel x from inf_le_left)
  rw [h.pair.dimZ,next_dim h.flag.first,← inf_assoc,inf_eq_left.mpr h.right] at hd
  obtain ⟨v,hv,hn⟩ := exists_nonzero_of_dim (W := Z ⊓ (evaluate c (supp a w)).ker) (by omega)
  exact ⟨v,hv.1,hn,hv.2⟩

theorem compl_rank (hn : s.card = 12) (hc : localRank c s = 7) : localRank b sᶜ ≤ 6 := by
  have hz := (h.flag.rankC h.six.law h.active.le).2.mp hc
  have hs := h.pair.lowC z h.flag.last
  have := (lower5_opp h.six.law.rot.rot h.six.two h.flag.last.1 hs).1
  have := (h.six.law.rot.rot.null_ranks h.flag.last.1 h.flag.last.2).2.2
  have := localRank_step b (supp_ker_subset hz)
  have := card19 s
  omega

theorem B_two_large (hn : s.card = 12) (hc : localRank c s = 7)
    (hD : 2 ≤ projDim b (shortened b (prevKernel z) s G) s) : 6 ≤ G.card := by
  have hz := (h.flag.rankC h.six.law h.active.le).2.mp hc
  have hle := h.six.law.ker_suppC (supp_ker_subset hz)
  have hr := h.compl_rank hn hc
  have hk := localRank_add8 b sᶜ
  have hh := short_rank (h.flag.fourB h.six.law h.active.le) G
  have := localRank_add8 b s
  have := h.rankB
  unfold projDim at hD
  have hi := dim_inf_in (short_le b (prevKernel z) s G) hle
  rw [prev_dim h.flag.last] at hi
  obtain ⟨u,hu,hnu⟩ := exists_nonzero_of_dim (W :=
    shortened b (prevKernel z) s G ⊓ (evaluate b sᶜ).ker) (by omega)
  exact (h.six.floor.second _ ⟨hnu,prev_singular h.flag.last.1 _ hu.1.1⟩).trans
    (Finset.card_le_card (short_support hu.1 hu.2))

theorem B_root_six (hn : s.card = 12) (hc : localRank c s = 7)
    (p : PivotsOn a b W (prevKernel z) s 3) (i : Fin 3) :
    ∃ w ∈ W, Point w ∧ (supp a w).card = 6 ∧ (p.p i : Labels) ∈ supp a w := by
  obtain ⟨j,k,hij,hik,hjk⟩ := three_away i
  let G := group a W (p.p j) ∪ group a W (p.p k)
  have hl : 6 ≤ G.card := h.B_two_large hn hc (p.pair_dim h.active.symm h.Bdim j k hjk)
  have hg : G ⊆ s := (Finset.union_subset (group_sub _ _ _) (group_sub _ _ _)).trans h.active.le
  have hm : projDim a W G ≤ 2 := (projDim_union_le _ _ _ _).trans
    (Nat.add_le_add (group_one_rank (h.active.ge (p.p j).property)).le
      (group_one_rank (h.active.ge (p.p k).property)).le)
  have hh := projDim_add a W G
  rw [h.flag.dim] at hh
  obtain ⟨w,hw,hnw⟩ := exists_nonzero_of_dim (W := W ⊓ (evaluate a G).ker) (by omega)
  have hp : Point w := ⟨hnw,h.flag.sing _ hw.1⟩
  refine ⟨w,hw.1,hp,?_,?_⟩
  · have hs : supp a w ⊆ s \ G := by
      have hh := used_inf_ker a G W
      rw [h.active] at hh
      exact (supp_subset hw).trans hh
    have := Finset.card_le_card hs
    have := Finset.card_sdiff_add_card_eq_card hg
    have := h.pair.lowA _ hp
    omega
  · apply mem_supp.mpr
    intro h₀
    apply hnw
    apply h.B_pivot_zero p hw.1
    intro l
    have he : l = i ∨ l = j ∨ l = k := by omega
    rcases he with rfl|rfl|rfl
    · exact h₀
    · exact mem_evaluate_ker.mp hw.2 _ (Finset.mem_union_left _
        (group_self (h.active.ge (p.p _).property)))
    · exact mem_evaluate_ker.mp hw.2 _ (Finset.mem_union_right _
        (group_self (h.active.ge (p.p _).property)))

theorem force_at_six {o i : Labels} (hc : localRank c s = 7)
    (ho : o ∉ s) (he : I = insert o s) (hg : SupportedB a b W z s i)
    (hw : w ∈ W) (hp : Point w) (hs : (supp a w).card = 6) (hi : i ∈ supp a w) :
    normal (a o) ∈ W ∧ a i (normal (a o)) = 0 ∧ normal (a o) ≠ 0 := by
  obtain ⟨v,hv,hn,hk⟩ := h.point_six hw hp hs
  have hn' : v ∉ commonN (liftB a b W z s i) := by
    intro hmem
    have hh := hg.incident h.six.law h.active h.flag.dim hmem
    have he' : (W ⊓ (a i).ker) ⊔ Submodule.span F {w} = W :=
      add_line_eq inf_le_left (cut_dim W hw (mem_supp.mp hi)) hw
        (fun hm => mem_supp.mp hi hm.2)
    have hm : W ≤ nextKernel v := he'.ge.trans (sup_le hh
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (h.six.law.kerC hk)))
    have hl := mem_P_iff.mpr hm
    rw [h.flag.lineC] at hl
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hl
    exact h.outsideZ hc (span_nonzero_mem hr.symm hn hv)
  obtain ⟨h₁,h₂,_,h₃⟩ := hg.force_normal h.six.law h.active h.flag.dim ho he
    (cutBy_mem.mp (h.kerZ hv)) (h.pair.right _ hv) hn'
    (ker_mono c (group_subset_supp hw hi) hk)
  exact ⟨h₁,h₂,h₃⟩

theorem twelve_C_full (hn : s.card = 12) : localRank c s = 8 := by
  by_contra hne
  have hc : localRank c s = 7 := by have := h.Crank; have := localRank_le8 c s; omega
  have ht := h.twelve_B_three_seven hn hc
  rw [← h.active] at ht
  obtain ⟨p⟩ := pick_on ht.ge
  rw [h.active] at p
  obtain ⟨o,ho,he⟩ := has_omission h.sub (by rw [h.six.card,hn])
  have hf (i : Fin 3) : normal (a o) ∈ W ∧ a (p.p i) (normal (a o)) = 0 ∧ normal (a o) ≠ 0 := by
    obtain ⟨w,hw,hp,hs,hi⟩ := h.B_root_six hn hc p i
    exact h.force_at_six hc ho he (h.B_pivot p i) hw hp hs hi
  exact (hf 0).2.2 (h.B_pivot_zero p (hf 0).1 fun i => (hf i).2.1)

end SixCut

end
end OctonionRank.RankTwenty

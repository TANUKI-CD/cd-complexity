module

public import OctonionRank.RankTwenty.LineSpecialize

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


structure Five (a b c : Factors F) (x : Vec 8 F) (I : LabelSet) : Prop
    extends SilentFour a b c x I where
  two : (2 : F) ≠ 0
  card : I.card = 14

theorem local_kill_bound {n : ℕ} (h : Law a b c) (hv : v ≠ 0)
    (hs : supp a v ⊆ I) (hk : v ∈ (evaluate a s).ker) (hi : s ⊆ I)
    (hc : I.card = n) : s.card + 4 ≤ n := by
  have hl : supp a v ⊆ I \ s := fun _ hj => Finset.mem_sdiff.mpr ⟨hs hj,
    fun hh => mem_supp.mp hj (mem_evaluate_ker.mp hk _ hh)⟩
  have := Finset.card_le_card hl
  have := h.weight hv
  have := Finset.card_sdiff_add_card_eq_card hi
  omega

namespace Five
variable (h : Five a b c x I)
include h


theorem comp : Iᶜ.card = 5 := by have := h.card; have := card19 I; omega

theorem spaceZ : ∃ Z : Space F, Z ≤ cutBy c I ∧ finrank F Z = 3 := by
  apply choose_space
  have := localRank_le c Iᶜ
  have := cutBy_dim c I
  have := h.comp
  omega

theorem Z_large [Infinite F] (hz : Z ≤ cutBy c I) (hd : finrank F Z = 3) :
    12 ≤ (used c Z).card := by
  obtain ⟨y,f⟩ := nullFlag_of_next h.base (hz.trans h.shortC) hd
  have hh := h.law.rot.rot.weight_three h.two f.sing hd
  by_contra! hc
  obtain ⟨e⟩ := frame_exists _ f.sing hd
  have hr := h.law.rot.rot.eleven_ranks h.two e (by omega)
  have he := (f.rankB h.law.rot.rot (Finset.Subset.refl _)).2.mp hr.1
  have := local_kill_bound h.law f.first.1 (h.H_labels (mem_prev.mpr f.product))
    he ((used_mono hz).trans (cutBy_used _ _)) h.card
  omega

theorem Z_faithful (hz : Z ≤ cutBy c I) (hs : s ⊆ I) (hn : 11 ≤ s.card) :
    Z ⊓ (evaluate c s).ker = ⊥ := by
  apply bot_unique
  intro v hv
  apply (Submodule.mem_bot F).mpr
  by_contra hv'
  have := local_kill_bound h.law.rot.rot hv' (cutBy_mem.mp (hz hv.1)) hv.2 hs h.card
  omega

theorem Z_rank (hz : Z ≤ cutBy c I) (hs : s ⊆ I) (hn : 11 ≤ s.card) :
    projDim c Z s = finrank F Z := by
  have hh := projDim_add c Z s
  rwa [h.Z_faithful hz hs hn,finrank_bot,add_zero] at hh

theorem group_three [Infinite F] (hg : G ⊆ I) (hr : projDim a (prevKernel x) G ≤ 1) :
    G.card ≤ 3 := by
  have := h.law.four_group_bound h.two (prev_singular h.base.1) (prev_dim h.base) h.active hg hr
  have := h.card
  omega

theorem line_six [Infinite F] (hg : G ⊆ I) (hr : projDim a (prevKernel x) G ≤ 2) :
    G.card ≤ 6 := by
  have := h.law.four_line_bound (prev_dim h.base) h.active hg hr
  have := h.card
  omega

end Five

end
end OctonionRank.RankTwenty

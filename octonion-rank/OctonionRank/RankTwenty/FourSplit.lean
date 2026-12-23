module

public import OctonionRank.RankTwenty.TightSplit

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}

def AllC (a c : Factors F) (W : Space F) (x : Vec 8 F) (s : LabelSet) (Z : Space F) : Prop :=
  ∀ δ ∈ multiplierSpace a c W (nextKernel x) s, fitImage a c W (nextKernel x) s δ ≤ Z

namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


omit [IsAlgClosed F] in
theorem B_tight : TightRows a b W (prevKernel z) s :=
  ⟨h.active,h.flag.fourB h.whole.law h.active.le,h.Bdim.le,
    fun G _ _ _ => h.flag.B_short_rank h.whole.law h.active.le h.silent G⟩

omit [IsAlgClosed F] in
theorem B_lift (ho : OneRow a b W (prevKernel z) s i) : SupportedB a b W z s i := by
  obtain ⟨hi,u,hu,hn⟩ := ho
  apply h.B_support hi
  exact projDim_pos.mpr ⟨i,h.active.le hi,mem_used.mpr ⟨_,hu,hn⟩⟩

theorem B_split (hs : s.card = 13) :
    ∃ i, SupportedB a b W z s i ∧
      ((∃ j, SupportedB a b W z s j ∧ group a W i ≠ group a W j) ∨
        ∃ (δ : s → F) (y : Vec 8 F), PlaneB a b W z δ y ∧ a i y ≠ 0) := by
  obtain ⟨i,hi,hh⟩ := h.B_tight.split (h.double_matches hs).1.ge
  refine ⟨i,h.B_lift hi,?_⟩
  rcases hh with ⟨j,hj,hne⟩|⟨δ,hd,hr,y,hy,hn⟩
  · exact Or.inl ⟨_,h.B_lift hj,hne⟩
  exact Or.inr ⟨_,_,⟨hd,hr,hy,fun he => hn (by rw [he,map_zero])⟩,hn⟩

theorem C_tight (hl : Z ≤ nextKernel x) (hz : finrank F Z ≤ 3) : TightRows a c W Z s := by
  refine ⟨h.active,h.Cker.le.trans bot_le,(projDim_le_dim _ _ _).trans hz,?_⟩
  intro G hG hne hr
  have hu : shortened c Z s G ≤ shortened c (nextKernel x) s G := inf_le_inf_right _ hl
  refine (projDim_le_dim _ _ _).trans ((Submodule.finrank_mono hu).trans ?_)
  by_cases hh : projDim a W G ≤ 1
  · obtain ⟨i,hi⟩ := hne
    have hm := hG.trans h.active.ge
    have := projDim_pos_of_active hm ⟨i,hi⟩
    exact (Submodule.finrank_mono (short_mono _ _ _ (rank_one_in_group hm hi hh))).trans
      ((h.C_group_small (hm hi)).trans this)
  exact (h.C_line_small hG hr).trans (by omega)

omit [IsAlgClosed F] in
theorem C_lift (hl : Z ≤ nextKernel x) (ho : OneRow a c W Z s i) :
    ∃ v ∈ Z, SingleC a c W x s i v := by
  obtain ⟨hi,v,hv,hn⟩ := ho
  exact ⟨v,hv.1,h.active.le hi,⟨hl hv.1,hv.2⟩,hn⟩

theorem C_split (hs : s.card = 13) (hl : Z ≤ nextKernel x) (hz : finrank F Z ≤ 3)
    (ha : AllC a c W x s Z) :
    ∃ i u, u ∈ Z ∧ SingleC a c W x s i u ∧
       ∃ δ ∈ multiplierSpace a c W Z s, projDim a W (lanes s δ) = 2 ∧
         ∃ y ∈ W ⊓ (evaluate a (lanes s δ)).ker, a i y ≠ 0 := by
  have ht : 2 ≤ matchDim a c W Z s := by
    refine (h.double_matches hs).2.ge.trans (Submodule.finrank_mono ?_)
    intro δ hd
    apply fits_choose
    intro w hw
    obtain ⟨v,hv,hf⟩ := fit_exists hd hw
    exact ⟨v,ha δ hd (mem_fitImage.mpr ⟨hv,w,hw,hf⟩),hf⟩
  obtain ⟨i,hi,hh⟩ := (h.C_tight hl hz).split ht
  obtain ⟨v,hv,gv⟩ := h.C_lift hl hi
  refine ⟨i,v,hv,gv,hh.resolve_left ?_⟩
  rintro ⟨j,hj,hn⟩
  obtain ⟨u,_,gu⟩ := h.C_lift hl hj
  have := h.C_apart hi.1 hj.1 gv.mem gv.ne gu.mem gu.ne hn
  omega

end FourCut

end
end OctonionRank.RankTwenty

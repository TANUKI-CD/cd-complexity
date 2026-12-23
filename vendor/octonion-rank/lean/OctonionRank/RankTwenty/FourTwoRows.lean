module

public import OctonionRank.RankTwenty.FourRow

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}
namespace FourCut
variable (h : FourCut a b c x z I s W)
include h


theorem row_escape (hs : 13 ≤ s.card) (g : SupportedB a b W z s i)
    (hd : δ ∈ multiplierSpace a c W (nextKernel x) s)
    (hw : w ∈ W) (hi : a i w = 0) (hv : v ∈ nextKernel x) (hf : Fits a c δ w v)
    (hn : ¬W ⊓ (a i).ker ≤ nextKernel v) :
    ∃ p ∈ omittedSpace a x (I \ s), p ∈ W ⊓ (a i).ker ∧ p ∈ nextKernel v ∧ p ≠ 0 ∧
      ∀ j, a j w = 0 → j ∈ used a W → group a W i ≠ group a W j → a j p ≠ 0 := by
  obtain ⟨p,hp,hpi,hv',hn'⟩ := (h.row_alt g hv (h.row_fit hw hf hi)).resolve_left hn
  refine ⟨p,hp,hpi,hv',hn',?_⟩
  intro j hj hj' he hh
  have hl : ¬W ⊓ (a i).ker ≤ (a j).ker := by
    intro hle
    exact Finset.disjoint_left.mp ((group_dichotomy _ _ _ _).resolve_left he)
      (group_of_kernel g.active hj' fun _ hy hk => hle ⟨hy,hk⟩) (group_self hj')
  have hpen := pencil_at_group h.flag.sing h.flag.dim g.active
  rw [group_ker_eq g.active] at hpen
  have he' := hpen.inf_line hpi hn' (show p ∈ (a j).ker from hh) hl
  exact hn (h.row_center hs g hd ⟨hw,hi⟩
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hp (he'.le ⟨⟨hw,hi⟩,hj⟩)) hf)

theorem two_rows (hs : 13 ≤ s.card) (g : SupportedB a b W z s i)
    (g' : SupportedB a b W z s j) (he : group a W i ≠ group a W j)
    (hd : δ ∈ multiplierSpace a c W (nextKernel x) s)
    (hw : w ∈ W) (hi : a i w = 0) (hj : a j w = 0)
    (hv : v ∈ nextKernel x) (hf : Fits a c δ w v) :
    v ∈ Submodule.span F {z} := by
  by_cases hn : W ⊓ (a i).ker ≤ nextKernel v
  · by_cases hn' : W ⊓ (a j).ker ≤ nextKernel v
    · obtain ⟨p,hp,h₁,h₂⟩ := separate_groups g.active g'.active
        ((group_dichotomy _ _ _ _).resolve_left he)
      exact center_of_plane h.flag hn hp h₁ (hn' ⟨hp,h₂⟩)
    obtain ⟨p,_,hp,hv',_,ha⟩ := h.row_escape hs g' hd hw hj hv hf hn'
    exact center_of_plane h.flag hn hp.1 (ha _ hi g.active (Ne.symm he)) hv'
  obtain ⟨p,hp,hpi,hv',hnp,ha⟩ := h.row_escape hs g hd hw hi hv hf hn
  rcases h.row_alt g' hv (h.row_fit hw hf hj) with hm|⟨q,hq,hqj,_,hnq⟩
  · exact center_of_plane h.flag hm hpi.1 (ha _ hj g'.active he) hv'
  exact (ha _ hj g'.active he (line_le_of_one hq hnq
    (le_antisymm (h.small_omitted hs) (dim_pos_mem hq hnq))
      (show q ∈ (a j).ker from hqj.2) hp)).elim

theorem two_rows_image (hs : 13 ≤ s.card) (g : SupportedB a b W z s i)
    (g' : SupportedB a b W z s j) (he : group a W i ≠ group a W j)
    (hd : δ ∈ multiplierSpace a c W (nextKernel x) s)
    (hw : w ∈ W) (hi : a i w = 0) (hj : a j w = 0) :
    fitImage a c W (nextKernel x) s δ ≤ prevKernel w := by
  obtain ⟨v,hv,hf⟩ := fit_exists hd hw
  have hm := h.two_rows hs g g' he hd hw hi hj hv hf
  rw [← h.flag.lineC] at hm
  intro u hu
  obtain ⟨_,p,hp,hg⟩ := mem_fitImage.mp hu
  rw [mem_prev,hf.symm_product_C hg h.whole.law ((supp_subset hw).trans h.active.le)
    ((supp_subset hp).trans h.active.le)]
  exact mem_P.mp hm p hp

end FourCut

end
end OctonionRank.RankTwenty

module

public import OctonionRank.RankTwenty.FourTriple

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


theorem row_alt (g : SupportedB a b W z s i) (hv : v ∈ nextKernel x)
    (hk : v ∈ (evaluate c (group a W i)).ker) :
    W ⊓ (a i).ker ≤ nextKernel v ∨
    ∃ p ∈ omittedSpace a x (I \ s), p ∈ W ⊓ (a i).ker ∧ p ∈ nextKernel v ∧ p ≠ 0 := by
  by_cases he : v ∈ commonN (liftB a b W z s i)
  · exact .inl (g.incident h.whole.law h.active h.flag.dim he)
  rw [mem_N] at he
  push Not at he
  obtain ⟨u,hu,hn⟩ := he
  have hn' : u ∉ Submodule.span F {x} := fun hh => hn
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr (mem_next.mp hv)) hh)
  refine .inr ⟨partner u v,h.product_off hu hv (h.four.C_supp hv) hk,?_,
    partner_right (next_singular h.flag.first.1 _ hv) _,fun hh =>
    hn (mem_next.mp ((partner_eq_zero _ _).mp hh))⟩
  rw [← h.flag.B_supported_plane h.whole.law h.active g.active hu hn']
  exact ⟨h.flag.partner_in hu.1 hv,partner_mem (prev_singular h.flag.last.1 _ hu.1) _⟩

theorem row_fit (hw : w ∈ W) (hf : Fits a c δ w v) (he : a i w = 0) :
    v ∈ (evaluate c (group a W i)).ker := by
  refine mem_evaluate_ker.mpr fun k hk => ?_
  rw [fits_iff.mp hf k (h.active.le (group_sub _ _ _ hk)),group_kill hw he hk,mul_zero]

theorem small_omitted (hs : 13 ≤ s.card) : finrank F (omittedSpace a x (I \ s)) ≤ 1 := by
  have := h.whole.omitted_dim (show I \ s ⊆ I from Finset.sdiff_subset)
  have := h.holes
  omega

theorem row_project (hs : 13 ≤ s.card) (g : SupportedB a b W z s i)
    (hv : v ∈ nextKernel x) (hk : v ∈ (evaluate c (group a W i)).ker)
    (hw : w ∈ W ⊓ (a i).ker) (hom : w ∈ omittedSpace a x (I \ s)) :
    w ∈ nextKernel v := by
  rcases h.row_alt g hv hk with he|⟨p,hp,_,hv',hn⟩
  · exact he hw
  exact line_le_of_one hp hn (le_antisymm (h.small_omitted hs) (dim_pos_mem hp hn)) hv' hom

theorem row_center (hs : 13 ≤ s.card) (g : SupportedB a b W z s i)
    (hd : δ ∈ multiplierSpace a c W (nextKernel x) s)
    (hw : w ∈ W ⊓ (a i).ker) (hom : w ∈ omittedSpace a x (I \ s))
    (hf : Fits a c δ w v) : W ⊓ (a i).ker ≤ nextKernel v := by
  intro y hy
  obtain ⟨u,hu,he⟩ := fit_exists hd hy.1
  rw [mem_next,← hf.symm_product_C he h.whole.law ((supp_subset hw.1).trans h.active.le)
    ((supp_subset hy.1).trans h.active.le)]
  exact h.row_project hs g hu (h.row_fit hy.1 he hy.2) hw hom

end FourCut

end
end OctonionRank.RankTwenty

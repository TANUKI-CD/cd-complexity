module

public import OctonionRank.RankTwenty.FourSplit

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}
namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


omit [IsAlgClosed F] h in
theorem C_join (hz : finrank F Z ≤ 3)
    (hu : u ∈ Z) (g : SingleC a c W x s i u)
    (hd : δ ∈ multiplierSpace a c W Z s) (hr : projDim a W (lanes s δ) = 2)
    (hy : y ∈ W ⊓ (evaluate a (lanes s δ)).ker) (hi : a i y ≠ 0) :
    finrank F Z = 3 ∧ shortened c Z s (lanes s δ) ⊔ Submodule.span F {u} = Z := by
  let Y := shortened c Z s (lanes s δ)
  have h₁ : 2 ≤ finrank F Y := hr.ge.trans ((match_short_rank hd).trans (projDim_le_dim _ _ _))
  have h₂ : u ∉ Y := fun hh => g.nonzero ((mem_short.mp hh).2 _ g.active
    (fun he => hi (mem_evaluate_ker.mp hy.2 _ he)))
  have h₃ : Y ⊔ Submodule.span F {u} ≤ Z := sup_le (short_le _ _ _ _)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
  have h₄ := Submodule.finrank_mono h₃
  rw [span_grow h₂] at h₄
  exact ⟨by omega,Submodule.eq_of_le_of_finrank_le h₃ (by rw [span_grow h₂]; omega)⟩

theorem C_span (hs : s.card = 13) (hl : Z ≤ nextKernel x) (ha : AllC a c W x s Z) :
    3 ≤ finrank F Z := by
  by_contra! hn
  obtain ⟨_,_,hu,g,_,hd,hr,_,hy,hi⟩ := h.C_split hs hl hn.le ha
  have := (C_join hn.le hu g hd hr hy hi).1
  omega

theorem C_pair_cut (g : SupportedB a b W z s i) (g' : SupportedB a b W z s j)
    (he : group a W i ≠ group a W j) (hw : w ∈ W) (hi : a i w = 0) (hj : a j w = 0) :
    AllC a c W x s (nextKernel x ⊓ prevKernel w) := by
  intro δ hd
  exact le_inf (fitImage_le _ _ _ _ _ _) (h.two_rows_image h.thirteen g g' he hd hw hi hj)

end FourCut

end
end OctonionRank.RankTwenty

module

public import OctonionRank.RankTwenty.SixOutsidePair

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {k l : Labels} {t p q : Vec 8 F}


structure TwoOutside (a b : Factors F) (W : Space F) (z y : Vec 8 F)
    (s : LabelSet) (i j : Labels) : Prop where
  first : SupportedB a b W z s i
  second : SupportedB a b W z s j
  sep : Disjoint (group a W i) (group a W j)
  left : a i y ≠ 0
  right : a j y ≠ 0

theorem TwoOutside.swap (g : TwoOutside a b W z y s i j) : TwoOutside a b W z y s j i :=
  ⟨g.second,g.first,g.sep.symm,g.right,g.left⟩

theorem span_form_zero (hi : a i y ≠ 0) (hw : w ∈ Submodule.span F {y}) (he : a i w = 0) :
    w = 0 := by
  by_contra hn
  exact hi (span_nonzero_mem (Submodule.mem_span_singleton.mp hw).choose_spec.symm hn
    (show w ∈ (a i).ker from he))

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (f : NullFlag Z y x)
include f


theorem outside_local (g : SupportedB a b W z s i) (hi : a i y ≠ 0)
    (hu : u ∈ liftB a b W z s i) (hn : u ∉ Submodule.span F {x})
    (hs : supp b u ∩ s ⊆ G) : Z ⊓ (evaluate c G).ker ≤ Submodule.span F {z} := by
  intro v hv
  have hx : x ∈ liftB a b W z s i :=
    ker_short (h.flag.fourB h.six.law h.active.le) _ h.silent
  refine center_of_plane h.flag (g.incident h.six.law h.active h.flag.dim ?_)
    (h.y_mem f) hi (mem_next.mpr (mem_prev.mp (f.left hv.1)))
  exact mem_N_iff.mpr (g.pencil.replace_line hx h.flag.first.1 hu hn
    (mem_prev.mpr (mem_next.mp (h.right hv.1))) (mem_prev.mpr (h.B_local_kill hs hv.1 hv.2)))

theorem outside_rank (g : SupportedB a b W z s i) (hi : a i y ≠ 0)
    (hu : u ∈ liftB a b W z s i) (hn : u ∉ Submodule.span F {x})
    (hs : supp b u ∩ s ⊆ G) : 2 ≤ projDim c Z G := by
  have hh := Submodule.finrank_mono (h.outside_local f g hi hu hn hs)
  rw [finrank_span_singleton h.flag.last.1] at hh
  have := projDim_add c Z G
  have := h.pair.dimZ
  omega

theorem outside_three (g : SupportedB a b W z s i) (hi : a i y ≠ 0)
    (hu : u ∈ liftB a b W z s i) (hn : u ∉ Submodule.span F {x}) :
    3 ≤ (supp b u ∩ s).card := by
  have := h.B_weight ((prev_singular h.flag.last.1).tangent
    (mem_prev.mpr h.flag.product) hu.1) rfl
  have := h.outside_rank f g hi hu hn (Finset.Subset.refl _)
  obtain ⟨k,hk⟩ := h.B_local_nonempty hn
  have ha : 0 < projDim a W (supp b u ∩ s) := projDim_pos.mpr
    ⟨k,hk,h.active.ge (Finset.mem_inter.mp hk).2⟩
  have := projDim_mono a h.flag.left (supp b u ∩ s)
  omega

theorem outside_size (g : SupportedB a b W z s i) (hi : a i y ≠ 0) :
    3 ≤ (group a W i).card := by
  obtain ⟨u,hu,hn⟩ := h.B_choose g
  exact (h.outside_three f g hi hu hn).trans (Finset.card_le_card (short_local hu))

theorem outside_secant (g : TwoOutside a b W z y s i j)
    (hw : w ∈ W) (hn : w ≠ 0) (hi : a i w = 0) (hj : a j w = 0) :
    s \ supp a w ⊆ group a W i ∪ group a W j :=
  h.B_secant_of_three (h.outside_size f g.first g.left) (h.outside_size f g.second g.right)
    g.first g.second g.sep hw hn hi hj


end SixCut

end
end OctonionRank.RankTwenty

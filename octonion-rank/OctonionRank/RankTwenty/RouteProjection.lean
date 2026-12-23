module

public import OctonionRank.RankTwenty.RouteRegular

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
namespace Triality
open Cone Board
namespace Tower

open CyclicTest
variable {a b c : Factors F}
variable {t s r : Node F}

variable {I J : Type*} {f : J → Node F} {g : I → Node F} {k : J ≃ I}


abbrev NIndex (F : Type*) [Field F] := J₄ F ⊕ Fin (finrank F (Maps F))

def centerAt (f : J → Node F) (y : Slice f) := y.1.1

variable {D' : Cone F GD (Slice f) σ} {l : G →+ GD} {ι : NIndex F → σ}
  {K : G ≃+ G} {d : GD}

theorem travel_of_projection
    (hp : Projection ((nodes F).along f) D' (centerAt f) ι l)
    (hd : l baseDet = dp) (he : l activeD = d)
    (hk : Rotates K) (hs : ∀ y, Switch (f y) (g (k y))) (hm : AxisMatch K f (g ∘ k)) :
    Travel D' (nodeAt f) (nodeAt g ∘ through f g k) d := by
  have hh := volume_at f
  have ht := volume_across hk (g := g ∘ k) hs hm
  refine ⟨fun y => hs _,frame_weight (hh.pull hp) ?_,frame_weight (ht.pull hp) ?_,?_,?_⟩
  · rw [← map_add,← map_add]
    exact hd
  · rw [← map_add,← map_add,← map_add]
    change l (K baseDet) = _
    rw [hk.det_grade,nextX,map_add,map_add,map_add,hd,he]
    rfl
  · have ha := hp.regular_map (linear_at fun t => (hs t).fromGood)
      (family_section hh.flag hh.rp hh.rq).bundled
    rw [he] at ha
    exact ha
  have ha := hp.regular_map (linear_inverse (g := g ∘ k) hs)
    (family_section ht.flag ht.rp ht.rq).bundled
  rw [map_neg,he] at ha
  exact ha

theorem src_projection (F : Type*) [Field F] :
    Projection ((nodes F).along (sourceMap F)) (boardSrc F) (centerAt (sourceMap F)) Sum.inl incl := by
  refine ⟨fun _ => rfl,?_⟩
  rintro (i|i) <;> rfl

def secondIndex (F : Type*) [Field F] : NIndex F → NIndex F ⊕ Fin (finrank F (Maps F))
  | .inl i => .inl (.inl i)
  | .inr i => .inr i

theorem dst_projection (a b c : Factors F) :
    Projection ((nodes F).along (targetMap a b c)) (boardDst a b c)
      (centerAt (targetMap a b c)) (secondIndex F) revIncl := by
  constructor
  · rintro (i|i)
    · exact (rev_base _).symm
    change fiberDeg (More I₄) = revIncl fiber
    rw [rev_fiber,dc,place,show ((0:D),0) = (0 : T) from rfl,map_zero]
    rfl
  rintro (i|i) <;> rfl

theorem travel_forward (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    Travel (boardSrc F) (nodeAt (sourceMap F))
      (nodeAt (targetMap a b c) ∘ outward h₂ hl) da :=
  travel_of_projection (src_projection F) incl_det incl_active rotates
    (g := targetMap a b c) (k := correspondence h₂ hl) (fun y => (forward_spec h₂ hl y).1)
    (Or.inl ⟨rot_x,funext fun y => (forward_spec h₂ hl y).2⟩)

theorem travel_reverse (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    Travel (boardDst a b c) (nodeAt (targetMap a b c))
      (nodeAt (sourceMap F) ∘ inward h₂ hl) de :=
  travel_of_projection (dst_projection a b c) rev_det rev_active rotates.symm
    (g := sourceMap F) (k := (correspondence h₂ hl).symm) (fun y => (backward_spec h₂ hl y).1)
    (Or.inr ⟨rotation.symm_apply_eq.mpr rot_x.symm,funext fun y => (backward_spec h₂ hl y).2⟩)

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert

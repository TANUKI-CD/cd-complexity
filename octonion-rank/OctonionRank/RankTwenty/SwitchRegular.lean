module

public import OctonionRank.RankTwenty.SwitchGrade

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

variable {X : Type*} {f g : X → Node F} {K : G ≃+ G}


def AxisMatch (K : G ≃+ G) (f g : X → Node F) :=
  (K (baseLine x) = baseLine z ∧ p ∘ foot ∘ g = q ∘ foot ∘ f) ∨
  (K (baseLine z) = baseLine x ∧ q ∘ foot ∘ g = p ∘ foot ∘ f)

theorem axis_symm (h : AxisMatch K f g) : AxisMatch K.symm g f := by
  rcases h with ⟨he,hh⟩ | ⟨he,hh⟩
  · exact Or.inr ⟨K.symm_apply_eq.mpr he.symm,hh.symm⟩
  exact Or.inl ⟨K.symm_apply_eq.mpr he.symm,hh.symm⟩

theorem volume_across (hk : Rotates K) (hs : ∀ o, Switch (f o) (g o))
    (hm : AxisMatch K f g) :
    Volume ((nodes F).along f) (W ∘ foot ∘ g) (frame ∘ foot ∘ g)
      (p ∘ foot ∘ g) (q ∘ foot ∘ g) (K (baseLine x)) (K (baseLine z))
      (K (baseLine u)) (K (baseLine v)) (K (baseLine w)) := by
  have ha := volume_at f
  refine volume_change (fun _ => flag_pair _) (fun _ => (frame_spec _).1)
    (fun _ => (frame_spec _).2.2.2) ?_ ?_ ?_
  · rw [hk.first,hk.second,hk.last]
    have hh := ha.moved_flag (linear_at fun o => (hs o).fromGood) (fun o => (hs o).full)
    exact change_flag hh (fun o => (hs o).tri)
  · simp only [← map_add,det]
  rcases hm with ⟨he,hh⟩ | ⟨he,hh⟩
  · rw [he,hh]
    exact Or.inl ha.rq
  rw [he,hh]
  exact Or.inr ha.rp

theorem map_across (hk : Rotates K) (hs : ∀ o, Switch (f o) (g o))
    (hm : AxisMatch K f g) (o : X) :
    RegV ((nodes F).along f) o (K fiber) (activeMap ∘ g) := by
  have h := volume_across hk hs hm
  have hw := (h.write (E := Vec 8 F) ((linear_inverse hs).atPoint o)).1
  rw [← map_add,← map_add] at hw
  rw [hk.fiber_grade]
  exact hw.congr (Eventually.of_forall fun y =>
    collection_at (frame_spec (g y).1).1.independent (hs y).toGood)

theorem regular_nodes (hk : Rotates K) (hs : ∀ o, Switch (f o) (g o))
    (hm : AxisMatch K f g) (o : X) :
    RegularAt (nodes F) ((nodes F).along f) g K.toAddMonoidHom o := by
  have h := volume_across hk hs hm
  rintro ((((i|i)|i)|i)|i)
  · exact h.rq o ((basis₈ F).coord i)
  · exact h.rp o ((basis₈ F).coord i)
  · have hr := h.first o
    exact (hr.congr (Eventually.of_forall fun y => (frame_spec (g y).1).2.1))
      ((basis₈ F).coord i)
  · have hr := h.second o
    rw [← map_add,← map_add,plane_degree] at hr
    exact (hr.congr (Eventually.of_forall fun y => (frame_spec (g y).1).2.2.1))
      ((basis₂ F).coord i)
  exact map_across hk hs hm o ((mapBasis F).coord i)

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert

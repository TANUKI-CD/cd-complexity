module

public import OctonionRank.RankTwenty.BladeChange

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

structure Rotates (K : G ≃+ G) : Prop where
  first : K (baseLine u) = baseLine u + activeD
  second : K (baseLine v) = baseLine v + activeD
  last : K (baseLine w) = baseLine w + activeD
  act : K activeD = -activeD

theorem rotates : Rotates rotation := ⟨rot_u,rot_v,rot_w,rot_active⟩

namespace Rotates
variable {K : G ≃+ G} (h : Rotates K)
include h

theorem symm : Rotates K.symm := by
  constructor <;> apply K.injective <;>
    simp only [AddEquiv.apply_symm_apply,map_add,map_neg,h.first,h.second,h.last,h.act] <;> abel

theorem det_grade : K baseDet = nextX baseDet activeD := by
  rw [baseDet,← det]
  simp only [map_add,h.first,h.second,h.last,nextX]
  abel

theorem fiber_grade : K fiber = K baseDet + -activeD := by
  rw [← h.act,← map_add,activeD_eq,add_sub_cancel]

end Rotates

abbrev nodes (F : Type*) [Field F] := activeCone (flags F)
def foot (t : Node F) := t.1

variable {X : Type*} {f g : X → Node F} {K : G ≃+ G}

theorem volume_at (f : X → Node F) :
    Volume ((nodes F).along f) (W ∘ foot ∘ f) (frame ∘ foot ∘ f)
      (p ∘ foot ∘ f) (q ∘ foot ∘ f) (baseLine x) (baseLine z)
      (baseLine u) (baseLine v) (baseLine w) :=
  (oriented F).active_flag.along f

theorem linear_at (hf : ∀ o, Good (f o)) :
    RegularMap ((nodes F).along f) (W ∘ foot ∘ f) activeD (linear ∘ f) := by
  have hr : ∀ o, RegV ((nodes F).along f) o fiber (activeMap ∘ f) :=
    fun o => (active_regular (flags F) (f o)).along
  have h := (volume_at f).decode (E := Vec 8 F) hf hr
  rw [← map_add] at h
  exact h

theorem linear_inverse (hs : ∀ o, Switch (f o) (g o)) :
    RegularMap ((nodes F).along f) (W ∘ foot ∘ g) (-activeD) (linear ∘ g) := by
  have hp := linear_at (fun o => (hs o).fromGood)
  have hm : Retracts (W ∘ foot ∘ f) (linear ∘ f) (linear ∘ g) :=
    fun o => (hs o).back
  have h := volume_at f
  have hh := hp.inverse (family_section h.flag h.rp h.rq) hm
  rwa [show images (W ∘ foot ∘ f) (linear ∘ f) = W ∘ foot ∘ g from
    funext fun o => (hs o).image] at hh

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert

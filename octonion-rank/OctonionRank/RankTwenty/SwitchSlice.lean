module

public import OctonionRank.RankTwenty.SwitchRoute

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


def nodeAt (f : J → Node F) (y : Slice f) := f y.1.1
def extra (f : J → Node F) (y : Slice f) := y.1.2

theorem extra_mem (f : J → Node F) (y : Slice f) :
    extra f y ∈ collection (Vec 8 F) (frame (nodeAt f y).1) := y.2

def through (f : J → Node F) (g : I → Node F) (k : J ≃ I) (y : Slice f) : Slice g :=
  ⟨(k y.1.1,route (E := Vec 8 F) (f y.1.1) (g (k y.1.1)) y.1.2),route_mem _ _ _⟩

theorem through_node (f : J → Node F) (g : I → Node F) (k : J ≃ I) (y : Slice f) :
    nodeAt g (through f g k y) = g (k y.1.1) := rfl

theorem through_extra (f : J → Node F) (g : I → Node F) (k : J ≃ I) (y : Slice f) :
    extra g (through f g k y) = route (nodeAt f y) (g (k y.1.1)) (extra f y) := rfl

theorem through_over (f : J → Node F) (g : I → Node F) (k : J ≃ I) :
    Over (F := F) (E := Maps F) (W := hidden g) (U := hidden f) k (through f g k) := by
  refine ⟨fun _ => rfl,fun y => Subtype.ext (Prod.ext rfl ?_)⟩
  exact map_zero (route (E := Vec 8 F) (f y) (g (k y)))

theorem through_inverse (hs : ∀ y, Switch (f y) (g (k y))) :
    Function.LeftInverse (through g f k.symm) (through f g k) := by
  intro y
  refine Subtype.ext (Prod.ext (k.symm_apply_apply _) ?_)
  change route (g (k y.1.1)) (f (k.symm (k y.1.1)))
    (route (f y.1.1) (g (k y.1.1)) (extra f y)) = extra f y
  rw [k.symm_apply_apply]
  exact (hs y.1.1).cancel (extra_mem f y)

abbrev outward (h₂ : (2:F) ≠ 0) (hl : Law a b c) :=
  through (sourceMap F) (targetMap a b c) (correspondence h₂ hl)
abbrev inward (h₂ : (2:F) ≠ 0) (hl : Law a b c) :=
  through (targetMap a b c) (sourceMap F) (correspondence h₂ hl).symm

theorem inward_outward (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    Function.LeftInverse (inward h₂ hl) (outward h₂ hl) :=
  through_inverse fun y => (forward_spec h₂ hl y).1

theorem outward_inward (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    Function.LeftInverse (outward h₂ hl) (inward h₂ hl) :=
  through_inverse (k := (correspondence h₂ hl).symm) (f := targetMap a b c)
    (g := sourceMap F) fun y => (backward_spec h₂ hl y).1

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert

module

public import OctonionRank.RankTwenty.ConeTower

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
namespace Triality
open Cone
namespace Tower


abbrev D := Degrees I₄
def topDeg : Degrees I₂ →+ D := (baseDeg I₃).comp (baseDeg I₂)
def x := topDeg x₂
def z := topDeg z₂
def u := baseDeg I₃ u₃
def v := fiberDeg I₃ - u
def w := x+z-u-v

theorem det : u+v+w=x+z := by unfold w; abel
theorem plane_degree : u+v=fiberDeg I₃ := by unfold v; abel

def origin (t : Flag F) := base (base t)
def p (t : Flag F) := p₂ (origin t)
def q (t : Flag F) := q₂ (origin t)
def W (t : Flag F) := W₂ (origin t)

theorem flag_pair (t : Flag F) : NullFlag (W t) (p t) (q t) := pair_flag (origin t)

theorem p_reg (t : Flag F) : RegV (flags F) t x p := by
  have hp := ((pairs F).over_base (basis₈ F) W₂).vector (y := base t) (p₂_reg (origin t))
  exact ((lines F).over_base (basis₂ F) planes).vector (y := t) hp

theorem q_reg (t : Flag F) : RegV (flags F) t z q := by
  have hq := ((pairs F).over_base (basis₈ F) W₂).vector (y := base t) (q₂_reg (origin t))
  exact ((lines F).over_base (basis₂ F) planes).vector (y := t) hq

theorem frame_at (t : Flag F) : ∃ A, BasisOn (W t) A ∧ A 0 = vec (base t) ∧
    plucker F A = vec t ∧ turn (p t) A = q t :=
  basis_for (flag_pair t) (vec_ne (base t)) (vec_mem (base t)) (vec_ne t) (vec_mem t)

def frame (t : Flag F) := (frame_at t).choose

theorem frame_spec (t : Flag F) : BasisOn (W t) (frame t) ∧ frame t 0 = vec (base t) ∧
    plucker F (frame t) = vec t ∧ turn (p t) (frame t) = q t :=
  (frame_at t).choose_spec

theorem oriented (F : Type*) [Field F] : Volume (flags F) W frame p q x z u v w := by
  refine of_plucker flag_pair (fun t => (frame_spec t).1) (fun t => (frame_spec t).2.2.2)
    p_reg q_reg ?_ ?_ det
  · intro t
    have hu := ((lines F).over_base (basis₂ F) planes).vector (y := t) (a₃_reg (base t))
    exact hu.congr (Eventually.of_forall fun y => (frame_spec y).2.1.symm)
  intro t
  rw [plane_degree]
  exact ((lines F).over_vec (basis₂ F) planes t).congr
    (Eventually.of_forall fun y => (frame_spec y).2.2.1.symm)

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert

module

public import OctonionRank.RankTwenty.OrbitMarker

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

variable {y : Γ}
namespace CyclicTest

structure Moves (r : Γ →+ Γ) (x z u v w d : Γ) : Prop where
  fst : r x = z
  snd : r z = nextX x d
  wt : r d = nextD x z d
  a : r u = u+d
  b : r v = v+d
  c : r w = w+d

variable {r : Γ →+ Γ}

namespace Moves
variable (h : Moves r x z u v w d)
include h

theorem relative_map : send r (relative u v w) = relative u v w := by
  simp only [relative,relTest,← line_sub,loss_line,map_mul,map_pow,send_gap,map_sub,h.a,h.b,h.c,
    add_sub_add_right_eq_sub]

theorem marker_map :
    send r (marker x z u v w) = marker z (nextX x d) (u+d) (v+d) (w+d) := by
  simp only [marker_eq,kernelTest,fourSum,testLine,← line_sub,line_val,map_mul,map_add,map_sub,
    map_neg,map_ofNat,map_one,map_pow,send_t,send_gap,h.fst,h.snd,h.a,h.b,h.c]

theorem include_map (p : Twists L) :
    send r (send (include3 x z d) p) = send (include3 z (nextX x d) (nextD x z d)) p := by
  induction p using twists_induction with
  | line g =>
    simp only [send_t,include3,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add,map_zsmul,h.fst,h.snd,h.wt]
  | add _ _ ih ih' => rw [map_add,map_add,map_add,ih,ih']
  | scalar c _ ih => rw [map_smul,map_smul,map_smul,ih]

theorem restrict (T : Index Γ) :
    twist (relative u v w) (subst r T) = subst r (twist (relative u v w) T) := by
  apply LinearMap.ext
  intro p
  rw [twist_apply,subst_apply,subst_apply,twist_apply,map_mul,h.relative_map]

end Moves

/-- Translation on the other orientation of a pair. -/
def turn (r : Γ →+ Γ) (g : Γ) (T : Index Γ) := subst r (twist (t g) T)

theorem turn_add (r : Γ →+ Γ) (g : Γ) (T S : Index Γ) :
    turn r g (T+S) = turn r g T + turn r g S := rfl

theorem Moves.turn_rel (h : Moves r x z u v w d) (g : Γ) (T : Index Γ) :
    twist (relative u v w) (turn r g T) = turn r g (twist (relative u v w) T) := by
  rw [turn,turn,h.restrict,← twist_mul,mul_comm,twist_mul]

end CyclicTest

end
end OctonionRank.RankTwenty.Hilbert

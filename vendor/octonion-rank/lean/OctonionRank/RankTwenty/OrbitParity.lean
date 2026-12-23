module

public import OctonionRank.RankTwenty.IntegralIndex
public import OctonionRank.RankTwenty.MatchIndex

@[expose] public section

namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

variable {y : Γ}
namespace CyclicTest

theorem restrict_char (c : Characters (gap x) (gap z) (gap d) T S) :
    Characters (gap e) (gap f) (gap j) (subst (include3 x z d) T) (subst (include3 x z d) S) := by
  constructor
  · intro r
    simp only [subst_apply,denom,numer,map_mul,map_add,map_sub,map_one,map_pow,map_ofNat,
      send_gap,include_e,include_f,include_j]
    exact c.match_eq _
  · intro r
    simp only [subst_apply,dualDenom,dualNumer,map_mul,map_add,map_sub,map_one,map_pow,map_ofNat,
      send_gap,include_e,include_f,include_j]
    exact c.dual_eq _
  intro r
  simp only [subst_apply,projective,projPart,map_mul,map_add,map_sub,map_one,map_pow,map_ofNat,
    send_gap,include_e,include_f]
  exact c.bundle_eq _

theorem t_mem (g : Γ) : t g - 1 ∈ difIdeal Γ := by
  simpa [gap] using (difIdeal Γ).neg_mem (gap_mem g)

theorem parity {T' S' : Index L} {r s : L} (c : Characters (gap e) (gap f) (gap j) (T := (T' : Index L)) (H := S'))
    (hT : Poly T') (hS : Poly S') (iT : Whole T') (iS : Whole S')
    (h : ∀ a ∈ difIdeal L ^ 4, T' a + T' (t r * send orbit a) = 0)
    (ho : OddValue (test (gap e) (gap f) T' S' 1 +
      opposite (gap (nextX e j)) (gap f) T' S' (t s))) : False := by
  refine obstruction c turns triple_gen (gap_mem _) (gap_nextX e j) h (t_mem r) ?_
    (t_mem s) hT hS ?_ ?_ ?_ ?_ ho
  · simp
  · change IntegralValue (S' 1 + T' (testLine (gap e) (gap f) * 1))
    rw [mul_one]
    exact int_add iS.one (iT.eval (IntTwist.test _ _))
  · exact iT.eval ((IntTwist.diff j).mul ((IntTwist.diff e).pow 2))
  · exact iT.eval (((IntTwist.diff j).pow 2).mul (IntTwist.diff e))
  exact iT.eval ((IntTwist.diff j).pow 3)

theorem int_rel (u v w : Γ) : IntTwist (relative u v w) := by
  rw [relative,relTest,← line_sub,← line_sub,loss_line,loss_line]
  exact ((IntTwist.diff _).pow _).mul (IntTwist.diff _)

theorem int_kernel (x z u v w : Γ) : IntTwist (kernelTest x z u v w) := by
  rw [kernelTest,fourSum,← line_sub]
  exact (((IntTwist.line u).add (IntTwist.line v)).add (IntTwist.line w)).add (IntTwist.line _)

end CyclicTest

end
end OctonionRank.RankTwenty.Hilbert

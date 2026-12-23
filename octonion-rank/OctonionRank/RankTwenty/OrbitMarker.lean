module

public import OctonionRank.RankTwenty.OrbitParity

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

variable {y : Γ}
namespace CyclicTest

def traced (T : Index Γ) (x z d : Γ) := subst (include3 x z d) T
def checkedH (T : Index Γ) (x z u v w d : Γ) :=
  traced (twist (kernelTest x z u v w) T) x z d

theorem test_value (T : Index Γ) (x z u v w d : Γ) :
    test (gap e) (gap f) (traced T x z d) (checkedH T x z u v w d) 1 =
      T (marker x z u v w) := by
  change checkedH T x z u v w d 1 + traced T x z d (testLine (gap e) (gap f) * 1) = _
  rw [marker_eq,map_add]
  simp only [checkedH,traced,subst_apply,twist_apply,mul_one,map_one,testLine,map_mul,map_sub,
    map_add,map_neg,map_ofNat,map_pow,send_gap,include_e,include_f]

theorem flip_value (s : PairIndex T x z u v w d (nextX x d)) (a : L) :
    opposite (gap (nextX e j)) (gap f) (traced T x z d) (checkedH T x z u v w d)
      (t (a-f-nextX e j)) =
    T (marker z (nextX x d) (u+d) (v+d) (w+d) * t (include3 x z d a)) := by
  have ht : t (include3 x z d a) =
      t z * t (nextX x d) * t (include3 x z d (a-f-nextX e j)) := by
    rw [← t_add,← t_add,map_sub,map_sub,include_f,include_nextX]
    congr 1
    abel
  rw [ht, s.opposite_value]
  simp only [opposite,checkedH,traced,subst_apply,twist_apply,oppositeLine,testLine,map_mul,
    map_add,map_sub,map_neg,map_one,map_pow,map_ofNat,send_gap,send_t,include_f,include_nextX]

theorem line_value (T : Index Γ) (x z d : Γ) (a : L) (r : Twists L) :
    traced T x z d (t a * send orbit r) =
    T (t (include3 x z d a) * send (include3 z (nextX x d) (nextD x z d)) r) := by
  rw [traced,subst_apply,map_mul,send_t,send_comp]

theorem obstruction_full (s : PairIndex T x z u v w d (nextX x d))
    (hp : Poly T) (hi : Whole T) (a : L)
    (hh : ∀ r ∈ difIdeal L ^ 4, T (send (include3 x z d) r) +
      T (t (include3 x z d a) * send (include3 z (nextX x d) (nextD x z d)) r) = 0)
    (ho : OddValue (T (marker x z u v w) +
      T (marker z (nextX x d) (u+d) (v+d) (w+d) * t (include3 x z d a)))) : False := by
  refine parity (r := a) (s := a-f-nextX e j) (restrict_char s.characters)
    (hp.subst _) ((hp.twist _).subst _) (hi.subst _) ((int_kernel _ _ _ _ _ _ hi).subst _) ?_ ?_
  · intro r hr
    exact (line_value T x z d a r).symm ▸ (hh r hr)
  rw [← test_value T x z u v w d,← flip_value s] at ho
  exact ho

end CyclicTest

end
end OctonionRank.RankTwenty.Hilbert

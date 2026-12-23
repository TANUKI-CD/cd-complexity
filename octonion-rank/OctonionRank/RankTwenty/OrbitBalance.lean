module

public import OctonionRank.RankTwenty.OrbitMap

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

variable {y : Γ}
namespace CyclicTest

variable {U V : Index Γ} {a b : Γ} {p q : ℚ} {r : Γ →+ Γ}

/-- A correction can be discarded if all line tests of order four
and the primitive test vanish after the relative difference. -/
structure Tested (T : Index Γ) (x z u v w : Γ) (q : ℚ) : Prop where
  order : Order (twist (relative u v w) T) 4
  number : twist (relative u v w) T (marker x z u v w) = q

theorem Tested.add (h : Tested T x z u v w p) (g : Tested S x z u v w q) :
    Tested (T+S) x z u v w (p+q) :=
  ⟨h.order.add g.order,congrArg₂ (· + ·) h.number g.number⟩

theorem Tested.sub (h : Tested T x z u v w p) (g : Tested S x z u v w q) :
    Tested (T-S) x z u v w (p-q) :=
  ⟨h.order.sub g.order,congrArg₂ (· - ·) h.number g.number⟩

theorem tested_free (h : FreeIndex T x z u v w d) :
    Tested (twist (rows u v w d) T) x z u v w (-1761) := by
  have he : twist (relative u v w) (twist (rows u v w d) T) =
      twist (rows u v w d * relative u v w) T := by rw [← twist_mul,mul_comm]
  exact ⟨he.symm ▸ h.order,by rw [he,h.number]⟩

theorem tested_small (h : SpinIndex T x z u v w) (ho : Order T 6) :
    Tested T x z u v w 0 := by
  refine ⟨(ho.mono (by decide : 6 ≤ 4+3)).drop (relative_mem _ _ _),?_⟩
  have e := h.mark_relative ho
  rw [twist_mul] at e
  have hh := LinearMap.congr_fun e 1
  simpa using hh

theorem tested_remainder (h : Tested T x z u v w p) (g : Tested (T-S) x z u v w 0) :
    Tested S x z u v w p := by
  simpa only [sub_sub_cancel,sub_zero] using h.sub g

theorem tested_extend (h : Tested T x z u v w p) (g : Tested (S-T) x z u v w 0) :
    Tested S x z u v w p := by
  simpa only [add_sub_cancel,add_zero] using h.add g

theorem tested_pair (h : PairIndex (twist (relative u v w) T) x z u v w d (nextX x d))
    (hp : Poly T) (hi : Whole T) (m : Moves r x z u v w d) (a : L)
    (ht : Tested (T+turn r (include3 x z d a) T) x z u v w p) (ho : OddValue p) : False := by
  obtain ⟨h₁,h₂⟩ := ht
  rw [twist_add,m.turn_rel] at h₁ h₂
  refine obstruction_full h (hp.twist _) (int_rel _ _ _ _ hi) a ?_ ?_
  · intro q hq
    have e := h₁.subst (include3 x z d) q hq
    rw [subst_apply,LinearMap.add_apply,turn,subst_apply,twist_apply (t _),m.include_map] at e
    exact e
  rw [LinearMap.add_apply,turn,subst_apply,twist_apply (t _),m.marker_map,
    mul_comm (t _)] at h₂
  rwa [h₂]

end CyclicTest

end
end OctonionRank.RankTwenty.Hilbert

module

public import OctonionRank.RankTwenty.OrbitBalance

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

variable {y : Γ}
namespace CyclicTest

variable {U V : Index Γ} {r : Γ →+ Γ}

theorem cycle (hT : Poly T) (hS : Poly S) (hU : Poly U)
    (iT : Whole T) (iS : Whole S) (iU : Whole U)
    (m : Moves r x z u v w d) (a : L)
    (h : PairIndex (twist (relative u v w) (T+S+U)) x z u v w d (nextX x d))
    (h₁ : Tested (T+turn r (include3 x z d a) U) x z u v w (-1761))
    (h₂ : Tested (S+turn r (include3 x z d a) T) x z u v w (-1761))
    (h₃ : Tested (U+turn r (include3 x z d a) S) x z u v w (-1761)) : False := by
  have hh := (h₁.add h₂).add h₃
  have he (g : Γ) :
      T + turn r g U + (S + turn r g T) + (U + turn r g S) =
        T + S + U + turn r g (T + S + U) := by
    rw [turn_add,turn_add]
    abel
  rw [he] at hh
  exact tested_pair h ((hT.add hS).add hU) ((iT.add iS).add iU) m a hh ⟨-2642,by norm_num⟩

theorem balance (f : FreeIndex V x z u v w d) (r : Γ →+ Γ) (g : Γ)
    (h : Tested (twist (rows u v w d) V - (T-S)) x z u v w 0)
    (e : Tested (S + turn r g U) x z u v w 0) :
    Tested (T + turn r g U) x z u v w (-1761) := by
  have he := (tested_remainder (tested_free f) h).add e
  rwa [← add_assoc,sub_add_cancel,add_zero] at he

end CyclicTest

end
end OctonionRank.RankTwenty.Hilbert

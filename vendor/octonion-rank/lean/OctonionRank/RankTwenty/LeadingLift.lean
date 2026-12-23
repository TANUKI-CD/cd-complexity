module

public import OctonionRank.RankTwenty.LeadingPower

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Leading
variable {T S R : Index (Degrees ι)} {g a b : Degrees ι} {n k : ℕ} {s : ℚ}

variable {w : List (Degrees ι × ℕ)}

variable {U : Index (Degrees (More ι))} {m : ℤ}

theorem shape_append {l r : List (Γ × ℕ)} {P : Index Γ}
    (h : Shape P l) (hh : Shape (twist (product l) P) r) : Shape P (l ++ r) := by
  induction l generalizing P with
  | nil => simpa [product] using hh
  | cons a l ih =>
    obtain ⟨a,k⟩ := a
    rw [Shape] at h
    rw [product_cons,twist_mul] at hh
    rw [List.cons_append,Shape]
    exact ⟨h.1,ih h.2 hh⟩

theorem top_append {l : List (Degrees ι × ℕ)} (hp : Poly T)
    (hw : Positive w) (h : Shape T w) (hh : Top (twist (product w) T) l s) :
    Top T (w ++ l) s := by
  refine ⟨hp,fun p ht => (List.mem_append.mp ht).elim (hw p) (hh.positive p),shape_append h hh.shape,?_⟩
  rw [product_append,mul_comm,twist_mul]
  exact hh.fixed

def grow (w : List (Degrees ι × ℕ)) (r : ℕ) := lift w ++ [(fiberDeg ι,r)]

theorem top_grow (F : Type*) [Field F] [Infinite F] [Finite ι] [DecidableEq ι] {r : ℕ}
    (hw : Positive w) (hp : Poly U)
    (h : ∀ᶠ m in atTop, Top (level U m) w ((powerSize F (r+1) m : ℚ)*s)) :
    Top U (grow w r) s := by
  apply top_append hp (lift_positive hw) (lift_shape hp (h.mono fun _ ht => ht.shape))
  rw [fiber_axis,← add_zero s]
  apply size_shape F (.inr ()) r s 0 (hp.twist _)
  apply level_eventually
  filter_upwards [h] with m hm g
  rw [← level_value,lift_product,level_twist,hm.fixed]
  change _ = twoSizes F (r+1) m s 0
  rw [twoSizes,mul_zero,add_zero]

end Leading

end
end OctonionRank.RankTwenty.Hilbert

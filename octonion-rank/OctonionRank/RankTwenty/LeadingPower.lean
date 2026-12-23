module

public import OctonionRank.RankTwenty.LeadingLevel

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Leading
variable {T S R : Index (Degrees ι)} {g a b : Degrees ι} {n k : ℕ} {s : ℚ}

variable {w : List (Degrees ι × ℕ)}

variable {U : Index (Degrees (More ι))} {m : ℤ}

theorem fixed_of_eventual [Finite ι] (hp : Poly T) (h : ∀ᶠ x in atTop, value T x = s) :
    Fixed T s := by
  have he : twist (gap 1) T = 0 := by
    apply poly_zero (hp.twist _)
    filter_upwards [h,tail_subst h 1] with x hx hh
    rw [value_gap,hx,hh,sub_self]
  apply step_down (P := fun x => value T x = s) h
  intro x hx
  rw [advance (f := T),hx,he]
  exact sub_zero _

theorem Fixed.next (h : Fixed T s) (a : Degrees ι) : twist (gap a) T = 0 := by
  apply index_ext
  intro x
  rw [value_gap,h,h,sub_self]
  rfl

variable (F : Type*) [Field F] [Infinite F]

def twoSizes (F : Type*) [Field F] (r : ℕ) (m : ℤ) (u v : ℚ) :=
  (powerSize F r m : ℚ) * u + (powerSize F r (m-1) : ℚ) * v

theorem twoSizes_step (r : ℕ) (m : ℤ) (u v : ℚ) :
    twoSizes F (r+1) m u v - twoSizes F (r+1) (m-1) u v = twoSizes F r m u v := by
  unfold twoSizes
  have h := powerSize_succ F r m
  have k := powerSize_succ F r (m-1)
  calc
    _ = ((powerSize F r m : ℚ) + powerSize F (r+1) (m-1)) * u +
        ((powerSize F r (m-1) : ℚ) + powerSize F (r+1) (m-1-1)) * v -
        ((powerSize F (r+1) (m-1) : ℚ) * u + powerSize F (r+1) (m-1-1) * v) := by
          rw [← Nat.cast_add,← Nat.cast_add,← h,← k]
    _ = _ := by ring

variable [Finite ι] [DecidableEq ι]

theorem size_fixed (i : ι) (r : ℕ) (u v : ℚ) (hp : Poly T)
    (h : ∀ᶠ a in atTop, value T a = twoSizes F (r+1) (a i) u v) :
    Fixed (twist (gap (axis i)^r) T) (u+v) := by
  induction r generalizing T with
  | zero =>
    rw [pow_zero,twist_one]
    apply fixed_of_eventual hp
    filter_upwards [h,eventually_ge_atTop (axis i)] with a ha he
    have hh : (1:ℤ) ≤ a i := by simpa [axis] using he i
    rw [ha,twoSizes,powerSize_one F (by omega),powerSize_one F (by omega)]
    simp
  | succ r ih =>
    rw [pow_succ,twist_mul]
    apply ih (hp.twist _)
    filter_upwards [h,tail_subst h (axis i)] with a ha ht
    rw [value_gap,ha,ht,Pi.sub_apply,axis,Pi.single_eq_same,twoSizes_step]

theorem size_shape (i : ι) (r : ℕ) (u v : ℚ) (hp : Poly T)
    (h : ∀ᶠ a in atTop, value T a = twoSizes F (r+1) (a i) u v) :
    Top T [(axis i,r)] (u+v) := by
  have he := size_fixed F i r u v hp h
  refine ⟨hp,?_,?_,?_⟩
  · intro p h
    obtain rfl := List.mem_singleton.mp h
    intro j
    simp [axis,Pi.single_apply]
    split <;> norm_num
  · rw [Shape,pow_succ',twist_mul,he.next]
    exact ⟨rfl,trivial⟩
  simpa [product] using he

end Leading

end
end OctonionRank.RankTwenty.Hilbert

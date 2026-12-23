module

public import OctonionRank.RankTwenty.OrbitTurn

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

def Whole (T : Index Γ) : Prop := ∀ g, IntegralValue (value T g)
def IntTwist (a : Twists Γ) : Prop := ∀ (T : Index Γ), Whole T → Whole (twist a T)

theorem int_add {r s : ℚ} (hr : IntegralValue r) (hs : IntegralValue s) :
    IntegralValue (r+s) := by
  obtain ⟨i,rfl⟩ := hr
  obtain ⟨j,rfl⟩ := hs
  exact ⟨i+j,by simp⟩

namespace Whole

theorem zero : Whole (0 : Index Γ) := by intro g; exact ⟨0,by simp [value]⟩

theorem add (h : Whole T) (h' : Whole S) : Whole (T+S) := fun g => int_add (h g) (h' g)
theorem sub (h : Whole T) (h' : Whole S) : Whole (T-S) := fun g => int_sub (h g) (h' g)
theorem subst (h : Whole T) (f : Δ →+ Γ) : Whole (subst f T) := by
  intro g
  rw [value_subst]
  exact h _

theorem shift (h : Whole T) (g : Γ) : Whole (twist (t g) T) := by
  intro a
  rw [value_shift]
  exact h _

theorem one (h : Whole T) : IntegralValue (T 1) := by simpa [value] using h 0

theorem eval (h : Whole T) (ha : IntTwist a) : IntegralValue (T a) := by
  simpa using (ha _ h).one

end Whole

namespace IntTwist

theorem one : IntTwist (1 : Twists Γ) := by intro T h; rwa [twist_one]
theorem line (g : Γ) : IntTwist (t g) := fun _ h => Whole.shift h g

theorem add (ha : IntTwist a) (hb : IntTwist b) : IntTwist (a+b) := by
  intro T h g
  rw [value,twist_apply,add_mul,map_add]
  exact int_add (ha _ h g) (hb _ h g)

theorem sub (ha : IntTwist a) (hb : IntTwist b) : IntTwist (a-b) := by
  intro T h g
  rw [value,twist_apply,sub_mul,map_sub]
  exact int_sub (ha _ h g) (hb _ h g)

theorem neg (ha : IntTwist a) : IntTwist (-a) := by
  simpa using (one.sub one).sub ha

theorem mul (ha : IntTwist a) (hb : IntTwist b) : IntTwist (a*b) := by
  intro T h
  rw [twist_mul]
  exact ha _ (hb _ h)

theorem pow (ha : IntTwist a) (k : ℕ) : IntTwist (a^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one
  | succ k ih => rw [pow_succ]; exact ih.mul ha

theorem diff (g : Γ) : IntTwist (gap g) := one.sub (line g)

theorem test (x z : Γ) : IntTwist (testLine (gap x) (gap z)) := by
  have h : IntTwist (4 : Twists Γ) := by
    have hh := (one (Γ := Γ)).add one
    convert hh.add hh using 1
    norm_num
  rw [testLine,show 1-gap z = t z by simp [gap]]
  exact ((((one.neg.sub (h.mul (line z))).add ((line z).pow 2)).add
    ((diff z).pow 3))).sub ((diff x).mul ((diff z).pow 2))

end IntTwist

end
end OctonionRank.RankTwenty.Hilbert

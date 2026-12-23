module

public import OctonionRank.RankTwenty.LeadingShape

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Leading
variable {T S R : Index (Degrees ι)} {g a b : Degrees ι} {n k : ℕ} {s : ℚ}

variable {w : List (Degrees ι × ℕ)}

def Fixed (T : Index Γ) (c : ℚ) := ∀ x, value T x = c

structure Top (T : Index (Degrees ι)) (w : List (Degrees ι × ℕ)) (c : ℚ) : Prop where
  poly : Poly T
  positive : Positive w
  shape : Shape T w
  fixed : Fixed (twist (product w) T) c

theorem twist_scale (s : ℚ) (p : Twists Γ) (T : Index Γ) :
    twist p (s • T) = s • twist p T := rfl

theorem scale_shape {L : List (Γ × ℕ)} {U : Index Γ} (h : Shape U L) (s : ℚ) :
    Shape (s • U) L := by
  induction L generalizing U with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨a,n⟩ := p
    rw [Shape] at h ⊢
    rw [twist_scale,twist_scale,h.1,smul_zero]
    exact ⟨rfl,ih h.2⟩

theorem commute (a b : Twists Γ) (T : Index Γ) :
    twist a (twist b T) = twist b (twist a T) := by rw [← twist_mul,mul_comm,twist_mul]

theorem twist_shape {L : List (Γ × ℕ)} {U : Index Γ} (h : Shape U L) (p : Twists Γ) :
    Shape (twist p U) L := by
  induction L generalizing U with
  | nil => trivial
  | cons u L ih =>
    obtain ⟨a,n⟩ := u
    rw [Shape] at h ⊢
    rw [commute _ p,commute _ p,h.1]
    exact ⟨rfl,ih h.2⟩

theorem Top.scale (h : Top T w s) (c : ℚ) : Top (c • T) w (c*s) := by
  refine ⟨?_,h.positive,scale_shape h.shape c,fun x => ?_⟩
  · obtain ⟨n,hn⟩ := h.poly
    exact ⟨n,fun r hr => by rw [LinearMap.smul_apply,hn r hr,smul_zero]⟩
  exact congrArg (c * ·) (h.fixed x)

theorem Top.shift (h : Top T w s) (a : Degrees ι) : Top (twist (t a) T) w s := by
  refine ⟨h.poly.twist _,h.positive,twist_shape h.shape _,fun x => ?_⟩
  rw [commute,value_shift]
  exact h.fixed (x-a)

theorem Top.of_bounds [Finite ι] (hs : Top S w s) (hr : Top R w s)
    (hp : Poly T) (h₁ : Bound S T) (h₂ : Bound T R) : Top T w s := by
  obtain ⟨ht,hl,hu⟩ := squeeze hp h₁ h₂ hs.positive hs.shape hr.shape
  have he : twist (product w) T = twist (product w) S := by
    apply (hp.twist _).unique (hs.poly.twist _)
    filter_upwards [hl,hu] with x h h'
    rw [value_sub,sub_eq_zero]
    exact le_antisymm (h'.trans ((hr.fixed x).trans (hs.fixed x).symm).le) h
  exact ⟨hp,hs.positive,ht,he.symm ▸ hs.fixed⟩

theorem Top.sandwich [Finite ι] (hs : Top S w s) (c : ℚ) (hp : Poly T)
    (h : ∀ᶠ x in atTop, c * value S x ≤ value T x ∧ value T x ≤ c * value S (x+g)) :
    Top T w (c*s) := by
  apply (hs.scale c).of_bounds ((hs.shift (-g)).scale c) hp (h.mono fun _ he => he.1)
  apply h.mono
  intro x hx
  change value T x ≤ c * value (twist (t (-g)) S) x
  rw [value_shift,sub_neg_eq_add]; exact hx.2

end Leading

end
end OctonionRank.RankTwenty.Hilbert

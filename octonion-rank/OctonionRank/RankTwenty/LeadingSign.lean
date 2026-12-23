module

public import OctonionRank.RankTwenty.PowerLower
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Leading
variable {T S R : Index (Degrees ι)} {g a b : Degrees ι} {n k : ℕ} {s : ℚ}

def Bound (S T : Index (Degrees ι)) :=
  ∀ᶠ x in atTop, value S x ≤ value T x

def Below (T : Index (Degrees ι)) (a b : Degrees ι) :=
  ∃ x ≥ b, ∃ c : ℚ, c < 0 ∧ ∀ t : ℕ, value T (x+t • a) ≤ c

theorem accumulate (f : ℕ → ℚ) (c : ℚ) (h : ∀ i, f (i+1) - f i ≤ c) (t : ℕ) :
    f t ≤ f 0 + t*c := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.cast_succ]; linarith [h t]

theorem Below.integrate (ha : 0 ≤ a) (h : Below (twist (gap a) T) a b) :
    Below T a b := by
  obtain ⟨x,hx,c,hc,ht⟩ := h
  let f := fun t : ℕ => value T (x+t • a)
  have hd (i : ℕ) : f (i+1) - f i ≤ c := by
    have he := ht (i+1)
    rw [value_gap,succ_nsmul,← add_assoc,add_sub_cancel_right] at he
    dsimp [f]
    rwa [succ_nsmul,← add_assoc]
  obtain ⟨d,hd'⟩ := exists_nat_gt (f 0 / (-c))
  have hne := (div_lt_iff₀ (neg_pos.mpr hc)).mp hd'
  refine ⟨x+d • a,hx.trans (le_add_of_nonneg_right (nsmul_nonneg ha _)),f 0+d*c,by linarith,?_⟩
  intro t
  rw [add_assoc,← add_smul]
  have hn := accumulate f c hd (d+t)
  rw [Nat.cast_add,add_mul] at hn
  exact hn.trans (by linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) t) hc.le])

theorem Below.descend (ha : 0 ≤ a) (h : Below (twist (gap a^n) T) a b) :
    Below T a b := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',twist_mul] at h
    exact ih (h.integrate ha)

theorem along_const (he : twist (gap a) T = 0) (x : Degrees ι) (t : ℕ) :
    value T (x+t • a) = value T x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : value (twist (gap a) T) (x+(t+1) • a) = 0 := by rw [he]; rfl
    rw [value_gap,succ_nsmul,← add_assoc,add_sub_cancel_right,ih,sub_eq_zero] at ht
    rwa [succ_nsmul,← add_assoc]

theorem sign (ha : 0 ≤ a) (hs : ∀ᶠ x in atTop, 0 ≤ value T x)
    (he : twist (gap a^(n+1)) T = 0) :
    ∀ᶠ x in atTop, 0 ≤ value (twist (gap a^n) T) x := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp hs
  rw [pow_succ',twist_mul] at he
  refine eventually_atTop.mpr ⟨b,fun x hx => ?_⟩
  by_contra! hn
  have hd : Below (twist (gap a^n) T) a b :=
    ⟨x,hx,_,hn,fun t => (along_const he x t).le⟩
  obtain ⟨y,hy,c,hc,ht⟩ := hd.descend ha
  have hh := ht 0
  rw [zero_smul,add_zero] at hh
  exact hc.not_ge ((hb y hy).trans hh)

theorem Bound.step (h : Bound S T) (ha : 0 ≤ a) (hs : twist (gap a^(n+1)) S = 0)
    (ht : twist (gap a^(n+1)) T = 0) : Bound (twist (gap a^n) S) (twist (gap a^n) T) := by
  have hh := sign (T := T-S) (n := n) ha (h.mono fun _ he => sub_nonneg.mpr he)
    (by rw [twist_sub,ht,hs,sub_self])
  exact hh.mono fun _ he => sub_nonneg.mp he

end Leading

end
end OctonionRank.RankTwenty.Hilbert

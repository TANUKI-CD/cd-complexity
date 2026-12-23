module

public import OctonionRank.RankTwenty.TailExtension

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]
variable {T S : Index (Degrees ι)} {p q : Twists (Degrees ι)} {n k : ℕ}


structure Extension (T S : Index (Degrees ι)) : Prop where
  tail : TailZero (S-T)
  poly : Poly S

theorem extend_order [Finite ι] (h : difIdeal (Degrees ι)^n ≤ tailIdeal T) :
    ∃ S, TailZero (S-T) ∧ Kills (difIdeal (Degrees ι)) S n := by
  obtain ⟨S,hs,hS⟩ := extend_diagonal (h (pow_gap_mem 1 n))
  refine ⟨S,hs,?_⟩
  intro p hp
  have he := mem_tailIdeal.mp (tail_mem_sub (h hp) hs)
  have hh : twist (gap 1 ^ n) (twist p S) = 0 := by
    rw [← twist_mul,mul_comm,twist_mul,hS]
    exact LinearMap.ext fun _ => rfl
  have eq := diagonal_unique he hh
  simpa using LinearMap.congr_fun eq 1

theorem extend_of_axes [Finite ι] [DecidableEq ι]
    (h : ∀ i, ∃ n : ℕ, gap (axis i)^n ∈ tailIdeal T) : ∃ S, Extension T S := by
  obtain ⟨n,hn⟩ := tail_order h
  obtain ⟨S,hs,hh⟩ := extend_order hn
  exact ⟨S,hs,n,hh⟩

theorem Extension.unique [Finite ι] {U : Index (Degrees ι)}
    (hs : Extension T S) (hu : Extension T U) : S = U := by
  apply hs.poly.unique hu.poly
  unfold TailZero
  filter_upwards [hs.tail,hu.tail] with a ha hb
  change value S a - value T a = 0 at ha
  change value U a - value T a = 0 at hb
  change value S a - value U a = 0
  rw [sub_eq_zero.mp ha,sub_eq_zero.mp hb,sub_self]

theorem Extension.agree (h : Extension T S) :
    ∀ᶠ a in atTop, value S a = value T a :=
  h.tail.mono fun _ ha => sub_eq_zero.mp ha

def series (f : Γ → ℤ) := ofFun fun a => (f a : ℚ)

@[simp] theorem series_value (f : Γ → ℤ) (a : Γ) : value (series f) a = (f a : ℚ) :=
  value_ofFun _ _

theorem Extension.integral [Finite ι] {f : Degrees ι → ℤ} (h : Extension (series f) S) :
    ∀ a, IntegralValue (value S a) := by
  apply h.poly.integral
  filter_upwards [h.agree] with a ha
  exact ⟨f a,ha.trans (series_value _ _)⟩

theorem series_diff (f : Γ → ℤ) (a : Γ) :
    series (diff a f) = twist (gap a) (series f) := by
  apply index_ext
  intro b
  rw [value_gap,series_value,series_value,series_value,diff,Int.cast_sub]

def prodGap (w : List Γ) := (w.map gap).prod

@[simp] theorem prodGap_cons (a : Γ) (w : List Γ) :
    prodGap (a :: w) = gap a * prodGap w := rfl

theorem series_diffs (f : Γ → ℤ) (w : List Γ) :
    series (diffs w f) = twist (prodGap w) (series f) := by
  induction w generalizing f with
  | nil => exact (twist_one _).symm
  | cons a w ih =>
    rw [diffs,ih,series_diff,prodGap_cons,mul_comm,twist_mul]

end
end OctonionRank.RankTwenty.Hilbert

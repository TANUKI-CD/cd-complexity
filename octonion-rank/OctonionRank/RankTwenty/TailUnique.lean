module

public import OctonionRank.RankTwenty.HilbertTail

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]
variable {T S : Index (Degrees ι)} {p q : Twists (Degrees ι)} {n k : ℕ}


theorem step_down [Finite ι] {P : Degrees ι → Prop}
    (hp : ∀ᶠ a in atTop, P a) (h : ∀ a, P a → P (a-1)) (a : Degrees ι) : P a := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp hp
  obtain ⟨n,hn⟩ := diagonal_large a b
  have h' : P (a+n • (1 : Degrees ι)) := hb _ hn
  clear hn
  induction n with
  | zero => simpa using h'
  | succ n ih =>
    apply ih
    simpa [succ_nsmul,← add_assoc] using h _ h'

theorem int_sub {a b : ℚ} (ha : IntegralValue a) (hb : IntegralValue b) :
    IntegralValue (a-b) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m-n,by rw [Int.cast_sub]⟩

theorem advance {f : Index (Degrees ι)} (a : Degrees ι) :
    value f (a-1) = value f a - value (twist (gap 1) f) a := by rw [value_gap,sub_sub_cancel]

theorem diag_step (T : Index (Degrees ι)) (n : ℕ) :
    twist (gap 1 ^ n) (twist (gap 1) T) = twist (gap 1 ^ (n+1)) T := by
  rw [pow_succ,twist_mul]

theorem diagonal_propagate [Finite ι] (P : ℚ → Prop) (h₀ : P 0)
    (hs : ∀ a b, P a → P b → P (a-b)) (ht : ∀ᶠ a in atTop, P (value T a))
    (e : twist (gap 1 ^ n) T = 0) : ∀ a, P (value T a) := by
  induction n generalizing T with
  | zero =>
    rw [pow_zero,twist_one] at e
    intro a
    rw [e]
    exact h₀
  | succ n ih =>
    have hm : ∀ᶠ a in atTop, P (value (twist (gap 1) T) a) := by
      filter_upwards [ht,tail_subst ht 1] with a h h'
      rw [value_gap]
      exact hs _ _ h h'
    have h' := ih hm (by rwa [diag_step])
    apply step_down (P := fun a => P (value T a)) ht
    intro a ha
    rw [advance (f := T) a]
    exact hs _ _ ha (h' a)

theorem poly_twist_zero {T : Index Γ} (h : Kills (difIdeal Γ) T n)
    (p : Twists Γ) (hp : p ∈ difIdeal Γ^n) : twist p T = 0 :=
  LinearMap.ext fun r => h _ (Ideal.mul_mem_right r _ hp)

theorem diagonal_unique [Finite ι] (ht : TailZero T) (he : twist (gap 1 ^ n) T = 0) :
    T = 0 := index_ext (diagonal_propagate (fun x => x = 0) rfl
      (by rintro _ _ rfl rfl; simp) ht he)

theorem Poly.integral [Finite ι] (hp : Poly T)
    (hi : ∀ᶠ a in atTop, IntegralValue (value T a)) : ∀ a, IntegralValue (value T a) := by
  obtain ⟨n,hn⟩ := hp
  exact diagonal_propagate IntegralValue ⟨0,by simp⟩
    (fun _ _ => int_sub) hi (poly_twist_zero hn _ (pow_gap_mem 1 n))

theorem Poly.unique [Finite ι] (hp : Poly T) (hs : Poly S) (he : TailZero (T-S)) :
    T = S := by
  obtain ⟨n,hn⟩ := hp.sub hs
  exact sub_eq_zero.mp (diagonal_unique he (poly_twist_zero hn _ (pow_gap_mem 1 n)))

end
end OctonionRank.RankTwenty.Hilbert

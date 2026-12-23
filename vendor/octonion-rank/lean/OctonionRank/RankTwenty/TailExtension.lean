module

public import OctonionRank.RankTwenty.TailUnique

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]
variable {T S : Index (Degrees ι)} {p q : Twists (Degrees ι)} {n k : ℕ}


def back (T S : Index (Degrees ι)) (a : Degrees ι) (n : ℕ) :=
  value T (a+n • (1 : Degrees ι)) - ∑ j ∈ Finset.range n, value S (a+(j+1) • 1)

theorem back_down (T S : Index (Degrees ι)) (a : Degrees ι) (n : ℕ) :
    back T S (a-1) (n+1) = back T S a n - value S a := by
  have e (j : ℕ) : a-1+(j+1) • (1 : Degrees ι) = a+j • 1 := by
    rw [succ_nsmul]
    abel
  rw [back,back,Finset.sum_range_succ']
  simp only [e,zero_smul,add_zero]
  ring

theorem back_step (T S : Index (Degrees ι)) (a : Degrees ι) (n : ℕ)
    (h : value (twist (gap 1) T) (a+(n+1) • 1) = value S (a+(n+1) • 1)) :
    back T S a (n+1) = back T S a n := by
  rw [value_gap,succ_nsmul,← add_assoc,add_sub_cancel_right] at h
  rw [back,back,Finset.sum_range_succ,succ_nsmul,← add_assoc,← h]
  ring

theorem back_equal {a b : Degrees ι}
    (h : ∀ r, b ≤ r → value (twist (gap 1) T) r = value S r)
    (hn : b ≤ a+n • 1) (hk : b ≤ a+k • 1) : back T S a n = back T S a k := by
  have hh (n : ℕ) (he : b ≤ a+n • 1) : ∀ j ≥ n, back T S a j = back T S a n := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      apply Eq.trans (back_step _ _ _ _ (h _ ?_)) ih
      exact he.trans (add_le_add le_rfl (nsmul_le_nsmul_left zero_le_one (by omega)))
  exact (hh _ hn _ (le_max_left n k)).symm.trans (hh _ hk _ (le_max_right n k))

theorem lift_difference [Finite ι] (he : TailZero (S - twist (gap 1) T)) :
    ∃ U, TailZero (U-T) ∧ twist (gap 1) U = S := by
  obtain ⟨b,hb⟩ := tail_iff.mp he
  have hh (r) (hr : b ≤ r) : value (twist (gap 1) T) r = value S r :=
    (sub_eq_zero.mp (hb r hr)).symm
  choose f hf using fun a => diagonal_large a b
  let U := ofFun fun a => back T S a (f a)
  have hu (a) (n : ℕ) (hn : b ≤ a+n • 1) : value U a = back T S a n := by
    unfold U
    rw [value_ofFun]
    exact back_equal hh (hf a) hn
  refine ⟨U, tail_iff.mpr ⟨b,?_⟩, index_ext ?_⟩
  · intro a ha
    change value U a - value T a = 0
    rw [hu a 0 (by simpa)]
    simp [back]
  intro a
  rw [value_gap,hu _ _ (hf a),hu (a-1) (f a+1) (by
    rw [succ_nsmul,show a-1+(f a • 1+1) = a+f a • 1 by abel]
    exact hf a),back_down]
  ring

theorem extend_diagonal [Finite ι] (h : gap 1 ^ n ∈ tailIdeal T) :
    ∃ S, TailZero (S-T) ∧ twist (gap 1 ^ n) S = 0 := by
  induction n generalizing T with
  | zero =>
    rw [mem_tailIdeal,pow_zero,twist_one] at h
    refine ⟨0,?_,by rw [pow_zero,twist_one]⟩
    unfold TailZero at *
    filter_upwards [h] with a ha
    change (0:ℚ) - value T a = 0
    rw [ha,sub_zero]
  | succ n ih =>
    rw [mem_tailIdeal,← diag_step,← mem_tailIdeal] at h
    obtain ⟨U,hu,e⟩ := ih h
    obtain ⟨S,hs,h'⟩ := lift_difference hu
    exact ⟨S,hs,by rwa [← diag_step,h']⟩

end
end OctonionRank.RankTwenty.Hilbert

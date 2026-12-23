module

public import OctonionRank.RankTwenty.InitialRules

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

theorem span_power_step (h : J ≤ Ideal.span {a} ⊔ I)
    (ha : a ∈ J) (n : ℕ) :
    J^(n+1) ≤ Ideal.span {a^(n+1)} ⊔ I*J^n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ J (n+1)]
    refine (mul_le_mul_left ih J).trans ?_
    rw [Ideal.sup_mul]
    apply sup_le
    · refine (mul_le_mul_right h _).trans ?_
      rw [Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton,← pow_succ]
      refine sup_le le_sup_left (le_trans ?_ le_sup_right)
      rw [mul_comm]
      gcongr
      exact (Ideal.span_singleton_le_iff_mem _).mpr (mono_pow ha _)
    rw [mul_assoc,← pow_succ]
    exact le_sup_right

theorem monic_nil (h : J ≤ Ideal.span {a} ⊔ I)
    (ha : a ∈ J) (he : a^(m+1) ∈ I*J^m) (hi : I^n = ⊥) :
    J^(m+n) = ⊥ := by
  have hh : J^(m+1) ≤ I*J^m := (span_power_step h ha _).trans
    (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr he) le_rfl)
  have ht (r : ℕ) : J^(m+r) ≤ I^r*J^m := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← add_assoc,pow_succ,pow_succ I]
      apply (mul_le_mul_left ih J).trans
      rw [mul_assoc,mul_assoc,← pow_succ]
      gcongr
  exact eq_bot_iff.mpr (by simpa [hi] using ht n)

theorem power_pair (h : J ≤ Ideal.span {a,b})
    (hv : ∀ i j : ℕ, i+j = n → a^i*b^j = 0) : J^n = ⊥ := by
  have hl (m : ℕ) (r : R) (hr : r ∈ J^m)
      (x : R) (he : ∀ i j : ℕ, i+j = m → x*(a^i*b^j) = 0) : x*r = 0 := by
    induction m generalizing r x with
    | zero =>
      rw [show x = 0 by simpa using he 0 0 rfl,zero_mul]
    | succ m ih =>
      rw [pow_succ'] at hr
      refine Submodule.mul_induction_on (C := fun r => x*r = 0) hr ?_
        (fun p q hp hq => by rw [mul_add,hp,hq,add_zero])
      intro y hy z hz
      refine Submodule.span_induction (p := fun y _ => x*(y*z) = 0) ?_
        (by simp) ?_ ?_ (h hy)
      · intro y hy
        rw [← mul_assoc]
        apply ih z hz
        intro i j hij
        rcases hy with rfl | h'
        · rw [mul_assoc,← mul_assoc y,← pow_succ']
          exact he _ _ (by omega)
        obtain rfl := Set.mem_singleton_iff.mp h'
        rw [mul_assoc,mul_left_comm y,← pow_succ']
        exact he _ _ (by omega)
      · intro u v _ _ hu hv
        rw [add_mul,mul_add,hu,hv,add_zero]
      · intro c u _ hu
        rw [smul_eq_mul,mul_assoc,mul_left_comm x,hu,mul_zero]
  exact eq_bot_iff.mpr fun x hx => by simpa using hl n x hx 1 (by simpa)

end
end OctonionRank.RankTwenty.Initial

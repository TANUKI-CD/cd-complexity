module

public import OctonionRank.RankTwenty.InitialRing

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {x y z w : Grade I}

namespace Lead

theorem mem (h : Lead I n a x) : a ∈ I^n := h.choose

theorem sym (h : Lead I n a x) (ha : a ∈ I^n) : symbol ha = x := h.choose_spec

theorem eq (h : Lead I n a x) (h' : Lead I n a y) : x = y :=
  (h.sym h.mem).symm.trans (h'.sym h.mem)

theorem zero_iff (h : Lead I n a x) : x = 0 ↔ a ∈ I^(n+1) := by
  rw [← h.sym h.mem,symbol_zero]

theorem deeper (ha : Lead I n a x) (hb : Lead I n b y) (he : x = y) :
    a-b ∈ I^(n+1) := (symbol_eq ha.mem hb.mem).mp (by rw [ha.sym,hb.sym,he])

theorem congr (ha : Lead I n a x) (e : b-a ∈ I^(n+1)) : Lead I n b x := by
  have hb : b ∈ I^n := by
    simpa using (I^n).add_mem (Ideal.pow_le_pow_right (by omega : n ≤ n+1) e) ha.mem
  exact ⟨hb,((symbol_eq hb ha.mem).mpr e).trans (ha.sym _)⟩

theorem add (ha : Lead I n a x) (hb : Lead I n b y) : Lead I n (a+b) (x+y) :=
  ⟨_,(symbol_add ha.mem hb.mem).trans (by rw [ha.sym,hb.sym])⟩

theorem sub (ha : Lead I n a x) (hb : Lead I n b y) : Lead I n (a-b) (x-y) :=
  ⟨_,(symbol_sub ha.mem hb.mem).trans (by rw [ha.sym,hb.sym])⟩

theorem neg (ha : Lead I n a x) : Lead I n (-a) (-x) := by
  simpa using (lead_zero I n).sub ha

theorem mul (ha : Lead I m a x) (hb : Lead I n b y) : Lead I (m+n) (a*b) (x*y) :=
  ⟨_,(symbol_mul ha.mem hb.mem).trans (by rw [ha.sym,hb.sym])⟩

theorem pow (ha : Lead I m a x) (k : ℕ) : Lead I (m*k) (a^k) (x^k) := by
  induction k with
  | zero => simpa using lead_one I
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.mul_succ]
    exact ih.mul ha

theorem scale (ha : Lead I n a x) (k : ℕ) : Lead I n (k*a) (k*x) := by
  induction k with
  | zero => simpa using lead_zero I n
  | succ k ih =>
    simp only [Nat.cast_succ,add_mul,one_mul]
    exact ih.add ha

theorem cancel [Algebra ℚ R] (k : ℕ) (hk : k ≠ 0)
    (ha : Lead I n (k*a) (k*x)) : Lead I n a x := by
  have hm := cancel_ideal k hk ha.mem
  let h := (lead hm).scale k
  apply Exists.intro hm
  exact (unit_of_nat k hk).mul_right_inj.mp (h.eq ha)

theorem unit_mul (ha : Lead I n a x) (hb : b-1 ∈ I) : Lead I n (b*a) x := by
  have hu : Lead I 0 b 1 := (lead_one _).congr (by simpa)
  simpa using hu.mul ha

theorem unit_div (ha : Lead I n (b*a) x) (hb : b-1 ∈ I) (hu : IsUnit b) : Lead I n a x := by
  obtain ⟨r,hr⟩ := IsUnit.exists_left_inv hu
  have hh : r-1 ∈ I := by simpa [mul_sub,hr] using I.neg_mem (I.mul_mem_left r hb)
  simpa [← mul_assoc,hr] using ha.unit_mul hh

end Lead

theorem lin_of_eq (ha : a ∈ I) (h : Lead I 1 a x) : lin ha = x := (lead_lin ha).eq h

theorem lead_deeper (h : a ∈ I^(n+1)) : Lead I n a 0 :=
  (lead_zero I n).congr (by simpa)

theorem lin_mul (ha : Lead I 1 (1-a) x) (hb : Lead I 1 (1-b) y) :
    Lead I 1 (1-a*b) (x+y) := by
  have h : a-1 ∈ I := by simpa using I.neg_mem (show 1-a ∈ I by simpa using ha.mem)
  convert ha.add (hb.unit_mul h) using 1
  ring

theorem lin_inv (ha : Lead I 1 (1-a) x) (h : a*b = 1) : Lead I 1 (1-b) (-x) := by
  have hb : b-1 ∈ I := by
    have ht : 1-a ∈ I := by simpa using ha.mem
    simpa [sub_mul,h] using I.mul_mem_right b ht
  convert ha.neg.unit_mul hb using 1
  linear_combination -h

end
end OctonionRank.RankTwenty.Initial

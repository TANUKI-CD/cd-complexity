module

public import OctonionRank.RankTwenty.DenseSupport
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

namespace OctonionRank.RankTwenty.Numerical
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {I J : Ideal R} {T : R →ₗ[ℚ] ℚ} {n k l : ℕ} {X Z D x z d : R}


/-- Polynomial growth of an index in the twists corresponding to I.
An index kills order n if every n-fold difference vanishes. -/
def Kills (I : Ideal R) (T : R →ₗ[ℚ] ℚ) (n : ℕ) : Prop :=
  ∀ a ∈ I ^ n, T a = 0

/-- An element of this ideal annihilates all n-fold differences. -/
def annih (I : Ideal R) (T : R →ₗ[ℚ] ℚ) (n : ℕ) : Ideal R where
  carrier := {a | ∀ b ∈ I ^ n, T (a * b) = 0}
  zero_mem' := by intro b _; simp
  add_mem' := by
    intro a b ha hb c hc
    rw [add_mul,map_add,ha c hc,hb c hc,add_zero]
  smul_mem' := by
    intro c a ha b hb
    rw [smul_eq_mul,mul_comm c,mul_assoc]
    exact ha _ ((I ^ n).mul_mem_left c hb)

theorem mem_annih {a : R} : a ∈ annih I T n ↔ ∀ b ∈ I ^ n, T (a*b) = 0 := Iff.rfl

theorem annih_mono (e : n ≤ k) : annih I T n ≤ annih I T k :=
  fun _ ha => mem_annih.mpr fun b hb => mem_annih.mp ha b (Ideal.pow_le_pow_right e hb)

theorem annih_zero {a : R} (h : a ∈ annih I T 0) : T a = 0 := by
  simpa using mem_annih.mp h 1 (by simp)

theorem Kills.mono (h : Kills I T n) (e : n ≤ k) : Kills I T k :=
  fun _ ha => h _ (Ideal.pow_le_pow_right e ha)

theorem Kills.power (h : Kills I T n) (e : n ≤ k + l) : I ^ k ≤ annih I T l := by
  intro a ha
  refine mem_annih.mpr fun b hb => h.mono e _ ?_
  rw [pow_add]
  exact Ideal.mul_mem_mul ha hb

theorem kills_of_annih (h : I ^ k ≤ annih I T l) : Kills I T (k+l) := by
  intro a ha
  rw [pow_add] at ha
  exact Submodule.mul_induction_on ha
    (fun _ hb c hc => mem_annih.mp (h hb) c hc) (fun s t hs ht => by rw [map_add,hs,ht,add_zero])

theorem annih_drop (h : x ∈ annih I T (n+k)) (hz : z ∈ I ^ k) :
    x*z ∈ annih I T n := by
  apply mem_annih.mpr
  intro r hr
  rw [mul_assoc,mul_comm z]
  exact mem_annih.mp h _ (by rw [pow_add]; exact Ideal.mul_mem_mul hr hz)

theorem annih_drop_one (h : x ∈ annih I T (n+1)) (hz : z ∈ I) :
    x*z ∈ annih I T n := annih_drop h (by simpa)

theorem unit_of_nat (k : ℕ) (hk : k ≠ 0) : IsUnit (k : R) := by
  have hl : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hl).map (algebraMap ℚ R)

theorem cancel_nat (k : ℕ) (hk : k ≠ 0) (h : (k:R)*x = 0) : x = 0 :=
  (unit_of_nat k hk).mul_right_eq_zero.mp h

theorem cancel_ideal (k : ℕ) (hk : k ≠ 0) (h : (k:R)*x ∈ J) : x ∈ J := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hh := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_mul,map_natCast] at hh
  exact cancel_nat k hk hh

omit [Algebra ℚ R] in
theorem power_mul {a b : R} (ha : a ∈ I ^ n) (hb : b ∈ I ^ k) : a*b ∈ I ^ (n+k) := by
  rw [pow_add]
  exact Ideal.mul_mem_mul ha hb

omit [Algebra ℚ R] in
theorem mono_pow {a : R} (ha : a ∈ I) (n : ℕ) : a^n ∈ I^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ]; exact Ideal.mul_mem_mul ih ha

end
end OctonionRank.RankTwenty.Numerical

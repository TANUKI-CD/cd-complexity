module

public import OctonionRank.RankTwenty.NineDegree

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable [Algebra ℚ R] {X Z U V W A : R}

omit [Algebra ℚ R] in
theorem cubic_power {E : Ideal R} (h : J^3 ≤ E ⊔ I * J^2) (hi : I ≤ J) (k : ℕ) :
    J^(3+k) ≤ E * J^k ⊔ I^(1+k)*J^2 := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [← add_assoc,pow_succ J (3+k)]
    apply (mul_le_mul_left ih J).trans
    rw [Ideal.sup_mul,mul_assoc E,← pow_succ,← add_assoc,
      pow_succ I, mul_assoc (I^(1+k)),mul_assoc (I^(1+k)),← pow_succ]
    apply sup_le le_sup_left
    have hk : I^(1+k) ≤ J^(k+1) := by rw [add_comm]; gcongr
    calc
      I^(1+k) * J^3 ≤ I^(1+k) * (E ⊔ I*J^2) := mul_le_mul_right h _
      _ = E * I^(1+k) ⊔ I^(1+k)*(I*J^2) := by rw [Ideal.mul_sup,mul_comm _ E]
      _ ≤ _ := sup_le_sup (mul_le_mul_right hk _) le_rfl

omit [Algebra ℚ R] in
theorem cubic_nil {E : Ideal R} (h : J^3 ≤ E ⊔ I * J^2) (hi : I ≤ J)
    (h₀ : I^10 = ⊥) (h₁ : E*I^7 = ⊥) (h₂ : E*E = ⊥) : J^12 = ⊥ := by
  have a : J^12 ≤ E*J^9 := by
    have ht := cubic_power h hi 9
    rw [show 1+9 = (10:ℕ) from rfl,h₀] at ht
    simpa using ht
  have b : J^9 ≤ E*J^6 ⊔ I^7*J^2 := cubic_power h hi 6
  apply eq_bot_iff.mpr
  exact (a.trans (mul_le_mul_right b E)).trans (by
    rw [Ideal.mul_sup,← mul_assoc,← mul_assoc,h₁,h₂]; simp)

theorem Nine.middle (p : Nine X Z A) :
    Ideal.span {A} * Ideal.span ({X,Z} : Set R)^7 = ⊥ := by
  let I := Ideal.span ({X,Z} : Set R)
  have hx : X ∈ I := Ideal.subset_span (by simp)
  have hz : Z ∈ I := Ideal.subset_span (by simp)
  have h : I ≤ Ideal.span {X} ⊔ Ideal.span {Z} := by
    rw [← Ideal.span_union]
    apply Ideal.span_mono
    simp only [Set.subset_def,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union]
    tauto
  have he : I^7 ≤ Ideal.span {Z} * I^6 := by
    have h' := span_power_step h hx 6
    rw [show 6+1 = (7:ℕ) from rfl,p.x7] at h'
    simpa using h'
  have ha : Ideal.span {A} * Ideal.span {Z} ≤ I^4 := by
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_le_iff_mem]
    apply cancel_ideal 2 (by decide)
    norm_num
    rw [mul_comm A,← mul_assoc,p.mid]
    exact mono_pow hz _
  apply eq_bot_iff.mpr
  refine (mul_le_mul_right he _).trans ?_
  rw [← mul_assoc]
  apply (mul_le_mul_left ha _).trans
  rw [← pow_add]
  exact p.nil.le

omit [Algebra ℚ R] in
theorem Nine.square (p : Nine X Z A) : Ideal.span {A} * Ideal.span {A} = ⊥ := by
  rw [Ideal.span_singleton_mul_span_singleton,← pow_two,p.sq]
  simp

end
end OctonionRank.RankTwenty.Initial

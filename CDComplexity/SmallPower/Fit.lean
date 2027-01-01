import CDComplexity.SmallPower.Batch
import CDComplexity.Local.Growth

/-!
# Space for the local data

These are the volume and table estimates from Local.Fit with the
alphabet left as a parameter. An additional route will use the
remaining copies. The same alphabet exponent works in both estimates.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open Local (Block Mon factors fullTable tableSize keys)

variable {L a b z e n t : ℕ}

theorem Plan.volume_bound (ρ : Plan L a b z) (h : t+n ≤ a+1) :
    ρ.volume t n ≤ 2^(n*(a*(2*b))) := by
  induction n generalizing t with
  | zero => simp [volume]
  | succ n ih =>
    rw [Plan.volume,Nat.succ_mul,pow_add]
    refine Nat.mul_le_mul (ih (by omega)) ?_
    have hd : ρ.d t + 1 ≤ b := by
      have hr := ρ.ratio t (by omega)
      exact (Nat.le_mul_of_pos_right _ (pow_pos ρ.hz _)).trans_eq hr
    unfold Block
    rw [Fintype.card_pi_const,mul_comm a, pow_mul]
    exact Nat.pow_le_pow_left (Mon.bits hd) _

theorem Plan.batch_bound (ρ : Plan L a b z) :
    ρ.batch ≤ 2^(factors a*b^2 + (a+1)*(a*(2*b))) := by
  rw [batch,pow_add]
  exact Nat.mul_le_mul_left _ (ρ.volume_bound (by omega))

theorem Plan.table_bound (ρ : Plan L a b z) :
    fullTable L a b ≤ 2^(factors a*b^2 + (z*(a*a)*(a+3)+1)) := by
  have hl : L ≤ 2^(z*(a*a)) := by
    rw [pow_mul]
    exact ρ.covers.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  rw [fullTable,tableSize,keys,mul_assoc,pow_add (2:ℕ) (factors a*b^2),
    pow_succ (2:ℕ) (z*(a*a)*(a+3)),pow_mul (2:ℕ) (z*(a*a)) (a+3)]
  apply Nat.mul_le_mul_left
  rw [mul_right_comm,← pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _)

def allowance (a : ℕ) := factors a * (alphabet a)^2 +
  ((a+1)*(a*(2*alphabet a)) + (a*a*(a+3)+1))

theorem Plan.fit (ρ : Plan L a b z) {M : ℕ} (he : 1 ≤ e) (hb : b = alphabet a * z^e)
    (h : allowance a * z^(2*e) ≤ M) :
    ρ.batch ≤ 2^M ∧ fullTable L a b ≤ 2^M := by
  have hz := ρ.hz
  have h₁ : z^e ≤ z^(2*e) := Nat.pow_le_pow_right hz (by omega)
  have h₂ : z ≤ z^(2*e) := Nat.le_self_pow (by omega) _
  have h₃ : 1 ≤ z^(2*e) := Nat.one_le_pow _ _ hz
  have h₄ : factors a*b^2 = factors a * alphabet a^2 * z^(2*e) := by
    rw [hb,mul_pow,mul_comm 2 e,pow_mul,mul_assoc]
  unfold allowance at h
  constructor
  · apply ρ.batch_bound.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [h₄,hb]
    apply le_trans _ h
    conv_rhs => rw [add_mul]
    apply Nat.add_le_add_left
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ h₁)))).trans (le_of_eq (by ring))
  · apply ρ.table_bound.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [h₄]
    apply le_trans _ h
    conv_rhs => rw [add_mul]
    apply Nat.add_le_add_left
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₂)) h₃).trans
      (le_of_eq (by ring))

theorem make_plan (hl : 1 ≤ L) (hz : 1 ≤ z) (he : a+1 ≤ e)
    (hc : L ≤ z^(a*a)) (ha : a*a = (degree a+1)*e) :
    Nonempty (Plan L a (alphabet a*z^e) z) := by
  have hm : L ≤ (z^e)^(degree a+1) := by rw [←pow_mul,mul_comm e (degree a+1),←ha];exact hc
  obtain ⟨κ⟩ := Code.exists_code a hm
  have h₁ := alphabet_pos a
  refine ⟨⟨κ,fun t => alphabet a * z^(e-(t+1))-1,hl,by positivity,hz,hc,?_⟩⟩
  intro t ht
  rw [Nat.sub_add_cancel (by change 0 < _;positivity),mul_assoc,← pow_add,
    Nat.sub_add_cancel (by omega)]

end CDComplexity.SmallPower

import CDComplexity.SmallPower.Fit
import Mathlib.Data.Nat.Sqrt

/-!
# Choice of parameters

Fix d ≥ 2. There are a = (d+1)² positions in the separating code,
d+1 rows in the grid, and z^e letters in the grid alphabet where
e = (d+1)³. Thus the number of addresses is z^(a*a). The least
positive z with enough addresses is sufficient for all lengths.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open Local (factors fullTable)

def length (d : ℕ) := (d+1)^2
def scale (d : ℕ) := (d+1)^3
def reserve (d a : ℕ) := (allowance a + (Address.storage d + 2)) * 2^(a*a)

theorem length_degree (d : ℕ) : degree (length d) = d := by
  rw [degree,length,Nat.sqrt_eq',Nat.add_sub_cancel]

theorem length_eq (d : ℕ) : length d * length d = (d+1) * scale d := by
  unfold length scale
  ring

variable {d a b z e L m : ℕ}

theorem scale_large (hd : 2 ≤ d) : length d + 1 ≤ scale d := by
  unfold length scale
  nlinarith

theorem root (ha : 1 ≤ a) (hl : 1 ≤ L) :
    ∃ z : ℕ, 1 ≤ z ∧ L ≤ z^(a*a) ∧ z^(a*a) ≤ 2^(a*a)*L := by
  have h : a*a ≠ 0 := by positivity
  have ex : ∃ z : ℕ, L ≤ z^(a*a) := ⟨L,Nat.le_self_pow h L⟩
  let z := Nat.find ex
  have hc : L ≤ z^(a*a) := Nat.find_spec ex
  have hz : z ≠ 0 := by
    intro he
    rw [he,zero_pow h] at hc
    omega
  obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hm : y^(a*a) < L := lt_of_not_ge (Nat.find_min ex (show y < z by omega))
  refine ⟨z,by omega,hc,?_⟩
  by_cases ht : y = 0
  · rw [hy,ht,show Nat.succ 0 = 1 from rfl,one_pow]
    exact Nat.mul_pos (by positivity) hl
  apply (Nat.pow_le_pow_left (show z ≤ 2*y by omega) (a*a)).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ hm.le

theorem fit_all (ρ : Plan L a b z) (hd : 2 ≤ d) (he : 1 ≤ e) (ha : a*a = (d+1)*e)
    (hb : b = alphabet a * z^e) (hu : z^(a*a) ≤ 2^(a*a)*L)
    (hm : reserve d a * L ≤ m) :
    ρ.batch * (Address.copies d (z^e)*(L*2)) ≤ 2^m ∧ fullTable L a b ≤ 2^m := by
  have hz := ρ.hz
  have hp : 2*e ≤ a*a := by rw [ha];gcongr;omega
  have hf := ρ.fit he hb (Nat.mul_le_mul_left (allowance a) (Nat.pow_le_pow_right hz hp))
  have hM : allowance a*z^(a*a) + (Address.storage d*z^(a*a) + 2*z^(a*a)) ≤ m := by
    rw [←add_mul,←add_mul]
    apply (Nat.mul_le_mul_left _ hu).trans
    rwa [←mul_assoc]
  have hc := Address.copies_bound hd (Nat.one_le_pow e z hz)
  rw [←pow_mul,mul_comm e,←ha] at hc
  have ht : L*2 ≤ 2^(2*z^(a*a)) :=
    (Nat.lt_two_pow_self (n := L*2)).le.trans
      (Nat.pow_le_pow_right (by decide) (by rw [mul_comm L];exact Nat.mul_le_mul_left _ ρ.covers))
  constructor
  · apply (Nat.mul_le_mul hf.1 (Nat.mul_le_mul hc ht)).trans
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) hM
  · exact hf.2.trans (Nat.pow_le_pow_right (by decide) (by omega))

end CDComplexity.SmallPower

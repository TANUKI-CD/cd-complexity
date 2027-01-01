import CDComplexity.SmallPower.Choose

/-!
# Counting powers of the alphabet

For fixed d and a, the routed cost per unit of width is O(b⁴).
Three powers cover the control word and one covers the fixed slot
in the grid. The alternating width costs two further powers, making
the exponent in L at most 6/(d+1).
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open Local (factors work rate multiplier)
open Address (charge charge_eq)

variable {b : ℕ}

def price (d a b : ℕ) :=
  2*work (factors a) ((alphabet a*b)^2) +
  charge d b (factors a) ((alphabet a*b)^2) + 6

def unitPrice (d a : ℕ) := multiplier a (a+1) * price d a 1 * 2 * 2^a

theorem work_bound (n k : ℕ) (hb : 1 ≤ b) :
    work n ((k*b)^2) ≤ work n (k^2) * b^2 := by
  rw [work,work,mul_assoc (4^n)]
  apply Nat.mul_le_mul_left
  rw [add_mul,mul_assoc 2]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    unfold rate
    rw [mul_assoc n]
    apply Nat.mul_le_mul_left
    rw [mul_assoc 8,mul_pow,add_mul,one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.one_le_pow 2 _ hb) _)
  · exact Nat.le_mul_of_pos_right _ (pow_pos hb _)

theorem line_bound (d : ℕ) (hb : 1 ≤ b) :
    2*((d+1)*b*((b+2)*2)) ≤ 2*((d+1)*1*((1+2)*2))*b^3 := by
  calc
    _ ≤ 2*((d+1)*b*((b+2*b)*2)) := by gcongr;omega
    _ = 2*((d+1)*1*((1+2)*2))*b^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by decide))

theorem grid_bound (d n k : ℕ) (hb : 1 ≤ b) :
    charge d b n ((k*b)^2) ≤ charge d 1 n (k^2) * b^4 := by
  rw [charge_eq,charge_eq,show b^4 = b*b^3 by ring]
  apply le_trans (b := 9^(d+1)*b * ((2*((d+1)*1*((1+2)*2)) +
      (work n (k^2) + 2*((d+1)^3*1^3) + 1))*b^3))
  · apply Nat.mul_le_mul_left
    rw [add_mul (2*_) (_+1),add_mul (work _ _ + _),add_mul (work _ _)]
    apply Nat.add_le_add (line_bound d hb)
    apply Nat.add_le_add _ (by rw [one_mul];exact Nat.one_le_pow _ _ hb)
    apply Nat.add_le_add _ (le_of_eq (by ring))
    exact (work_bound n k hb).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by decide)))
  · exact le_of_eq (by ring)

theorem price_bound (d a : ℕ) (hb : 1 ≤ b) :
    price d a b ≤ price d a 1 * b^4 := by
  unfold price
  rw [mul_one (alphabet a),add_mul,add_mul (2*work _ _),mul_assoc 2]
  apply Nat.add_le_add _ (Nat.le_mul_of_pos_right _ (pow_pos hb _))
  apply Nat.add_le_add _ (grid_bound _ _ _ hb)
  exact Nat.mul_le_mul_left _ ((work_bound _ _ hb).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by decide))))

theorem powers (d : ℕ) :
    scale d*4 + (2*(degree (length d)+1))*length d = 6*scale d := by
  rw [length_degree,length,scale]
  ring

theorem cost_le {d a L z m : ℕ} (ha : a = length d)
    (ρ : Plan L a (alphabet a*z^scale d) z) :
    ρ.cost (charge d (z^scale d) (factors a) ((alphabet a*z^scale d)^2)) (2*2^m) ≤
      unitPrice d a * 2^(m+L) * z^(6*scale d) := by
  subst a
  have hb := price_bound d (length d) (Nat.one_le_pow (scale d) z ρ.hz)
  rw [Plan.cost,round,loss,←price]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)))
  rw [←powers,unitPrice,←pow_mul,pow_add z,pow_add (2:ℕ)]
  exact le_of_eq (by ring)

end CDComplexity.SmallPower

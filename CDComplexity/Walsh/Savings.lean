import CDComplexity.Walsh.Template
import Mathlib.Data.Nat.Log

/-! # Finite estimates for the number of recursive calls -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh

namespace Parameters

def routingConstant (L : ℕ) := 2^L + 2*(2*L+1)^L
def costConstant (L : ℕ) := 108*L*routingConstant L + 8*(1+L)

variable {L a c e q v m n z u w b k : ℕ}

theorem power_cover (hz : 0 < z) (hn : 0 < n) :
    ∃ i : ℕ, 2*z*n+1 ≤ 2^i ∧ 2^i ≤ 6*z*n := by
  have h : 1 < 2*z*n+1 := by
    have : 0 < 2*z*n := by positivity
    omega
  refine ⟨Nat.clog 2 (2*z*n+1),Nat.le_pow_clog (by decide) _,?_⟩
  have hp := Nat.clog_pos (by decide : 1 < 2) h
  have he := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
  calc
    _ = 2^(Nat.clog 2 (2*z*n+1)).pred * 2 := by rw [←pow_succ];congr 1;exact (Nat.succ_pred_eq_of_pos hp).symm
    _ ≤ 2*z*n*2 := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ he)
    _ ≤ _ := by nlinarith

theorem tail (hz : 6*k+2 ≤ z) : 4*((z^k)^2)^3 ≤ 2^(z^2) := by
  have h₁ : 2+z*(k*2*3) ≤ z^2 := by nlinarith
  calc
    _ ≤ 4*(((2^z)^k)^2)^3 := by gcongr;exact (Nat.lt_two_pow_self).le
    _ = 2^(2+z*(k*2*3)) := by rw [pow_add];simp only [pow_mul];rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h₁

theorem routes (hL : L = 2*a+1) (hz : 1 ≤ z) (hq : q=z^(2*L)) (hv : v=q^L)
    (hm : m=q^(a+1)) (hc : c ≤ 2^L*q^a) (he : e ≤ 2*(2*L*z+1)^L*v) :
    c*m + e ≤ routingConstant L * q * v := by
  have hq₁ : 1 ≤ q := hq ▸ Nat.one_le_pow _ _ hz
  have h₁ : c*m ≤ 2^L*q*v := by
    calc
      _ ≤ 2^L*q^a*m := Nat.mul_le_mul_right _ hc
      _ = 2^L*v := by rw [hm,hv,mul_assoc,←pow_add,show a+(a+1)=L by omega]
      _ ≤ _ := by rw [mul_right_comm (2^L) q];exact Nat.le_mul_of_pos_right _ hq₁
  have h₂ : e ≤ 2*(2*L+1)^L*q*v := by
    have h : z^L ≤ q := by rw [hq];exact Nat.pow_le_pow_right hz (by omega)
    refine he.trans ?_
    calc
      _ ≤ 2*((2*L+1)*z)^L*v := by gcongr;rw [add_mul,one_mul];omega
      _ = 2*(2*L+1)^L*z^L*v := by rw [mul_pow];ring
      _ ≤ _ := by gcongr
  rw [routingConstant,add_mul,add_mul]
  exact Nat.add_le_add h₁ h₂

theorem call_bound (hz : 1 ≤ z) (hn : 1 ≤ n) (hq : 1 ≤ q) (hm : q ≤ m)
    (hu : 2*m^3*u ≤ w) (hb : b ≤ 6*z*n)
    (hr : c*m + e ≤ routingConstant L*q*v) :
    calls m (L*q) v w u c e b ≤ costConstant L * (z*n*q^2) * (v*w) := by
  have hw : m*u ≤ w := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) hu
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) m).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hd : m+(L*q-1) ≤ (1+L)*m := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hm)) _
  have hc : 0 < z*n*q^2 := by positivity
  unfold calls costConstant
  rw [add_mul (108*L*_ ) _ (z*n*q^2),add_mul _ _ (v*w)]
  apply Nat.add_le_add
  · calc
      _ ≤ 9*(6*z*n)*(routingConstant L*q*v*(w*(L*q*2))) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 4*(2*v*u*((1+L)*m)) := by gcongr
      _ = 8*(1+L)*(v*(m*u)) := by ring
      _ ≤ 8*(1+L)*(z*n*q^2)*(v*w) := by
        exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hc) (Nat.mul_le_mul_left v hw)

end Parameters
end CDComplexity.Walsh

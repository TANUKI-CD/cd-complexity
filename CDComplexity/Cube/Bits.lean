import CDComplexity.RankRecurrence
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Bit lengths of polynomially bounded parameters -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Filter Asymptotics

def Poly (f : ℕ → ℕ) : Prop := ∃ C D : ℕ, ∀ t : ℕ, 1 ≤ t → f t ≤ C*t^D

namespace Poly
variable {f g : ℕ → ℕ}

theorem const (n : ℕ) : Poly (fun _ => n) := ⟨n,0,by simp⟩
theorem linear : Poly (fun t => t) := ⟨1,1,by simp⟩

theorem add (h : Poly f) (g' : Poly g) : Poly (fun t => f t + g t) := by
  obtain ⟨c,d,h⟩ := h
  obtain ⟨a,b,g'⟩ := g'
  refine ⟨c+a,d+b,fun t ht => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((h t ht).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (Nat.le_add_right ..))))
    ((g' t ht).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (Nat.le_add_left ..))))

theorem mul (h : Poly f) (g' : Poly g) : Poly (fun t => f t * g t) := by
  obtain ⟨c,d,h⟩ := h
  obtain ⟨a,b,g'⟩ := g'
  refine ⟨c*a,d+b,fun t ht => (Nat.mul_le_mul (h t ht) (g' t ht)).trans ?_⟩
  rw [pow_add]
  exact le_of_eq (by ring)

theorem times (n : ℕ) (h : Poly f) : Poly (fun t => n*f t) := (const n).mul h

theorem pow (h : Poly f) (m : ℕ) : Poly (fun t => f t ^ m) := by
  obtain ⟨c,d,h⟩ := h
  refine ⟨c^m,d*m,fun t ht => (Nat.pow_le_pow_left (h t ht) _).trans ?_⟩
  rw [mul_pow,pow_mul]

theorem comp (h : Poly f) (g' : Poly g) (hg : ∀ t, 1 ≤ t → 1 ≤ g t) :
    Poly (fun t => f (g t)) := by
  obtain ⟨c,d,h⟩ := h
  obtain ⟨a,b,hb⟩ := (g'.pow d).times c
  exact ⟨a,b,fun t ht => (h _ (hg _ ht)).trans (hb _ ht)⟩
end Poly

def bits (t : ℕ) := Nat.clog 2 (2*t)
variable {t : ℕ}

theorem bits_pos (ht : 1 ≤ t) : 1 ≤ bits t :=
  Nat.clog_pos (by decide) (by omega)

theorem bits_le (ht : 1 ≤ t) : bits t ≤ t := by
  obtain ⟨n,rfl⟩ : ∃ n, t = n+1 := ⟨t-1,by omega⟩
  apply Nat.clog_le_of_le_pow
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self

theorem bits_ge (t : ℕ) : t ≤ 2^bits t :=
  (show t ≤ 2*t by omega).trans (Nat.le_pow_clog (by decide) _)

theorem bits_round (ht : 1 ≤ t) : 2^bits t ≤ 4*t := by
  have h := bits_pos ht
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < (2:ℕ)) (by omega : 1 < 2*t)
  rw [show bits t = bits t - 1 + 1 by omega,pow_succ']
  exact (Nat.mul_le_mul_left 2 hp.le).trans_eq (by ring)

theorem bits_poly : Poly bits := ⟨1,1,fun t ht => by simpa using bits_le ht⟩

namespace Poly
variable {f : ℕ → ℕ}

/-- A polynomial in t fits into a constant times the bit length of t. -/
theorem width (h : Poly f) : ∃ b : ℕ, ∀ t, 1 ≤ t → bits (f t) ≤ b * bits t := by
  obtain ⟨C,D,h⟩ := h
  refine ⟨2*C+D,fun t ht => ?_⟩
  apply Nat.clog_le_of_le_pow
  rw [add_mul,pow_add,mul_comm D,pow_mul (2:ℕ) (bits t) D]
  calc
    _ ≤ 2*C*t^D := by rw [mul_assoc];exact Nat.mul_le_mul_left 2 (h t ht)
    _ ≤ _ := Nat.mul_le_mul
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
        (Nat.le_mul_of_pos_right _ (bits_pos ht)))) (Nat.pow_le_pow_left (bits_ge t) _)

theorem pow_le_exp (d : ℕ) : ∃ a : ℕ, ∀ n : ℕ, n^d ≤ a*2^n := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d
    (by norm_num : (1:ℝ) < 2)).eventuallyLE
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨N^d+1,fun n => ?_⟩
  rcases le_total N n with hn | hn
  · have hi := hN n hn
    simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^d),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^n)] at hi
    exact (show n^d ≤ 2^n by exact_mod_cast hi).trans (Nat.le_mul_of_pos_left _ (by omega))
  · exact ((Nat.pow_le_pow_left hn d).trans (Nat.le_succ _)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))

/-- Any polynomial in the number of bits of t is O(t). -/
theorem logarithmic {g : ℕ → ℕ} (h : Poly f) {b : ℕ}
    (hb : ∀ t, 1 ≤ t → g t ≤ b*bits t) (hg : ∀ t, 1 ≤ t → 1 ≤ g t) :
    ∃ c : ℕ, ∀ t, 1 ≤ t → f (g t) ≤ c*t := by
  obtain ⟨C,D,h⟩ := h
  obtain ⟨a,ha⟩ := pow_le_exp D
  refine ⟨C*b^D*a*4,fun t ht => (h _ (hg _ ht)).trans ?_⟩
  calc
    _ ≤ C*(b*bits t)^D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hb _ ht) _)
    _ ≤ C*(b^D*(a*(4*t))) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        ((ha _).trans (Nat.mul_le_mul_left _ (bits_round ht))))
    _ = _ := by ring

end Poly
end CDComplexity.Cube

import Alman.Sharp.HPrice
import CDComplexity.Walsh.Binary

/-!
# Specializing bounded rational coefficients at one level

The scalar condition is local to a gate. A rational has a value in
the target ring if it admits a presentation with invertible denominator.
The value is unique even when the ring has zero divisors.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint

variable {R : Type*} [CommRing R] {q p : ℚ} {a b : R} {t : ℕ}

def UnitsTo (R : Type*) [CommRing R] (t : ℕ) :=
  ∀ m : ℕ, 0 < m → m ≤ 2^t → IsUnit (m : R)

def Specializes (q : ℚ) (a : R) : Prop :=
  ∃ (m : ℕ) (z : ℤ), 0 < m ∧ IsUnit (m : R) ∧ q*m = z ∧ a*m = z

namespace Specializes

theorem int (z : ℤ) : Specializes (z : ℚ) (z : R) :=
  ⟨1,z,by decide,by simp,by simp,by simp⟩

theorem zero : Specializes 0 (0 : R) := by simpa using int (R := R) 0

theorem one : Specializes 1 (1 : R) := by simpa using int (R := R) 1

theorem bounded (h : UnitsTo R t) (hq : Sharp.Weak t q) : ∃ a : R, Specializes q a := by
  have hu := h q.den q.den_pos hq.2
  obtain ⟨u,he⟩ := hu
  refine ⟨q.num * (↑u⁻¹:R), q.den, q.num, q.den_pos, ⟨u,he⟩, ?_, ?_⟩
  · exact Rat.mul_den_eq_num q
  · rw [← he,mul_assoc,u.inv_mul, mul_one]

theorem unique (h : Specializes q a) (k : Specializes q b) : a = b := by
  obtain ⟨m,x,_,hu,hx,ha⟩ := h
  obtain ⟨n,y,_,hv,hy,hb⟩ := k
  have hxy : x*(n:ℤ) = y*(m:ℤ) := by
    have e : (x:ℚ)*n = y*m := by rw [← hx,← hy]; ring
    exact_mod_cast e
  apply (hu.mul hv).mul_right_cancel
  calc
    a * (m * (n:R)) = x * n := by rw [← mul_assoc,ha]
    _ = y * m := by simpa using congrArg (Int.cast (R:=R)) hxy
    _ = b * (m * (n:R)) := by rw [mul_comm (m:R),← mul_assoc,hb]

theorem add (h : Specializes q a) (k : Specializes p b) : Specializes (q+p) (a+b) := by
  obtain ⟨m,x,hm,hu,hx,ha⟩ := h
  obtain ⟨n,y,hn,hv,hy,hb⟩ := k
  refine ⟨m*n,x*n+y*m,by positivity,by simpa using hu.mul hv,?_,?_⟩
  · push_cast
    rw [← hx,← hy]
    ring
  · push_cast
    rw [← ha,← hb]
    ring

theorem mul (h : Specializes q a) (k : Specializes p b) : Specializes (q*p) (a*b) := by
  obtain ⟨m,x,hm,hu,hx,ha⟩ := h
  obtain ⟨n,y,hn,hv,hy,hb⟩ := k
  refine ⟨m*n,x*y,by positivity,by simpa using hu.mul hv,?_,?_⟩
  · push_cast
    rw [← hx,← hy]
    ring
  · push_cast
    rw [← ha,← hb]
    ring

end Specializes
end CDComplexity.Endpoint

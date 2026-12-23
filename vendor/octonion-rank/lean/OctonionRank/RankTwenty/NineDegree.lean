module

public import OctonionRank.RankTwenty.FlagRoots

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable [Algebra ℚ R] {X Z U V W A : R}

namespace Nine

variable (p : Nine X Z A)
include p
omit [Algebra ℚ R]

theorem z7 : Z^7 = 0 := by
  linear_combination 4*Z*p.sq - (Z^3+2*A) * p.mid

theorem x4z : X^4*Z = 2*X^3*Z^2-2*X^2*Z^3+X*Z^4 := by
  linear_combination Z*p.quartic + X*p.mid

theorem x5 : X^5 = 2*X^3*Z^2-4*X^2*Z^3+2*X*Z^4+2*X^2*A := by
  linear_combination X*p.quartic + 2*p.x4z

theorem x6 : X^6 = -2*X^2*Z^4+2*X*Z^5+2*X^3*A := by
  linear_combination X*p.x5 + 2*Z*p.x4z

theorem x7 : X^7 = 0 := by
  linear_combination X*p.x6 + 2*A*p.quartic + 4*X*p.sq + (2*X^3-2*X^2*Z)*p.mid

theorem x4z6 : X^4*Z^6 = 0 := by
  linear_combination Z^5*p.x4z + (2*X^3-2*X^2*Z+X*Z^2)*p.z7

theorem x5z5 : X^5*Z^5 = 0 := by
  linear_combination Z^5*p.x5 + X^2*Z^4*p.mid + (2*X^3-3*X^2*Z+2*X*Z^2)*p.z7

theorem x6z4 : X^6*Z^4 = 0 := by
  linear_combination Z^4*p.x6 + X^3*Z^3*p.mid + (X^3-2*X^2*Z+2*X*Z^2)*p.z7

theorem nil : (Ideal.span ({X,Z} : Set R))^10 = ⊥ := by
  apply power_pair le_rfl
  intro i j e
  by_cases hi : 7 ≤ i
  · rw [show i = 7+(i-7) by omega,pow_add,p.x7,zero_mul,zero_mul]
  by_cases hj : 7 ≤ j
  · rw [show j = 7+(j-7) by omega,pow_add,p.z7,zero_mul,mul_zero]
  have hh : i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hh with rfl|rfl|rfl
  · rw [show j = 6 by omega,p.x4z6]
  · rw [show j = 5 by omega,p.x5z5]
  rw [show j = 4 by omega,p.x6z4]

theorem x4z5 : X^4*Z^5 = 2*X^3*Z^6 := by
  linear_combination Z^4*p.x4z + (-2*X^2+X*Z)*p.z7

theorem x5z4 : X^5*Z^4 = 2*X^3*Z^6 := by
  linear_combination Z^4*p.x5 + X^2*Z^3*p.mid + (-3*X^2+2*X*Z)*p.z7

theorem x6z3 : X^6*Z^3 = X^3*Z^6 := by
  linear_combination Z^3*p.x6 + X^3*Z^2*p.mid + (-2*X^2+2*X*Z)*p.z7

end Nine

end
end OctonionRank.RankTwenty.Initial

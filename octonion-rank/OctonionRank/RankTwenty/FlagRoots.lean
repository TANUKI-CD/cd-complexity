module

public import OctonionRank.RankTwenty.MonicIdeal
public import OctonionRank.RankTwenty.InitialNil

@[expose] public section

namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable [Algebra ℚ R] {X Z U V W A : R}

/-- The four roots in the first mode are U,V,W,Z-X. -/
structure Orthogonal (X Z U V W : R) : Prop where
  one : U+V+W = X+Z
  two : U^2+V^2+W^2+(Z-X)^2 = 0
  four : U^2*V^2+U^2*W^2+V^2*W^2+(Z-X)^2*(U^2+V^2+W^2) = 0
  six : (U*V*W)^2+(Z-X)^2*(U^2*V^2+U^2*W^2+V^2*W^2) = 0
  product : (Z-X)*U*V*W = 0

structure Nine (X Z A : R) : Prop where
  mid : 2*Z*A = Z^4
  sq : A^2 = 0
  quartic : X^4 - 2*X^3*Z + 2*X^2*Z^2 - 2*X*A = 0

structure Roots (X Z A U V W : R) : Prop extends Nine X Z A where
  one : U+V+W = X+Z
  two : U*V+U*W+V*W = X^2+Z^2
  three : U*V*W = 2*Z^3-2*A-(Z-X)*(X^2+Z^2)

namespace Orthogonal
variable (p : Orthogonal X Z U V W)
include p

theorem pair : U*V+U*W+V*W = X^2+Z^2 := by
  apply sub_eq_zero.mp
  apply cancel_nat 2 (by decide)
  norm_num
  linear_combination (U+V+W+X+Z) * p.one - p.two

omit [Algebra ℚ R] in
theorem pair_sq : U^2*V^2+U^2*W^2+V^2*W^2 = (Z-X)^4 := by
  linear_combination p.four - (Z-X)^2 * p.two

theorem triple_eq : (X+Z)*(U*V*W) = 2*X*Z*(X^2-X*Z+Z^2) := by
  apply sub_eq_zero.mp
  apply cancel_nat 2 (by decide)
  norm_num
  linear_combination (U*V+U*W+V*W+X^2+Z^2) * p.pair - p.pair_sq -
    2*U*V*W*p.one

theorem triple_x : X*(U*V*W) = X*Z*(X^2-X*Z+Z^2) := by
  apply sub_eq_zero.mp
  apply cancel_nat 2 (by decide)
  norm_num
  linear_combination p.triple_eq - p.product

theorem triple_z : Z*(U*V*W) = X*Z*(X^2-X*Z+Z^2) := by
  linear_combination p.triple_x + p.product

omit [Algebra ℚ R] in
theorem triple_sq : (U*V*W)^2 + (Z-X)^6 = 0 := by
  linear_combination p.six - (Z-X)^2*p.pair_sq

theorem roots (ha : 2*A = 2*Z^3-U*V*W-(Z-X)*(X^2+Z^2)) : Roots X Z A U V W := by
  have hm : 2*Z*A = Z^4 := by linear_combination Z*ha - p.triple_z
  have hq : X^4-2*X^3*Z+2*X^2*Z^2-2*X*A = 0 := by
    linear_combination p.triple_x - X*ha
  have hs : (2*(Z^3-A))^2 = 0 := by
    linear_combination p.triple_sq - (Z-X)^2 * 4 * p.triple_x +
      (2*(X^2+Z^2) + 4*X*(Z-X)) * p.product -
      (2*(Z^3-A)+U*V*W+(Z-X)*(X^2+Z^2)) * ha
  refine ⟨⟨hm,?_,hq⟩,p.one,p.pair,by linear_combination ha⟩
  apply cancel_nat 4 (by decide)
  norm_num
  linear_combination hs + 4*Z^2 * hm

theorem exists_roots : ∃ A, Roots X Z A U V W := by
  obtain ⟨a,ha⟩ := IsUnit.exists_right_inv (unit_of_nat (R := R) 2 (by decide))
  norm_num at ha
  exact ⟨_,p.roots (show 2 * (a * _) = _ by rw [← mul_assoc,ha,one_mul])⟩

end Orthogonal

end
end OctonionRank.RankTwenty.Initial

module

public import OctonionRank.RankTwenty.FlagFactors

@[expose] public section
-- Coefficient witnesses for the product of the row and variable factors.
-- All polynomial identities are checked by Lean.
namespace OctonionRank.RankTwenty.Initial
noncomputable section
variable {R : Type*} [CommRing R] {J : Ideal R} {X Z r D : R}
open Jet Numerical

def dj1 (X Z r : R) : Jet R :=
  ⟨-X + 5*Z,
    8*X^2 - 6*X*Z + 19*Z^2,
    r - 12*X^3 + 28*X^2*Z - 25*X*Z^2 + 43*Z^3,
    -3*r*X - 18*r*Z + 37*X^4 - 35*X^3*Z + 101*X^2*Z^2 - 53*X*Z^3 + 86*Z^4,
    28*r*X^2 + 53*r*X*Z - 64*r*Z^2 - 71*X^5 + 70*X^4*Z - 154*X^3*Z^2 + 156*X^2*Z^3 - 115*X*Z^4 + 118*Z^5,
    -29*r*X^3 - 25*r*X^2*Z + 170*r*X*Z^2 - 53*r*Z^3 + 79*X^6 - 121*X^5*Z + 169*X^4*Z^2 - 242*X^3*Z^3 + 169*X^2*Z^4 - 176*X*Z^5 + 93*Z^6⟩

set_option maxHeartbeats 2800000 in
theorem dstep1 (hx : X ∈ J) (hz : Z ∈ J) (hr : r ∈ J^3) (D : R) :
    Trunc J D (quotientFive X Z r D * cubicA X Z r D) 2 (dj1 X Z r) := by
  unfold dj1
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try dsimp only
  · convert (Ideal.add_mem _ (orderStep hx (orderZero J (-1))) (orderStep hz (orderZero J (5)))) using 1 <;> ring1
  · convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (8))) (orderStep hz (orderZero J (-6))))) (orderStep hz (orderStep hz (orderZero J (19))))) using 1; ring1
  · convert (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (-12))) (orderStep hz (orderZero J (28))))) (orderStep hz (orderStep hz (orderZero J (-25)))))) (orderStep hz (orderStep hz (orderStep hz (orderZero J (43)))))) (power_mul (n := 3) (k := 0) hr (orderZero J (1)))) using 1; ring1
  · convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (37))) (orderStep hz (orderZero J (-35))))) (orderStep hz (orderStep hz (orderZero J (101)))))) (orderStep hz (orderStep hz (orderStep hz (orderZero J (-53)))))) (power_mul (n := 3) (k := 0) hr (orderZero J (-3))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (86))))) (power_mul (n := 3) (k := 0) hr (orderZero J (-18)))))) using 1; ring1
  · convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (-71))) (orderStep hz (orderZero J (70))))) (orderStep hz (orderStep hz (orderZero J (-154)))))) (orderStep hz (orderStep hz (orderStep hz (orderZero J (156)))))) (power_mul (n := 3) (k := 0) hr (orderZero J (28))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (-115))))) (power_mul (n := 3) (k := 0) hr (orderZero J (53))))))) (orderStep hz (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (118))))) (power_mul (n := 3) (k := 0) hr (orderZero J (-64))))))) using 1; ring1
  · convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (79))) (orderStep hz (orderZero J (-121))))) (orderStep hz (orderStep hz (orderZero J (169)))))) (orderStep hz (orderStep hz (orderStep hz (orderZero J (-242)))))) (power_mul (n := 3) (k := 0) hr (orderZero J (-29))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (169))))) (power_mul (n := 3) (k := 0) hr (orderZero J (-25))))))) (orderStep hz (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (-176))))) (power_mul (n := 3) (k := 0) hr (orderZero J (170)))))))) (orderStep hz (orderStep hz (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (93))))) (power_mul (n := 3) (k := 0) hr (orderZero J (-53)))))))) using 1; ring1
  · have h7 : -4*r^2*X - 22*r^2*Z + 56*r*X^4 + 27*r*X^3*Z - 73*r*X^2*Z^2 + 162*r*X*Z^3 - 9*r*Z^4 - 54*X^7 + 103*X^6*Z - 153*X^5*Z^2 + 189*X^4*Z^3 - 185*X^3*Z^4 + 150*X^2*Z^5 - 122*X*Z^6 + 46*Z^7 ∈ J^7 := by
      convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (-54))) (orderStep hz (orderZero J (103))))) (orderStep hz (orderStep hz (orderZero J (-153)))))) (orderStep hz (orderStep hz (orderStep hz (orderZero J (189)))))) (power_mul (n := 3) (k := 0) hr (orderZero J (56))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (-185))))) (power_mul (n := 3) (k := 0) hr (orderZero J (27))))))) (orderStep hz (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (150))))) (power_mul (n := 3) (k := 0) hr (orderZero J (-73)))))))) (orderStep hz (orderStep hz (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (-122))))) (power_mul (n := 3) (k := 0) hr (orderZero J (162)))))))) (power_mul (n := 3) (k := 3) hr (power_mul (n := 3) (k := 0) hr (orderZero J (-4)))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (46))))) (power_mul (n := 3) (k := 0) hr (orderZero J (-9))))))) (power_mul (n := 3) (k := 3) hr (power_mul (n := 3) (k := 0) hr (orderZero J (-22))))))) using 1; ring
    have h8 : 12*r^2*X^2 + 10*r^2*X*Z - 56*r^2*Z^2 - 25*r*X^5 + 33*r*X^4*Z + 55*r*X^3*Z^2 - 3*r*X^2*Z^3 + 73*r*X*Z^4 + 46*r*Z^5 + 13*X^8 - 44*X^7*Z + 43*X^6*Z^2 - 93*X^5*Z^3 + 45*X^4*Z^4 - 92*X^3*Z^5 + 29*X^2*Z^6 - 46*X*Z^7 ∈ J^8 := by
      convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (13))) (orderStep hz (orderZero J (-44))))) (orderStep hz (orderStep hz (orderZero J (43)))))) (orderStep hz (orderStep hz (orderStep hz (orderZero J (-93)))))) (power_mul (n := 3) (k := 0) hr (orderZero J (-25))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (45))))) (power_mul (n := 3) (k := 0) hr (orderZero J (33))))))) (orderStep hz (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (-92))))) (power_mul (n := 3) (k := 0) hr (orderZero J (55)))))))) (orderStep hz (orderStep hz (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (29))))) (power_mul (n := 3) (k := 0) hr (orderZero J (-3)))))))) (power_mul (n := 3) (k := 3) hr (power_mul (n := 3) (k := 0) hr (orderZero J (12)))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (orderZero J (-46))))) (power_mul (n := 3) (k := 0) hr (orderZero J (73))))))) (power_mul (n := 3) (k := 3) hr (power_mul (n := 3) (k := 0) hr (orderZero J (10)))))))) (orderStep hz (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hz (orderStep hz (power_mul (n := 3) (k := 0) hr (orderZero J (46)))))) (power_mul (n := 3) (k := 3) hr (power_mul (n := 3) (k := 0) hr (orderZero J (-56)))))))) using 1; ring
    have he := (J^7).add_mem ((J^7).mul_mem_right D h7) (Ideal.pow_le_pow_right (by decide : 7 ≤ 8) h8)
    convert he using 1
    unfold quotientFive cubicA Jet.core
    ring

theorem stepB {v w : Jet R} {f : R} {n : ℕ} (hx : X ∈ J) (hz : Z ∈ J)
    (hr : r ∈ J^3) (ht : Trunc J D f n v)
    (he : v.step (2*X - Z) (4*X^2 - 4*X*Z + 3*Z^2) (8*r - 4*X^2*Z + 2*X*Z^2 - 3*Z^3) = w) :
    Trunc J D (f*cubicB X Z r D) (n+3) w := by
  refine ht.cubic ?_ ?_ ?_ he
  · convert (Ideal.add_mem _ (orderStep hx (orderZero J (2))) (orderStep hz (orderZero J (-1)))) using 1 <;> ring1
  · convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (4))) (orderStep hz (orderZero J (-4))))) (orderStep hz (orderStep hz (orderZero J (3))))) using 1; ring1
  · convert (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderStep hz (orderZero J (-4)))) (orderStep hz (orderStep hz (orderZero J (2)))))) (orderStep hz (orderStep hz (orderStep hz (orderZero J (-3)))))) (power_mul (n := 3) (k := 0) hr (orderZero J (8)))) using 1; ring1

theorem stepC {v w : Jet R} {f : R} {n : ℕ} (hx : X ∈ J) (hz : Z ∈ J)
    (hr : r ∈ J^3) (ht : Trunc J D f n v)
    (he : v.step (2*X - Z) (2*X^2 - 2*X*Z + Z^2) (-r + X^3 - X^2*Z + X*Z^2) = w) :
    Trunc J D (f*cubicC X Z r D) (n+3) w := by
  refine ht.cubic ?_ ?_ ?_ he
  · convert (Ideal.add_mem _ (orderStep hx (orderZero J (2))) (orderStep hz (orderZero J (-1)))) using 1 <;> ring1
  · convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (2))) (orderStep hz (orderZero J (-2))))) (orderStep hz (orderStep hz (orderZero J (1))))) using 1; ring1
  · convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (1))) (orderStep hz (orderZero J (-1))))) (orderStep hz (orderStep hz (orderZero J (1)))))) (power_mul (n := 3) (k := 0) hr (orderZero J (-1)))) using 1; ring1

theorem stepD {v w : Jet R} {f : R} {n : ℕ} (hx : X ∈ J) (hz : Z ∈ J)
    (hr : r ∈ J^3) (ht : Trunc J D f n v)
    (he : v.step (2*X + 2*Z) (2*X^2 + 2*X*Z + 2*Z^2) (-r + X^3 + X^2*Z + X*Z^2 + Z^3) = w) :
    Trunc J D (f*cubicD X Z r D) (n+3) w := by
  refine ht.cubic ?_ ?_ ?_ he
  · convert (Ideal.add_mem _ (orderStep hx (orderZero J (2))) (orderStep hz (orderZero J (2)))) using 1 <;> ring1
  · convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (2))) (orderStep hz (orderZero J (2))))) (orderStep hz (orderStep hz (orderZero J (2))))) using 1; ring1
  · convert (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (1))) (orderStep hz (orderZero J (1))))) (orderStep hz (orderStep hz (orderZero J (1)))))) (orderStep hz (orderStep hz (orderStep hz (orderZero J (1)))))) (power_mul (n := 3) (k := 0) hr (orderZero J (-1)))) using 1; ring1


end
end OctonionRank.RankTwenty.Initial

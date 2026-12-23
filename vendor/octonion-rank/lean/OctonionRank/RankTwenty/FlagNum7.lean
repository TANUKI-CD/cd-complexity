module

public import OctonionRank.RankTwenty.FlagFactors

@[expose] public section
-- Coefficient witnesses for the product of the row and variable factors.
-- All polynomial identities are checked by Lean.
namespace OctonionRank.RankTwenty.Initial
noncomputable section
variable {R : Type*} [CommRing R] {J : Ideal R} {X Z r D : R}
open Jet Numerical

def nj3 (X Z : R) : Jet R :=
  ⟨3*X + 3*Z,
    6*X^2 + 6*X*Z + 6*Z^2,
    7*X^3 + 9*X^2*Z + 9*X*Z^2 + 7*Z^3,
    6*X^4 + 6*X^3*Z + 12*X^2*Z^2 + 6*X*Z^3 + 6*Z^4,
    3*X^5 + 3*X^4*Z + 6*X^3*Z^2 + 6*X^2*Z^3 + 3*X*Z^4 + 3*Z^5,
    X^6 + 3*X^4*Z^2 + 3*X^2*Z^4 + Z^6⟩

theorem nstep3 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D ((rowPoly X Z D)^3) 0 (nj3 X Z) := by
  unfold nj3
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try dsimp only
  · convert (Ideal.add_mem _ (orderStep hx (orderZero J (3))) (orderStep hz (orderZero J (3)))) using 1 <;> ring1
  · convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (6))) (orderStep hz (orderZero J (6))))) (orderStep hz (orderStep hz (orderZero J (6))))) using 1; ring1
  · convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (7))) (orderStep hz (orderZero J (9))))) (orderStep hz (orderStep hz (orderZero J (9)))))) (orderStep hz (orderStep hz (orderStep hz (orderZero J (7)))))) using 1; ring1
  · convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (6))) (orderStep hz (orderZero J (6))))) (orderStep hz (orderStep hz (orderZero J (12)))))) (orderStep hz (orderStep hz (orderStep hz (orderZero J (6))))))) (orderStep hz (orderStep hz (orderStep hz (orderStep hz (orderZero J (6))))))) using 1; ring1
  · convert (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero J (3))) (orderStep hz (orderZero J (3))))) (orderStep hz (orderStep hz (orderZero J (6)))))) (orderStep hz (orderStep hz (orderStep hz (orderZero J (6))))))) (orderStep hz (orderStep hz (orderStep hz (orderStep hz (orderZero J (3)))))))) (orderStep hz (orderStep hz (orderStep hz (orderStep hz (orderStep hz (orderZero J (3)))))))) using 1; ring1
  · convert (Ideal.add_mem _ (orderStep hx (orderStep hx (Ideal.add_mem _ (orderStep hx (orderStep hx (Ideal.add_mem _ (orderStep hx (orderStep hx (orderZero J (1)))) (orderStep hz (orderStep hz (orderZero J (3))))))) (orderStep hz (orderStep hz (orderStep hz (orderStep hz (orderZero J (3))))))))) (orderStep hz (orderStep hz (orderStep hz (orderStep hz (orderStep hz (orderStep hz (orderZero J (1))))))))) using 1; ring1
  · convert (Submodule.zero_mem (J^7)) using 1
    unfold rowPoly Jet.core
    ring

theorem nstep {v w : Jet R} {n : ℕ} (hx : X ∈ J) (hz : Z ∈ J)
    (ht : Trunc J D (rowPoly X Z D ^ n) (2*n-6) v)
    (hn : 3 ≤ n) (he : v.step (X+Z) (X^2+Z^2) 0 = w) :
    Trunc J D (rowPoly X Z D ^ (n+1)) (2*(n+1)-6) w := by
  rw [pow_succ,show 2*(n+1)-6 = (2*n-6)+2 by omega]
  exact ht.quadratic (J.add_mem hx hz) ((J^2).add_mem (Numerical.mono_pow hx 2)
    (Numerical.mono_pow hz 2)) he

def nj4 (X Z : R) : Jet R :=
  ⟨4*X + 4*Z,
    10*X^2 + 12*X*Z + 10*Z^2,
    16*X^3 + 24*X^2*Z + 24*X*Z^2 + 16*Z^3,
    19*X^4 + 28*X^3*Z + 42*X^2*Z^2 + 28*X*Z^3 + 19*Z^4,
    16*X^5 + 24*X^4*Z + 40*X^3*Z^2 + 40*X^2*Z^3 + 24*X*Z^4 + 16*Z^5,
    10*X^6 + 12*X^5*Z + 30*X^4*Z^2 + 24*X^3*Z^3 + 30*X^2*Z^4 + 12*X*Z^5 + 10*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep4 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 4) 2 (nj4 X Z) := by
  refine nstep (n := 3) hx hz (nstep3 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj4,nj3,Jet.step] <;> ring

def nj5 (X Z : R) : Jet R :=
  ⟨5*X + 5*Z,
    15*X^2 + 20*X*Z + 15*Z^2,
    30*X^3 + 50*X^2*Z + 50*X*Z^2 + 30*Z^3,
    45*X^4 + 80*X^3*Z + 110*X^2*Z^2 + 80*X*Z^3 + 45*Z^4,
    51*X^5 + 95*X^4*Z + 150*X^3*Z^2 + 150*X^2*Z^3 + 95*X*Z^4 + 51*Z^5,
    45*X^6 + 80*X^5*Z + 155*X^4*Z^2 + 160*X^3*Z^3 + 155*X^2*Z^4 + 80*X*Z^5 + 45*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep5 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 5) 4 (nj5 X Z) := by
  refine nstep (n := 4) hx hz (nstep4 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj5,nj4,Jet.step] <;> ring

def nj6 (X Z : R) : Jet R :=
  ⟨6*X + 6*Z,
    21*X^2 + 30*X*Z + 21*Z^2,
    50*X^3 + 90*X^2*Z + 90*X*Z^2 + 50*Z^3,
    90*X^4 + 180*X^3*Z + 240*X^2*Z^2 + 180*X*Z^3 + 90*Z^4,
    126*X^5 + 270*X^4*Z + 420*X^3*Z^2 + 420*X^2*Z^3 + 270*X*Z^4 + 126*Z^5,
    141*X^6 + 306*X^5*Z + 555*X^4*Z^2 + 620*X^3*Z^3 + 555*X^2*Z^4 + 306*X*Z^5 + 141*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep6 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 6) 6 (nj6 X Z) := by
  refine nstep (n := 5) hx hz (nstep5 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj6,nj5,Jet.step] <;> ring

def nj7 (X Z : R) : Jet R :=
  ⟨7*X + 7*Z,
    28*X^2 + 42*X*Z + 28*Z^2,
    77*X^3 + 147*X^2*Z + 147*X*Z^2 + 77*Z^3,
    161*X^4 + 350*X^3*Z + 462*X^2*Z^2 + 350*X*Z^3 + 161*Z^4,
    266*X^5 + 630*X^4*Z + 980*X^3*Z^2 + 980*X^2*Z^3 + 630*X*Z^4 + 266*Z^5,
    357*X^6 + 882*X^5*Z + 1575*X^4*Z^2 + 1820*X^3*Z^3 + 1575*X^2*Z^4 + 882*X*Z^5 + 357*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep7 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 7) 8 (nj7 X Z) := by
  refine nstep (n := 6) hx hz (nstep6 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj7,nj6,Jet.step] <;> ring

end
end OctonionRank.RankTwenty.Initial

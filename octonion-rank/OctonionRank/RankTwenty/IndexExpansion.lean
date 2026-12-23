module

public import OctonionRank.RankTwenty.IndexCharacter

@[expose] public section


namespace OctonionRank.RankTwenty.Numerical
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {I J : Ideal R} {T : R →ₗ[ℚ] ℚ} {n k l : ℕ} {X Z D x z d : R}


set_option maxHeartbeats 2400000 in
omit [Algebra ℚ R] in
theorem quadratic_expansion (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I) :
    polynomialTwo X Z D - 8*quad X Z D ∈ I^3 := by
  have hh := (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hz (orderZero I (D^7 - 7*D^6 + 21*D^5 - 35*D^4 + 34*D^3 - 18*D^2 + 4*D))) (orderStep hd (orderZero I (D^7 - 9*D^6 + 35*D^5 - 77*D^4 + 104*D^3 - 86*D^2 + 40*D - 8))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (orderZero I (8*D^5 - 32*D^4 + 48*D^3 - 32*D^2 + 8*D))) (orderStep hd (orderZero I (-2*D^6 + 14*D^5 - 50*D^4 + 102*D^3 - 116*D^2 + 68*D - 16)))))) (orderStep hd (orderStep hd (orderZero I (-2*D^6 + 18*D^5 - 70*D^4 + 154*D^3 - 208*D^2 + 172*D - 80)))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (Ideal.add_mem _ (orderStep hz (orderZero I (-D^5 + 5*D^4 - 10*D^3 + 10*D^2 - 4*D))) (orderStep hd (orderZero I (-5*D^4 + 16*D^3 - 14*D^2 - 4*D + 8))))) (orderStep hd (orderStep hd (orderZero I (D^5 - 7*D^4 + 26*D^3 - 50*D^2 + 44*D - 8))))))) (orderStep hd (orderStep hd (orderStep hd (orderZero I (D^5 - 9*D^4 + 35*D^3 - 76*D^2 + 98*D - 72))))))
  convert hh using 1
  unfold polynomialTwo denom dualNumer dualDenom numer quad
  ring

def correction (X Z D : R) := D*(40*D^2*X - 4*D*X^2 - 16*D*X*Z - 16*X^3 + 4*X^2*Z + 4*X*Z^2) + (X+Z)*(4*X^3 - 12*X^2*Z + 20*X*Z^2 - 24*Z^3)

omit [Algebra ℚ R] in
theorem correct_mem (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I) :
    correction X Z D ∈ Ideal.span {D,X+Z} * I^3 := by
  have a : D ∈ Ideal.span {D,X+Z} := Ideal.subset_span (by simp)
  have b : X+Z ∈ Ideal.span {D,X+Z} := Ideal.subset_span (by simp)
  have hh := (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (orderZero I (-16))) (orderStep hz (orderZero I (4)))) (orderStep hd (orderZero I (-4))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (orderZero I (4))) (orderStep hd (orderZero I (-16)))))) (orderStep hd (orderStep hd (orderZero I (40))))))
  have hl := (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hx (orderZero I (4))) (orderStep hz (orderZero I (-12))))) (orderStep hz (orderStep hz (orderZero I (20)))))) (orderStep hz (orderStep hz (orderStep hz (orderZero I (-24))))))
  unfold correction
  convert Ideal.add_mem _ (Ideal.mul_mem_mul a hh) (Ideal.mul_mem_mul b hl) using 1
  ring


set_option maxHeartbeats 2400000 in
omit [Algebra ℚ R] in
theorem quartic_expansion (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I) :
    polynomialFour X Z D - 24*Z^4 - correction X Z D ∈ I^5 := by
  have hh := (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (orderZero I (-2*D^4 - 2*D^3*Z + 10*D^3 + 6*D^2*Z - 18*D^2 - 6*D*Z + 14*D + 2*Z - 4))) (orderStep hz (orderZero I (16*D^4 - 54*D^3 + 66*D^2 - 34*D + 6)))) (orderStep hd (orderZero I (-6*D^3 + 14*D^2 - 6*D - 6))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (orderZero I (2*D^3*Z + 10*D^3 - 6*D^2*Z - 30*D^2 + 6*D*Z + 30*D - 2*Z - 8))) (orderStep hd (orderZero I (-D^6 + 7*D^5 - 21*D^4 - 13*D^3 + 114*D^2 - 138*D + 56)))))) (orderStep hd (orderStep hd (orderZero I (-D^6 + 9*D^5 - 35*D^4 + 77*D^3 - 74*D^2 - 2*D + 44)))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (Ideal.add_mem _ (orderStep hz (orderZero I (-6*D^3 + 18*D^2 - 18*D + 6))) (orderStep hd (orderZero I (-8*D^4 + 32*D^3 - 62*D^2 + 74*D - 50))))) (orderStep hd (orderStep hd (orderZero I (2*D^5 - 14*D^4 + 50*D^3 - 54*D^2 - 16*D + 40))))))) (orderStep hd (orderStep hd (orderStep hd (orderZero I (2*D^5 - 18*D^4 + 70*D^3 - 154*D^2 + 174*D - 76))))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (Ideal.add_mem _ (orderStep hz (orderStep hd (orderZero I (D^4 - 5*D^3 + 14*D^2 - 22*D + 16)))) (orderStep hd (orderStep hd (orderZero I (5*D^3 - 16*D^2 + 18*D - 8)))))) (orderStep hd (orderStep hd (orderStep hd (orderZero I (-D^4 + 7*D^3 - 26*D^2 + 34*D - 4)))))))) (orderStep hd (orderStep hd (orderStep hd (orderStep hd (orderZero I (-D^4 + 9*D^3 - 35*D^2 + 76*D - 86))))))))
  convert hh using 1
  unfold polynomialFour polynomialTwo denom dualNumer dualDenom numer projective projPart correction
  ring


end
end OctonionRank.RankTwenty.Numerical

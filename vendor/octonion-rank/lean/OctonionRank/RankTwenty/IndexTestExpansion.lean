module

public import OctonionRank.RankTwenty.IndexTest

@[expose] public section


namespace OctonionRank.RankTwenty.Numerical
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {I J : Ideal R} {T : R →ₗ[ℚ] ℚ} {n k l : ℕ} {X Z D x z d : R}


set_option maxHeartbeats 2400000 in
omit [Algebra ℚ R] in
theorem test_expansion (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I) :
    4*testNumer X Z D + polynomialTwo X Z D + 4*((D+Z)*quad X Z D) - 4*target X Z D ∈ I^4 := by
  have hh := (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (Ideal.add_mem _ (orderStep hx (Ideal.add_mem _ (orderStep hz (Ideal.add_mem _ (orderStep hz (orderZero I (4*D^4 + 4*D^3*Z - 20*D^3 - 12*D^2*Z + 36*D^2 + 12*D*Z - 28*D - 4*Z + 8))) (orderStep hd (orderZero I (D^6 - 7*D^5 + 21*D^4 - 35*D^3 + 34*D^2 - 18*D + 4))))) (orderStep hd (orderStep hd (orderZero I (D^6 - 9*D^5 + 35*D^4 - 77*D^3 + 104*D^2 - 86*D + 40)))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (Ideal.add_mem _ (orderStep hz (orderZero I (-4*D^4 - 4*D^3*Z + 12*D^3 + 12*D^2*Z - 12*D^2 - 12*D*Z + 4*D + 4*Z))) (orderStep hd (orderZero I (8*D^4 - 40*D^3 + 80*D^2 - 80*D + 40))))) (orderStep hd (orderStep hd (orderZero I (-2*D^5 + 14*D^4 - 50*D^3 + 94*D^2 - 92*D + 44))))))) (orderStep hd (orderStep hd (orderStep hd (orderZero I (-2*D^5 + 18*D^4 - 70*D^3 + 154*D^2 - 192*D + 124))))))) (orderStep hz (Ideal.add_mem _ (orderStep hz (Ideal.add_mem _ (orderStep hz (Ideal.add_mem _ (orderStep hz (orderZero I (4*D^3 - 12*D^2 + 12*D - 4))) (orderStep hd (orderZero I (-D^4 + 9*D^3 - 26*D^2 + 34*D - 20))))) (orderStep hd (orderStep hd (orderZero I (-5*D^3 + 20*D^2 - 26*D + 8)))))) (orderStep hd (orderStep hd (orderStep hd (orderZero I (D^4 - 7*D^3 + 26*D^2 - 46*D + 36)))))))) (orderStep hd (orderStep hd (orderStep hd (orderStep hd (orderZero I (D^4 - 9*D^3 + 35*D^2 - 76*D + 86)))))))
  convert hh using 1
  unfold testNumer polynomialTwo testLine denom dualNumer dualDenom numer target quad
  ring


end
end OctonionRank.RankTwenty.Numerical

import CDComplexity.Arithmetic.LowerTransfer
import CDComplexity.TheoremA

/-! # The arithmetic lower bounds with the single-transform estimate supplied -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Set MvPolynomial MachineProofs.CayleyDickson
universe u
variable {R : Type u} [CommRing R] {n s : ℕ}

theorem fixed_arith_lower [Nontrivial R]
    (h2 : IsUnit (2:R)) (hn : 3 ≤ n)
    (h : ∀ x : Coordinates (MvPolynomial (Fin (2^n)) R) n,
      Steps R (range x) s (range (product n x 1))) :
    lowerConstant * 2^n * Real.sqrt n ≤ s :=
  fixed_arith_lower_of_walsh walsh_lower_single WalshLower.coefficient_pos h2 hn h

theorem cd_arith_lower [Nontrivial R]
    (h2 : IsUnit (2:R)) (hn : 3 ≤ n) :
    lowerConstant * 2^n * Real.sqrt n ≤ cdArith R n :=
  cd_arith_lower_of_walsh walsh_lower_single WalshLower.coefficient_pos h2 hn

theorem loop_arith_lower [Nontrivial R]
    (h2 : IsUnit (2:R)) (hn : 3 ≤ n) :
    lowerConstant * 2^n * Real.sqrt n ≤ loopArith R n :=
  loop_arith_lower_of_walsh walsh_lower_single WalshLower.coefficient_pos h2 hn

end CDComplexity

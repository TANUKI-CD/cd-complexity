import CDComplexity.Endpoint.Degree
import Alman.Sharp.Tower

/-! # A crude program bound for the degree comparison -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint
open OpenTanuki MvPolynomial Set Sharp

variable {R : Type*} [CommRing R] {k n : ℕ}

/-- Use the defining double sum for each of the k outputs. -/
theorem direct (T : Tensor k k k R) : arith T ≤ k * (k * (k*3+1)) := by
  apply (arith_le_iff T).mpr
  let S := range (X : Fin (k+k) → MvPolynomial (Fin (k+k)) R)
  have h (o : Fin k) : Steps R S (k * (k*3+1)) {T.bilinearPolynomial o} := by
    rw [Tensor.bilinearPolynomial_eq_sum]
    have h (i j : Fin k) : Steps R S 2
        {(T i j o • X (Fin.castAdd k i)) * X (Fin.natAdd k j)} :=
      (Steps.smul (T i j o) (mem_range_self _)).times (.use (mem_range_self _))
    have hs (i : Fin k) := Steps.sumOf _ (h i)
    simpa only [Fintype.card_fin] using Steps.sumOf _ hs
  simpa only [Fintype.card_fin] using Steps.tabulate _ h

attribute [local irreducible] Sharp.tower in
theorem direct_tower (T : Tensor k k k R) (h : k ≤ 2*2^n) :
    arith T ≤ Sharp.tower 10 (n+2) := by
  have hk : k ≤ Sharp.tower 1 (n+2) := by
    rw [Sharp.tower_succ,Sharp.tower_zero,pow_add]
    exact h.trans (by omega)
  exact (direct T).trans (Sharp.tower.mul' hk (Sharp.tower.mul' hk
    (Sharp.tower.add' (Sharp.tower.mul' hk (Sharp.tower.const 3 _)) (Sharp.tower.const 1 _))))

end CDComplexity.Endpoint

import CDComplexity.Consequences.Rank
import CDComplexity.Consequences.LinearCost
import CDComplexity.Arithmetic.Lower

/-! # Exponent and rank separation for both algebras -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Filter Topology Asymptotics OpenTanuki OpenTanuki.StraightLine
universe u
variable {R : Type u} [CommRing R] [Nontrivial R]

theorem cd_exponent
    (h2 : IsUnit (2:R)) : Tendsto (exponent (cdArith R)) atTop (𝓝 (1/2)) :=
  cd_exponent_of_walsh walsh_lower_single WalshLower.coefficient_pos h2

theorem loop_exponent
    (h2 : IsUnit (2:R)) : Tendsto (exponent (loopArith R)) atTop (𝓝 (1/2)) :=
  loop_exponent_of_walsh walsh_lower_single WalshLower.coefficient_pos h2

theorem cd_rank_small (h2 : IsUnit (2:R)) :
    (fun n => (cdRank R n:ℝ)) =o[atTop] (fun n => (cdArith R n:ℝ)) :=
  cd_rank_small_of_walsh walsh_lower_single WalshLower.coefficient_pos h2

theorem loop_rank_small (h2 : IsUnit (2:R)) :
    (fun n => (tensorRank (loopTensor R n):ℝ)) =o[atTop] (fun n => (loopArith R n:ℝ)) :=
  loop_rank_small_of_walsh walsh_lower_single WalshLower.coefficient_pos h2

/-- At the order of the exact-rank bound in Theorem C, additions,
subtractions and scalar multiplications alone cost Ω(J · 2ⁿ · √n).
The cutoff for a given B works for all rings and all batch sizes. -/
theorem linear_gates (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {J : ℕ}, 1 ≤ J →
      ∀ {R : Type u} [CommRing R] [Nontrivial R], IsUnit (2:R) →
        ∀ {d m : ℕ} {P : Program R d m} {I : ProductInputs n J d}, ComputesProducts P I →
          P.cost Costs.multiplicative ≤ J * (B * (1 + logStar n) * 2^n) →
          lowerConstant / 2 * J * 2^n * Real.sqrt n ≤
            (P.cost Costs.additive + P.cost Costs.scalar : ℕ) := by
  filter_upwards [linear_gates_of_walsh.{u} WalshLower.coefficient_pos B] with n h
  intro J hJ R _ _ h2 d m P I hp hm
  exact h (fourier_lower.atBatch hJ) h2 hp hm

end CDComplexity

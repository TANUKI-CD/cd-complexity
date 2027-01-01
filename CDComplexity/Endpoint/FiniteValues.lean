import CDComplexity.Endpoint.Comparison
import CDComplexity.Endpoint.Pointwise
import CDComplexity.Endpoint.Height

/-!
# Ordinary input pairs over rings of large prime characteristic

The comparison of minima holds for every budget. A competitor costing
more than the direct program need not represent the correct formal
polynomial in order for the implication to hold.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open OpenTanuki StraightLine MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
open Endpoint

variable {R : Type*} [CommRing R] [Nontrivial R] {n c k : ℕ}

attribute [local irreducible] Sharp.tower

omit [Nontrivial R] in
private theorem enough (p : ℕ) [CharP R p] (hp : p.Prime)
    (ht : Sharp.tower 11 (n+2) < p) (T : Tensor k k k R) (hk : k ≤ 2*2^n) :
    UnitsTo R (arith T) := by
  rw [show (11:ℕ) = 10+1 from rfl,Sharp.tower_succ] at ht
  exact (UnitsTo.of_prime p hp ht).mono (direct_tower T hk)

theorem cd_arith_iff_prime (p : ℕ) [CharP R p] (hp : p.Prime)
    (ht : Sharp.tower 11 (n+2) < p) :
    cdArith R n ≤ c ↔
      ∃ m, ∃ P : Program R (2^n+2^n) m, P.cost Costs.total ≤ c ∧ ∃ out : Index n → Fin m,
        ∀ (x y : Coordinates R n) i, P.run (Fin.append (x ∘ (enumWord n).symm)
          (y ∘ (enumWord n).symm)) (out i) = product n x y i :=
  pointwise_of_test _ (enumWord n) (product n) cdTensor_eval
    (fun P => agrees _ (enough p hp ht _ (by omega)) P)

theorem loop_arith_iff_prime (p : ℕ) [CharP R p] (hp : p.Prime)
    (ht : Sharp.tower 11 (n+2) < p) :
    loopArith R n ≤ c ↔
      ∃ m, ∃ P : Program R (2*2^n+2*2^n) m, P.cost Costs.total ≤ c ∧
        ∃ out : Bool × Index n → Fin m,
        ∀ (x y : LoopCoordinates R n) i, P.run (Fin.append (x ∘ (enumLoop n).symm)
          (y ∘ (enumLoop n).symm)) (out i) = loopProduct n x y i :=
  pointwise_of_test _ (enumLoop n) (loopProduct n) loopTensor_eval
    (fun P => agrees _ (enough p hp ht _ le_rfl) P)

end CDComplexity

module

public import specs.Arithmetic.FineFrames
public import specs.Arithmetic.BatchedCalls
public import specs.Arithmetic.EfficientMatrices

/-!
# Fine accounting for free pools and reused batches

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 4.1
and the complex-node count in Proposition 4.2. Standard-tower
weights and signs belong to `0,1,-1`, so all their stored fixed
products are free. Each complex nonrecursive map executes three
real child calls, with copies and initialization uncharged.
The statements below inspect the actual stored values and the
actual emitted call lists, preserving the existing execution.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe u v w z t
variable {R : Type u} [CommRing R]

/-- If every actual stored coefficient has free scalar cost,
no instruction in any schedule incurs a charged fixed product. -/
abbrev FineFreePoolSchedule {ι : Type v} {σ : Type w} {χ : Type z} : Prop :=
  ∀ constants : χ → R, (∀ c, fineScalarCost (constants c) = 0) →
    ∀ code : Schedule ι σ χ, code.fineFixedScalarProducts constants = 0

/-- The same conclusion for a complete program's actual pool. -/
abbrev FineFreePoolProgram {ι : Type v} {ο : Type w} : Prop := ∀ p : Program R ι ο,
  (∀ c, fineScalarCost (p.constants c) = 0) → p.fineFixedScalarProducts = 0

/-- Extending a free stored pool by the actual initialization
zero keeps every coefficient free. -/
abbrev FineCallPoolFree {ι : Type v} {ο : Type w} : Prop := ∀ p : Program R ι ο,
  (∀ c, fineScalarCost (p.constants c) = 0) → ∀ c, fineScalarCost (p.callConstants c) = 0

/-- The actual compiled matrix pool consists only of its matrix
entries and zero; free entries give a free entire stored pool. -/
abbrev FineMatrixPoolFree {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] [DecidableEq κ] [Fintype ο] : Prop :=
  ∀ (pivot : κ) (read : ο → κ → α) (matrix : ο → κ → R),
    (∀ o i, fineScalarCost (matrix o i) = 0) →
    ∀ c, fineScalarCost ((efficientMatrixProgram pivot read matrix).constants c) = 0

/-- An actual initialized batch iteration, including its save
copies, retains exactly the child's fine total and fine `E`. -/
abbrev FineBatchStepCounts {ι : Type v} {ο : Type w} [Fintype ο] : Prop :=
  ∀ (p : Program R (Bool × ι) ο) (β : ℕ) (ell : Fin β),
    (batchStep p β ell).fineCost p.callConstants = p.fineCost ∧
    (batchStep p β ell).fineFixedScalarProducts p.callConstants = p.fineFixedScalarProducts

/-- Exact fine charges of the actual list of reused child calls. -/
abbrev FineBatchScheduleCounts {ι : Type v} {ο : Type w} [Fintype ο] : Prop :=
  ∀ (p : Program R (Bool × ι) ο) (β : ℕ) (keys : List (Fin β)),
    (batchSchedule p β keys).fineCost p.callConstants = keys.length * p.fineCost ∧
    (batchSchedule p β keys).fineFixedScalarProducts p.callConstants = keys.length * p.fineFixedScalarProducts

/-- The complete compiled batch charges each child once;
its reset, pool embedding and output saves add no fine arithmetic. -/
abbrev FineBatchProgramCounts {ι : Type v} {ο : Type w} [Fintype ο] : Prop :=
  ∀ (p : Program R (Bool × ι) ο) (β : ℕ),
    (batchProgram p β).fineCost = β * p.fineCost ∧
    (batchProgram p β).fineFixedScalarProducts = β * p.fineFixedScalarProducts

end MachineProofs.Arithmetic.Statements

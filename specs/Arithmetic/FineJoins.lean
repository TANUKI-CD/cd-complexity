module

public import specs.Arithmetic.FinePools
public import specs.Arithmetic.Joins

/-!
# Fine counts for the actual shared-input two-call compiler

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 4.2,
the nonrecursive and recursive work on the same original input.
The existing `joinProgram` executes both children with disjoint
initialized frames, retains both outputs, and counts their pools.
Its value-aware fine counts add exactly over those actual calls.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe u v w z
variable {R : Type u} [CommRing R] {ι : Type v} {α : Type w} {ο : Type z}

/-- The value-aware fine counters add over both actual calls,
including all resets and final output copies. -/
abbrev FineJoinProgramCounts [Fintype α] [Fintype ο] : Prop :=
  ∀ (p : Program R ι α) (q : Program R ι ο),
    (joinProgram p q).fineCost = p.fineCost + q.fineCost ∧
    (joinProgram p q).fineFixedScalarProducts = p.fineFixedScalarProducts + q.fineFixedScalarProducts

end MachineProofs.Arithmetic.Statements

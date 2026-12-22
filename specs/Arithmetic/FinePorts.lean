module

public import specs.Arithmetic.FinePools
public import specs.Arithmetic.Ports

/-!
# Fine counts under actual fixed coordinate selection

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 4.2,
the fixed coordinate conventions connecting real/imaginary ports
and the recursive basis. The wrapper initializes and executes its
actual child and then copies its selected outputs. Every added
instruction is a zero load or a copy, so the fine counts are exact.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe u v w a b
variable {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} {ι' : Type a} {ο' : Type b}

/-- Both value-aware fine counters of the initialized selected
program equal those of its actual executed child. -/
abbrev FineSelectProgramCounts [Fintype ο] [Fintype ο'] : Prop :=
  ∀ (p : Program R (Bool × ι) ο) (read : ι → ι') (outputs : ο' → ο),
    (selectProgram p read outputs).fineCost = p.fineCost ∧
    (selectProgram p read outputs).fineFixedScalarProducts = p.fineFixedScalarProducts

end MachineProofs.Arithmetic.Statements

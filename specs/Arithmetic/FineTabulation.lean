module

public import specs.Arithmetic.Tabulation
public import specs.Arithmetic.FineCounts

/-!
# Value-aware costs of actual elementary array programs

Source: `sources/literature/FastCD2026/paper.pdf`, p. 17,
normalization, correction doubling and free output signs.
This is the fine-counter counterpart of the existing exact
tabulation rule; it inspects the actual coefficient pool.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe u v w

/-- Fine counters of a compiled elementary array equal the
sum of its actual emitted row counters with the actual pool. -/
abbrev FineTabulateProgramCounts {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} [Fintype ο] : Prop :=
  ∀ (count : ℕ) (constants : Fin count → R) (rows : ο → InputOperation ι (Fin count)),
    (tabulateProgram count constants rows).fineFixedScalarProducts =
      ∑ o, ((rows o).emit (.inl o : ο ⊕ Fin 0)).fineFixedScalarProducts constants ∧
    (tabulateProgram count constants rows).fineCost =
      ∑ o, ((rows o).emit (.inl o : ο ⊕ Fin 0)).fineCost constants

end MachineProofs.Arithmetic.Statements

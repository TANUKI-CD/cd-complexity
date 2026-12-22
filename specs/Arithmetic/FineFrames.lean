module

public import specs.Arithmetic.FineCounts
public import specs.Arithmetic.Composition

/-!
# Fine counts through actual program assembly and composition

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 3.1
and Proposition 4.2, the successive actual arithmetic stages and
recursive calls. Register enumeration, result copies and call
initialization preserve the fine counters, with coefficient
values checked under each pool embedding.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe u v w z t v' w' z'
variable {R : Type u} [CommRing R]

/-- Compiling the symbolic frame and copying its selected
outputs preserve its exact fine total and fixed-product counts. -/
abbrev FineAssembleProgramCounts {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
    [Fintype ο] {registerCount constantCount : ℕ} : Prop :=
  ∀ (registers : σ ≃ Fin registerCount) (coefficients : χ ≃ Fin constantCount)
    (constants : χ → R) (code : Schedule ι σ χ) (outputs : ο → ι ⊕ σ),
    (assembleProgram registers coefficients constants code outputs).fineCost = code.fineCost constants ∧
    (assembleProgram registers coefficients constants code outputs).fineFixedScalarProducts =
      code.fineFixedScalarProducts constants

/-- A placed initialized child call retains the child's fine
counts when its pool entries have their actual intended values. -/
abbrev FinePlacedCallCounts {ι : Type v} {ο : Type w} [Fintype ο]
    {ι' : Type v'} {σ' : Type w'} {χ : Type z} : Prop :=
  ∀ (p : Program R ι ο) (inputs : ι → ι' ⊕ σ') (work : (ο ⊕ Fin p.workspace) → σ')
    (coefficients : Option (Fin p.constantCount) → χ) (parent : χ → R),
    (∀ c, parent (coefficients c) = p.callConstants c) →
      (p.placedCall inputs work coefficients).fineCost parent = p.fineCost ∧
      (p.placedCall inputs work coefficients).fineFixedScalarProducts parent = p.fineFixedScalarProducts

/-- The actual compiled sequential composition adds fine
counts of both executed complete children, including their resets. -/
abbrev FineComposeProgramCounts {ι : Type v} {α : Type w} {ο : Type z}
    [Fintype α] [Fintype ο] : Prop := ∀ (p : Program R ι α) (q : Program R α ο),
  (composeProgram p q).fineCost = p.fineCost + q.fineCost ∧
  (composeProgram p q).fineFixedScalarProducts = p.fineFixedScalarProducts + q.fineFixedScalarProducts

end MachineProofs.Arithmetic.Statements

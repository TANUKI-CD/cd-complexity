module

public import specs.Arithmetic.LinearFormPrograms

/-!
# Implementing the graph's weighted predecessor sums

Source: `sources/literature/KKB1986/paper.pdf`, Definition 2
and Definition 6, printed pp. 4, 6. A vertex with `r > 0`
incoming edges evaluates a weighted sum using `r-1` additions
when scalar multiplications and copies are free. The statements
below construct actual semantic linear-program traces, retaining
every previously available form. Empty sums are freely zeroed.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

namespace Statements

/-- Every valid trace retains all its initial forms, as
required by the source's copying and reuse convention. -/
abbrev LinearFormProgramRetainsInputs : Prop := ∀ (initial values : List V) (count : ℕ),
  LinearFormProgram initial values count → initial ⊆ values

/-- A weighted finite sum of `r` available forms can be
adjoined to any existing trace with exactly `r-1` additions.
The empty case requires none; all old forms remain available. -/
abbrev LinearFormProgramCombination {κ : Type v} : Prop :=
  ∀ (initial values : List V) (count : ℕ), LinearFormProgram initial values count →
  ∀ (support : Finset κ) (term : κ → V) (weight : κ → ℝ),
    (∀ i ∈ support, term i ∈ values) →
    ∃ final : List V, LinearFormProgram initial final (count + (support.card - 1)) ∧
      values ⊆ final ∧ (∑ i ∈ support, weight i • term i) ∈ final

/-- A finite batch of such graph-vertex sums costs the sum
of their individual predecessor counts minus one. Each row's
inputs can come from the original available history, and all
new rows and all original forms are available afterward. -/
abbrev LinearFormProgramCombinationBatch {κ : Type v} {ο : Type w} : Prop :=
  ∀ (initial values : List V) (count : ℕ), LinearFormProgram initial values count →
  ∀ (rows : Finset ο) (support : ο → Finset κ) (term : ο → κ → V) (weight : ο → κ → ℝ),
    (∀ o ∈ rows, ∀ i ∈ support o, term o i ∈ values) →
    ∃ final : List V,
      LinearFormProgram initial final (count + ∑ o ∈ rows, ((support o).card - 1)) ∧
      values ⊆ final ∧ ∀ o ∈ rows, (∑ i ∈ support o, weight o i • term o i) ∈ final

end Statements
end MachineProofs.Arithmetic

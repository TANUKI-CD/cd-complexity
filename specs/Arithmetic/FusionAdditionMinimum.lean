module

public import specs.Arithmetic.LinearMatrixTransposition
public import specs.Arithmetic.FusionTransposePrograms

/-!
# Exact unrestricted fusion output addition count

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition
4.1, pp. 9–10. The fusion matrix has `2q` rows and `3|τ|`
columns, all nonzero. Its transpose minimum is exactly `2q`.
The fully proved unrestricted transposition principle therefore
gives minimum `3|τ|` for the original independent-product
output map. Here the minimization is over all actual linear
traces, with no graph-realization hypothesis on the programs.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe v w
variable {ο : Type v} [ambientFintypeο : Fintype ο] [DecidableEq ο] {τ : Type w} [Fintype τ]

variable (ambientFintypeο) in
/-- The exact source output minimum, with one addition per
independent elementary-product column in the fusion matrix. -/
abbrev FusionOutputAdditionMinimum [Fintype ο] : Prop := ∀ (row : τ → ο) (ε : τ → ℝ),
  Function.Surjective row → (∀ t, ε t ≠ 0) →
    linearMatrixAdditionMinimum (fusionOutputMatrix row ε) = 3 * Fintype.card τ

variable (ambientFintypeο) in
/-- Every actual linear trace computing the original
independent-product fusion outputs needs at least this many
additions, even with arbitrary free fixed real scalings. -/
abbrev FusionOutputProgramLowerBound [Fintype ο] : Prop := ∀ (row : τ → ο) (ε : τ → ℝ),
  Function.Surjective row → (∀ t, ε t ≠ 0) → ∀ count : ℕ,
    LinearMatrixProgram (fusionOutputMatrix row ε) count → 3 * Fintype.card τ ≤ count

end MachineProofs.Arithmetic.Statements

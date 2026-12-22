module

public import specs.Arithmetic.LinearMatrixPrograms
public import specs.Arithmetic.FusionOutputMatrix

/-!
# Attaining the transposed fusion addition bound

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition
4.1, pp. 9–10. Compute each coordinate pair's sum and
difference once, then obtain every transposed-block output by
free fixed scaling or copying. This is an actual semantic
trace with `2q` additions, proving the source equality
`a(W_Bᵀ)=2q` together with the new-form lower bound.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe v w
variable {ο : Type v} [Fintype ο] [DecidableEq ο] {τ : Type w} [ambientFintypeτ : Fintype τ]

/-- All `q` sums and `q` differences are simultaneously
available after exactly `2q` additions; original coordinates
are retained for the transposed blocks' direct-copy outputs. -/
abbrev CoordinatePairLinearFormProgram : Prop :=
  ∃ values : List ((Bool × ο → ℝ) →ₗ[ℝ] ℝ),
    LinearFormProgram coordinateInputForms values (2 * Fintype.card ο) ∧
    coordinateInputForms ⊆ values ∧ ∀ pair : Bool × ο, coordinatePairForm pair ∈ values

variable (ambientFintypeτ) in
/-- The actual transpose outputs, with all their signs and
repetitions, are produced by a trace using `2q` additions. -/
abbrev FusionTransposeLinearFormProgram [Fintype τ] : Prop := ∀ (row : τ → ο) (ε : τ → ℝ),
  ∃ values : List ((Bool × ο → ℝ) →ₗ[ℝ] ℝ),
    LinearFormProgram coordinateInputForms values (2 * Fintype.card ο) ∧
    coordinateInputForms ⊆ values ∧ ∀ column : Fin 3 × τ, fusionTransposeForm row ε column ∈ values

variable (ambientFintypeτ) in
/-- The source minimum for the ordinary matrix transpose
is exactly `2q` when every real output occurs and all signs
are nonzero, including free real scaling in the minimization. -/
abbrev FusionTransposeAdditionMinimum [Fintype τ] : Prop := ∀ (row : τ → ο) (ε : τ → ℝ),
  Function.Surjective row → (∀ t, ε t ≠ 0) →
    linearMatrixAdditionMinimum (fusionOutputMatrix row ε).transpose = 2 * Fintype.card ο

end MachineProofs.Arithmetic.Statements

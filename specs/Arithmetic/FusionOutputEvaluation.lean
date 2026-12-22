module

public import specs.Arithmetic.FusionOutputMatrix

/-!
# Forward evaluation of the independent fusion matrix

Source: `sources/literature/FastCD2026/paper.pdf`, equation
(2.2) and Proposition 4.1, pp. 9–10. Each real evaluation
sums its assigned signed product inputs. The full matrix
then reconstructs the real output as `Δ-Ω` and the imaginary
output as `W-Δ-Ω`. This verifies the forward matrix semantics
on completely independent elementary-product values.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe v w
variable {ο : Type v} [DecidableEq ο] {τ : Type w} [Fintype τ]

/-- A single real evaluation's signed output row, before
the three real evaluations are combined into complex outputs. -/
noncomputable def fusionRealOutputValue (row : τ → ο) (ε : τ → ℝ)
    (products : Fin 3 × τ → ℝ) (evaluation : Fin 3) (output : ο) : ℝ :=
  ∑ term : τ, if row term = output then ε term * products (evaluation, term) else 0

namespace Statements

/-- The literal matrix product on independent product values
is exactly the specified three-evaluation reconstruction. -/
abbrev FusionOutputMatrixEvaluation : Prop := ∀ (row : τ → ο) (ε : τ → ℝ)
  (products : Fin 3 × τ → ℝ) (output : ο),
  ((fusionOutputMatrix row ε).mulVec products (false, output) =
    fusionRealOutputValue row ε products 0 output - fusionRealOutputValue row ε products 1 output) ∧
  ((fusionOutputMatrix row ε).mulVec products (true, output) =
    fusionRealOutputValue row ε products 2 output - fusionRealOutputValue row ε products 0 output -
      fusionRealOutputValue row ε products 1 output)

end Statements
end MachineProofs.Arithmetic

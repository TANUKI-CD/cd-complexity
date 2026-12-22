module

public import specs.Arithmetic.LinearFormPrograms
public import Mathlib.Data.Matrix.Mul

/-!
# The independent-product fusion output matrix and its transpose

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition
4.1, pp. 9–10, the blocks `W_{B,j}` and their transposes.
`row t` is the unique real output receiving elementary product
`t`, and `ε_t` is its nonzero fixed sign. The three copies of
the product family are ordered `Δ,Ω,W`. Output components are
ordered real then imaginary. Surjectivity of `row` says each
real output has at least one elementary product, as in the
source's counts `r_j=2` or `r_j=2m` with `m≥1`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe v w
variable {ο : Type v} [DecidableEq ο] {τ : Type w}

/-- The two by three fusion block `[1,-1,0; -1,-1,1]`,
from `(Δ-Ω)+ι(W-Δ-Ω)` on each source output. -/
def fusionOutputWeight (part : Bool) (evaluation : Fin 3) : ℝ :=
  if part then (if evaluation = 2 then 1 else -1)
  else if evaluation = 0 then 1 else if evaluation = 1 then -1 else 0

/-- The source full `W_B` matrix, with each elementary
product contributing only to its specified real output pair. -/
def fusionOutputMatrix (row : τ → ο) (ε : τ → ℝ) : Matrix (Bool × ο) (Fin 3 × τ) ℝ :=
  fun output input => if output.2 = row input.2 then ε input.2 * fusionOutputWeight output.1 input.1 else 0

/-- One output linear form of the transposed matrix acting
on the independent real/imaginary output-coordinate variables. -/
noncomputable def fusionTransposeForm [Fintype ο] (row : τ → ο) (ε : τ → ℝ) (column : Fin 3 × τ) :
    (Bool × ο → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Bool × ο, fusionOutputMatrix row ε i column • LinearMap.proj i

namespace Statements

/-- The bundled transpose forms evaluate exactly the actual
matrix transpose, with ordinary real matrix transposition. -/
abbrev FusionTransposeFormEvaluation [Fintype ο] : Prop := ∀ (row : τ → ο) (ε : τ → ℝ)
  (input : Bool × ο → ℝ) (column : Fin 3 × τ),
    fusionTransposeForm row ε column input = ((fusionOutputMatrix row ε).transpose.mulVec input) column

/-- The source transposed block outputs are, up to their
fixed signs, `σ-χ`, `σ+χ`, and `χ`, with repetitions
indexed by the elementary products assigned to that output. -/
abbrev FusionTransposePairForms [Fintype ο] : Prop := ∀ (row : τ → ο) (ε : τ → ℝ) (t : τ),
  fusionTransposeForm row ε (0, t) = ε t • coordinatePairForm (true, row t) ∧
  fusionTransposeForm row ε (1, t) = (-ε t) • coordinatePairForm (false, row t) ∧
  fusionTransposeForm row ε (2, t) = ε t • LinearMap.proj (true, row t)

/-- With nonzero signs and every output used, the source
matrix has no zero row or column, precisely the hypotheses
needed for the cited transposition principle. -/
abbrev FusionOutputNoZeroRowsColumns : Prop := ∀ (row : τ → ο) (ε : τ → ℝ),
  Function.Surjective row → (∀ t, ε t ≠ 0) →
    (∀ output : Bool × ο, ∃ column : Fin 3 × τ, fusionOutputMatrix row ε output column ≠ 0) ∧
    (∀ column : Fin 3 × τ, ∃ output : Bool × ο, fusionOutputMatrix row ε output column ≠ 0)

/-- Any source linear program producing the transpose
columns, even up to free fixed scaling, needs at least `2q`
additions because every required pair form occurs. -/
abbrev FusionTransposeAdditionLowerBound [Fintype ο] : Prop := ∀ (row : τ → ο) (ε : τ → ℝ),
  Function.Surjective row → (∀ t, ε t ≠ 0) →
  ∀ (values : List ((Bool × ο → ℝ) →ₗ[ℝ] ℝ)) (count : ℕ),
    LinearFormProgram coordinateInputForms values count →
    (∀ column : Fin 3 × τ, ∃ value ∈ values, formMultiple (fusionTransposeForm row ε column) value) →
      2 * Fintype.card ο ≤ count

end Statements
end MachineProofs.Arithmetic

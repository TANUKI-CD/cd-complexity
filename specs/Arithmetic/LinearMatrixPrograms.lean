module

public import specs.Arithmetic.LinearGraphFormPrograms
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Lattice.Nat

/-!
# Minimum addition counts of actual linear matrix programs

Source: `sources/literature/KKB1986/paper.pdf`, Definition 7,
printed p. 6, and `sources/literature/FastCD2026/paper.pdf`,
Proposition 4.1, pp. 9–10, the quantity `a(J)`. Fixed real
scalings, copies and reuse are free. A program must produce
every output linear form exactly from independent coordinates.
Finite matrices always admit such a program; hence the least
addition count below is attained rather than a formal infimum
of an empty class.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe v w
variable {ι : Type v} [Fintype ι] {ο : Type w}

/-- A matrix output as its exact linear form in the original
independent input variables, with rows indexed by `ο`. -/
noncomputable def linearMatrixForm (matrix : Matrix ο ι ℝ) (output : ο) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ input : ι, matrix output input • LinearMap.proj input

/-- A genuine semantic trace computes the matrix at the
given addition count when every row form is available in its
final history. Earlier forms and temporary values may be reused. -/
def LinearMatrixProgram (matrix : Matrix ο ι ℝ) (count : ℕ) : Prop :=
  ∃ values : List ((ι → ℝ) →ₗ[ℝ] ℝ), LinearFormProgram linearInputForms values count ∧
    ∀ output, linearMatrixForm matrix output ∈ values

/-- The source's minimum `a(J)`, for finite real matrices,
under the binary add/subtract and free-scaling convention. -/
noncomputable def linearMatrixAdditionMinimum (matrix : Matrix ο ι ℝ) : ℕ :=
  sInf {count : ℕ | LinearMatrixProgram matrix count}

namespace Statements

/-- The bundled row form evaluates exactly the ordinary
matrix-vector product, so the program predicate has its stated
matrix semantics. -/
abbrev LinearMatrixFormEvaluation : Prop := ∀ (matrix : Matrix ο ι ℝ) (x : ι → ℝ) (output : ο),
  linearMatrixForm matrix output x = (matrix.mulVec x) output

/-- The direct weighted-row program exists for every finite
matrix, even when the input or output index set is empty. -/
abbrev LinearMatrixProgramExists [Fintype ο] : Prop := ∀ matrix : Matrix ο ι ℝ,
  LinearMatrixProgram matrix (Fintype.card ο * (Fintype.card ι - 1))

/-- The minimum is attained by an actual finite trace. -/
abbrev LinearMatrixMinimumAttained [Fintype ο] : Prop := ∀ matrix : Matrix ο ι ℝ,
  LinearMatrixProgram matrix (linearMatrixAdditionMinimum matrix)

/-- Every concrete program supplies an upper bound on the
source minimum number of additions. -/
abbrev LinearMatrixMinimumLe : Prop := ∀ (matrix : Matrix ο ι ℝ) (count : ℕ),
  LinearMatrixProgram matrix count → linearMatrixAdditionMinimum matrix ≤ count

end Statements
end MachineProofs.Arithmetic

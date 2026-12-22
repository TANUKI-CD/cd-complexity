module

public import specs.«2609.11588».CariowBenchmark
public import Mathlib.Data.Matrix.Mul

/-!
# The original Cariow–Cariowa matrix procedure

Source: `sources/literature/CariowCariowa2015/paper.pdf`, printed
pp.37–38, equations(5)–(8), Figures3–4 and the arithmetic formulas.
The right-multiplication matrix is split after negating its scalar row.
We distinguish the unscaled sparse matrix C from the correction 2C;
the typed factorization and procedure below fix that normalization.
The printed block notation in(7), including its undefined modified
Hadamard block, is not asserted verbatim. The source comparison in
REVIEW.md records this boundary and the N=256 table discrepancies.

The primary paper omits powers-of-two scalings from its counts. The
existing executed program counts them separately. Moving normalization
from the operand transform to the result is justified explicitly here.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open LoopAlgebras
universe u
variable {R : Type u} [CommRing R]

/-- The source matrix B: its column i gives eᵢ times the right operand. -/
def cariowRightMatrix (n : ℕ) (y : Coordinates R n) : Matrix (Index n) (Index n) R :=
  fun k i => signCoefficient R (twist n i (xorIndex i k)) * y (xorIndex i k)

/-- The unsigned block-symmetric matrix U underlying XOR convolution. -/
def cariowToeplitzMatrix (n : ℕ) (y : Coordinates R n) : Matrix (Index n) (Index n) R :=
  fun k i => y (xorIndex i k)

/-- The unscaled sparse correction C. The final procedure applies 2C. -/
def cariowSparseMatrix (n : ℕ) (y : Coordinates R n) : Matrix (Index n) (Index n) R :=
  fun k i => if i ∈ cariowCorrectionSet n k then y (xorIndex i k) else 0

/-- The source output sign matrix E=diag(−1,1,…,1). -/
def cariowSignMatrix (n : ℕ) : Matrix (Index n) (Index n) R :=
  Matrix.diagonal (cariowOutputSign n)

/-- The actual Walsh–Hadamard matrix, by its standard basis columns. -/
def cariowHadamardMatrix (n : ℕ) : Matrix (Index n) (Index n) R :=
  fun k i => hadamard n (Pi.single i 1) k

/-- Figures3–4 with explicit branch signs: s=N⁻¹H(y), then
E(H(H(x)⊙s)−2Cx). Here N⁻¹ is the actual scalar half^n. -/
def cariowSourceProduct (half : R) (n : ℕ) (x y : Coordinates R n) : Coordinates R n :=
  (cariowSignMatrix n).mulVec
    (hadamard n (coordinateProduct n (hadamard n x) ((half ^ n) • hadamard n y)) -
      (2 : R) • (cariowSparseMatrix n y).mulVec x)

namespace Statements

/-- Equation(2): the actual right-multiplication matrix computes AB. -/
abbrev CariowRightMatrixProduct : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  (cariowRightMatrix n y).mulVec x = multiply (fun _ => (-1 : R)) n x y

/-- The block-symmetric matrix is the unsigned XOR-convolution matrix. -/
abbrev CariowToeplitzMatrixProduct : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  (cariowToeplitzMatrix n y).mulVec x = xorProduct n x y

/-- The sparse matrix computes exactly the source correction sums. -/
abbrev CariowSparseMatrixProduct : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  (cariowSparseMatrix n y).mulVec x = fun k =>
    ∑ i ∈ cariowCorrectionSet n k, x i * y (xorIndex i k)

/-- The literal matrix H and the executed butterfly transform agree. -/
abbrev CariowHadamardMatrixProduct : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  (cariowHadamardMatrix (R := R) n).mulVec x = hadamard n x

/-- The source row sign can be applied again to undo the first flip. -/
abbrev CariowSignMatrixInvolution : Prop := ∀ n : ℕ,
  cariowSignMatrix (R := R) n * cariowSignMatrix n = 1

/-- Equation(5) with the sparse factor made explicit: EB=U−2C. -/
abbrev CariowSignedMatrixDecomposition : Prop := ∀ (n : ℕ) (y : Coordinates R n),
  cariowSignMatrix n * cariowRightMatrix n y =
    cariowToeplitzMatrix n y - (2 : R) • cariowSparseMatrix n y

/-- Undoing the flipped row gives the original right-product matrix. -/
abbrev CariowRightMatrixFactorization : Prop := ∀ (n : ℕ) (y : Coordinates R n),
  cariowRightMatrix n y = cariowSignMatrix n *
    (cariowToeplitzMatrix n y - (2 : R) • cariowSparseMatrix n y)

/-- Equation(8)'s operand normalization can be moved to the result,
as done by the existing actual program; no inverse hypothesis is needed. -/
abbrev CariowSourceNormalization : Prop := ∀ (half : R) (n : ℕ) (x y : Coordinates R n),
  hadamard n (coordinateProduct n (hadamard n x) ((half ^ n) • hadamard n y)) =
    hadamardProduct half n x y

/-- Actual matrix diagonalization U=H diag(N⁻¹Hy) H. -/
abbrev CariowToeplitzHadamardFactorization : Prop := ∀ half : R, half * 2 = 1 →
  ∀ (n : ℕ) (y : Coordinates R n),
    cariowToeplitzMatrix n y = cariowHadamardMatrix n *
      Matrix.diagonal ((half ^ n) • hadamard n y) * cariowHadamardMatrix n

/-- A well-typed full matrix factorization for Figures3–4, keeping
the signed sparse branch and every normalization scalar explicit. -/
abbrev CariowSourceMatrixFactorization : Prop := ∀ half : R, half * 2 = 1 →
  ∀ (n : ℕ) (y : Coordinates R n),
    cariowRightMatrix n y = cariowSignMatrix n *
      (cariowHadamardMatrix n * Matrix.diagonal ((half ^ n) • hadamard n y) *
        cariowHadamardMatrix n - (2 : R) • cariowSparseMatrix n y)

/-- The explicit original-source procedure computes the standard product. -/
abbrev CariowSourceProductCorrect : Prop := ∀ half : R, half * 2 = 1 →
  ∀ (n : ℕ) (x y : Coordinates R n),
    cariowSourceProduct half n x y = multiply (fun _ => (-1 : R)) n x y

/-- The existing executed program computes this actual source procedure,
including the algebraic movement of the normalization step. -/
abbrev CariowProgramSourceProduct : Prop := ∀ half : R, half * 2 = 1 → ∀ n : ℕ,
  (cariowMultiplicationProgram half n).Computes (fun input =>
    cariowSourceProduct half n (fun i => input (false, i)) (fun i => input (true, i)))

/-- The printed M and A formulas hold for the actual program. Signed
arithmetic retains N−3. The additional E=2N is deliberately not part of
the 2015 paper's M+A convention, but is charged in the current paper. -/
abbrev CariowPublishedArithmeticCounts : Prop := ∀ n : ℕ, 2 ≤ n →
  (cariowMultiplicationProgram (1 / 2 : ℝ) n).variableProducts =
    (2 ^ n * (2 ^ n - 1)) / 2 + 2 ∧
  ((cariowMultiplicationProgram (1 / 2 : ℝ) n).additions : ℤ) =
    3 * (n : ℤ) * 2 ^ n + ((2 : ℤ) ^ n * (2 ^ n - 3) + 4) / 2 ∧
  (cariowMultiplicationProgram (1 / 2 : ℝ) n).fineFixedScalarProducts = 2 * 2 ^ n

/-- At N=256 the printed formulas give A=38530 and M+A=71172.
The source's Tables2–3 print38529 and71171 instead. These two entries
are recorded as discrepancies, not supplied as false theorem statements. -/
abbrev CariowPublishedDimension256 : Prop :=
  let p := cariowMultiplicationProgram (1 / 2 : ℝ) 8
  p.variableProducts = 32642 ∧ p.additions = 38530 ∧ p.additions ≠ 38529 ∧
    p.variableProducts + p.additions = 71172 ∧ p.variableProducts + p.additions ≠ 71171

end Statements
end MachineProofs.CayleyDickson

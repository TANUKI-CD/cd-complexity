module

public import specs.LoopAlgebras.ScalarSchedule
public import specs.LoopAlgebras.SharpCoefficients
public import specs.«2609.11588».PackedOneMultiplication

/-!
# The scalar schedule of Theorem 2.1 with the choices of Remark 2.2

Source: `sources/quasilinear-loop-algebras/main.tex`, Theorem
`thm:schedule`, its proof, and Remark `rem:products`.

The schedule `E_n` is Algorithm 3.5 of `sources/2609.11588/main.tex`
with every doubling parameter `-1`, the coefficient algebra
`S = R[t]/(t²+1)` with basis `{1, ι}`, `ρ_k = ι`, the level-two base
case, the three-product multiplication of `S` through `ac`, `bd` and
`(a+b)(c+d)`, and the one-call root for `n ≥ 3` with the two coordinate
projections of `S`. It is compiled into one arithmetic program in which
the only constant assignments load zero (`scalarProgram`). The
predicate `IsScalarSchedule` records the properties of Theorem
`thm:schedule`(i) together with the exact product count
`p_n = (9n-15)2^(n-1)+10` of Remark `rem:products`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

open Arithmetic
universe u
variable {R : Type u} [CommRing R]

/-- Theorem `thm:schedule`(i) and Remark `rem:products`: `P` computes
the product of `A_n`, satisfies the ordered product contract of part
(i), and performs exactly `p_n = (9n-15)2^(n-1)+10` multiplications of
two input-dependent quantities. -/
def IsScalarSchedule {n : ℕ} (P : Program R (Bool × Index n) (Index n)) : Prop :=
  P.Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) n
    (fun i => input (false, i)) (fun i => input (true, i))) ∧
  ScalarScheduleContract P ∧
  (P.variableProducts : ℤ) = (9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10

namespace Statements

/-- Remark `rem:products`, the arithmetic: `c_2 = 18`,
`c_j = 2c_(j-1) + 18(2^(j-1)-1)` is solved by `c_j = (9j-18)2^j+18`, and
`p_n = c_(n-1) + 6(2^(n-1)-1) + 3N - 2 = (9n-15)2^(n-1)+10` for `n ≥ 3`,
with the direct counts `p_1 = 4` and `p_2 = 16` on the same formula. -/
abbrev RemarkProductArithmetic : Prop :=
  ((9 * (2 : ℤ) - 18) * 2 ^ 2 + 18 = 18) ∧
  (∀ j : ℕ, 3 ≤ j → (9 * (j : ℤ) - 18) * 2 ^ j + 18 =
    2 * ((9 * ((j - 1 : ℕ) : ℤ) - 18) * 2 ^ (j - 1) + 18) + 18 * (2 ^ (j - 1) - 1)) ∧
  (∀ n : ℕ, 3 ≤ n → ((9 * ((n - 1 : ℕ) : ℤ) - 18) * 2 ^ (n - 1) + 18) + 6 * (2 ^ (n - 1) - 1) +
    (3 * 2 ^ n - 2) = (9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10) ∧
  (9 * (1 : ℤ) - 15) * 2 ^ (1 - 1) + 10 = 4 ∧ (9 * (2 : ℤ) - 15) * 2 ^ (2 - 1) + 10 = 16

/-- Remark `rem:products`: for `a, b, c, d ∈ R`, multiplication in `S`
uses the three products `ac`, `bd` and `(a+b)(c+d)` through
`(a+bι)(c+dι) = (ac-bd) + ((a+b)(c+d)-ac-bd)ι`. -/
abbrev RemarkThreeProductIdentity : Prop := ∀ a b c d : R,
  (algebraMap R (LoopCoefficientAlgebra R) a + algebraMap R (LoopCoefficientAlgebra R) b * loopCoefficientRoot) *
    (algebraMap R (LoopCoefficientAlgebra R) c + algebraMap R (LoopCoefficientAlgebra R) d * loopCoefficientRoot) =
  algebraMap R (LoopCoefficientAlgebra R) (a * c - b * d) +
    algebraMap R (LoopCoefficientAlgebra R) ((a + b) * (c + d) - a * c - b * d) * loopCoefficientRoot

/-- Remark `rem:products`: one level-`j` call of the alternating-product
routine over `S`, with a three-product coefficient formula, performs
`c_j = (9j-18)2^j+18` input-dependent products in `R` for `j ≥ 2`. -/
abbrev RemarkKernelProducts : Prop :=
  ∀ {S : Type u} [CommRing S] [Algebra R S] (model : CayleyDickson.CoefficientModel R S)
    (data : CayleyDickson.PackedKernelData model), data.beta = 3 →
    ∀ j : ℕ, 2 ≤ j → ((CayleyDickson.packedKernelProgram model data j).variableProducts : ℤ) =
      (9 * (j : ℤ) - 18) * 2 ^ j + 18

/-- Theorem `thm:schedule` with the choices of Remark `rem:products`,
with constants independent of the ring: there are `C_time` and
`C_space` such that for every commutative ring `R` with `2 ∈ R^×` and
every `n ≥ 1`, the schedule `E_n` described above is a scalar schedule
of `A_n` with `τ_n ≤ C_time·n·2^n` operations and at most
`C_space·2^n` auxiliary coefficients. The coefficient model has the
generators `1, ι`, the coefficient formula has three products
(`RemarkThreeProductIdentity`), the root and projections are `ι`,
`Re` and `Im` at every level, and every parameter is `-1`. -/
abbrev UniformScalarSchedules : Prop :=
  ∃ C_time C_space : ℕ, ∀ (R : Type u) [CommRing R], IsUnit (2 : R) → ∀ n : ℕ, 1 ≤ n →
    ∃ (model : CayleyDickson.CoefficientModel R (LoopCoefficientAlgebra R))
      (data : CayleyDickson.PackedOneRootData model),
      model.dimension = 2 ∧
      (∀ i : Fin model.dimension, model.generator i = if (i : ℕ) = 0 then 1 else loopCoefficientRoot) ∧
      data.kernel.beta = 3 ∧
      data.kernel.parameter = (fun _ => -1) ∧ data.kernel.root = (fun _ => loopCoefficientRoot) ∧
      data.projectionZero = (fun _ => loopCoefficientReal) ∧
      data.projectionOne = (fun _ => loopCoefficientImaginary) ∧
      IsScalarSchedule (scalarProgram (CayleyDickson.packedOneMultiplicationProgram model data n)) ∧
      (scalarProgram (CayleyDickson.packedOneMultiplicationProgram model data n)).cost ≤
        C_time * n * 2 ^ n ∧
      (scalarProgram (CayleyDickson.packedOneMultiplicationProgram model data n)).auxiliaryStorage ≤
        C_space * 2 ^ n

end Statements
end MachineProofs.LoopAlgebras

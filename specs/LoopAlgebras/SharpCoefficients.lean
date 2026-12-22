module

public import specs.LoopAlgebras.Coefficients
public import specs.«2609.11588».SharpRank

/-!
# The compiled three-product coefficient formula over any base ring

Source: `sources/quasilinear-loop-algebras/main.tex`, the paragraph
immediately before Algorithm `alg:loop`, and its use of the one-call
root from `sources/2609.11588/main.tex`. The concrete quadratic algebra
has generators `1,ι` over every commutative ring; no field, domain
or nonsquare hypothesis is required. Its coordinate projections
recover both coefficients of `r+ιs`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras.Statements

universe u
variable {R : Type u} [CommRing R]

/-- The source's basis and displayed three-product formula as
actual data accepted by the sharp arithmetic compiler. -/
abbrev LoopSharpCoefficientData : Prop :=
  ∃ model : CayleyDickson.CoefficientModel R (LoopCoefficientAlgebra R),
    model.dimension = 2 ∧ Nonempty (CayleyDickson.CoefficientUnit model) ∧
      Nonempty (CayleyDickson.CoefficientFormula model 3)

/-- The source's claim that the standard-tower subroutine may
always use the one-call root, with no hypothesis on `R` beyond
invertibility of two. The sharp rank bound follows from the same
compiled evaluation, including its direct levels one and two. -/
abbrev StandardCDSharpRank : Prop := IsUnit (2 : R) → ∀ n : ℕ, 1 ≤ n →
  Arithmetic.HasBilinearRankAtMost (R := R) (CayleyDickson.multiply (fun _ => (-1 : R)) n)
    (((9 * (n : ℤ) - 15) * (2 : ℤ) ^ (n - 1) + 10).toNat)

end MachineProofs.LoopAlgebras.Statements

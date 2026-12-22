module

public import specs.LoopAlgebras.BilinearComplexity
public import specs.«2609.11588».ClassicalMembers

/-!
# Small cases of the loop-algebra rank identity

Source: `sources/quasilinear-loop-algebras/main.tex`, Remark
`rem:loop-rank-small`. Over `ℝ`, `A_1(ℝ) ≅ ℂ` has multiplication
tensor rank `3`, so Proposition `prop:loop-rank` gives
`R_ℝ(ℝ[Q_1]) = 2 + 3 = 5`, and `R_ℝ(ℝ[Q_2]) = 4 + R_ℝ(A_2(ℝ))`. The
remark's value `R_ℝ(ℍ) = 8` is quoted from Howell–Lafon and Lysikov
and is not proved here.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras.Statements

/-- Remark `rem:loop-rank-small`: `R_ℝ(ℂ) = 3`, for the multiplication
of `A_1(ℝ) ≅ ℂ`. -/
abbrev ComplexRealComplexity : Prop :=
  bilinearComplexity ℝ (CayleyDickson.multiply (fun _ => (-1 : ℝ)) 1) = 3

/-- Remark `rem:loop-rank-small`: `R_ℝ(ℝ[Q_1]) = 2 + R_ℝ(ℂ) = 5` and
`R_ℝ(ℝ[Q_2]) = 4 + R_ℝ(A_2(ℝ))`. -/
abbrev SmallLoopRanks : Prop :=
  bilinearComplexity ℝ (loopProduct (R := ℝ) 1) = 5 ∧
  bilinearComplexity ℝ (loopProduct (R := ℝ) 2) =
    4 + bilinearComplexity ℝ (CayleyDickson.multiply (fun _ => (-1 : ℝ)) 2)

end MachineProofs.LoopAlgebras.Statements

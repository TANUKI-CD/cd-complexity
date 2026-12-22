module

public import specs.«2609.11588».StandardComplexKernel

/-!
# Closed counts of the actual standard complex kernel

Source: `sources/literature/FastCD2026/paper.pdf`, proof of
Proposition 4.2, the displayed closed formulas for `M_k,P_k,H_k`.
The counters belong to the complete actual recursive program with
its executed 243-operation octonion leaf. Integer subtraction in
the printed coefficients is interpreted literally. Exponents are
natural numbers under the explicit hypothesis `k≥3`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic

/-- The three source closed forms for the actual complex
kernel's real products, additions, and charged real halvings. -/
abbrev StandardComplexKernelClosedCounts : Prop :=
  ∀ (choices : StandardComplexKernelChoices) (k : ℕ), 3 ≤ k →
    ((standardComplexKernelProgram choices k).variableProducts : ℤ) =
      (36 * (k : ℤ) - 81) * 2 ^ (k - 2) + 18 ∧
    ((standardComplexKernelProgram choices k).additions : ℤ) =
      (76 * (k : ℤ) - 168) * 2 ^ (k - 2) + 36 ∧
    ((standardComplexKernelProgram choices k).fineFixedScalarProducts : ℤ) =
      (16 * (k : ℤ) - 37) * 2 ^ (k - 3) + 4

/-- Summing the three actual fine counters gives the complete
real-operation count of the source complex kernel. -/
abbrev StandardComplexKernelFineTotal : Prop :=
  ∀ (choices : StandardComplexKernelChoices) (k : ℕ), 3 ≤ k →
    ((standardComplexKernelProgram choices k).fineCost : ℤ) =
      (240 * (k : ℤ) - 535) * 2 ^ (k - 3) + 58

end MachineProofs.CayleyDickson.Statements

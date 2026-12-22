module

public import specs.«2609.11588».OctonionReconstruction
public import specs.Arithmetic.Composition

/-!
# The complete 243-operation octonion leaf

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 3.1,
the three-stage total `(M,A,E)=(72,156,15)` and its 243 real
operations. Both operands' preprocessing is charged. The actual
program executes the input preparation, twelve real cross products,
ten retained complex-coordinate reconstructions, and optimized
sparse transpose reconstruction, in that order.

The real register interpretation of the seven complex input and
output coordinates is explicit. Correctness is also stated for the
actual Cayley–Dickson alternating product, using the already proved
source coordinate identity. Full storage includes every child frame,
saved output and fixed coefficient in the compiled composition.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic

/-- Execute the two already specified actual preparation and
cross programs, with their complete initialized frames. -/
noncomputable def octonionPreparedCrossProgram : Program ℝ OctonionRealInput OctonionCrossOutput :=
  composeProgram octonionInputProgram octonionCrossProgram

/-- The complete three-stage actual real leaf program. -/
noncomputable def octonionLeafProgram : Program ℝ OctonionRealInput OctonionRealOutput :=
  composeProgram octonionPreparedCrossProgram octonionReconstructionProgram

/-- The source octonion alternating product, read as its fourteen
real/imaginary nonunit coefficients in the original source order. -/
def octonionLeafValue (input : OctonionRealInput → ℝ) (o : OctonionRealOutput) : ℝ :=
  octonionComponent o.2 (octonionCross (octonionOperand input false) (octonionOperand input true) o.1)

/-- Complex nonunit output coordinates decoded from the actual
fourteen real output registers of the complete program. -/
noncomputable def octonionLeafDecoded (input : OctonionRealInput → ℝ) : Fin 7 → ℂ :=
  fun k => ⟨octonionLeafProgram.run input (k, false), octonionLeafProgram.run input (k, true)⟩

namespace Statements

/-- Actual execution of both preprocessing and cross evaluation. -/
abbrev OctonionPreparedCrossProgramCorrect : Prop :=
  octonionPreparedCrossProgram.Computes (fun input => octonionCrossValue (octonionPreparedValue input))

/-- The actual first two stages cost `(72,124,0)`, with 299
auxiliary real coefficients including all retained child outputs. -/
abbrev OctonionPreparedCrossProgramCounts : Prop :=
  octonionPreparedCrossProgram.variableProducts = 72 ∧ octonionPreparedCrossProgram.additions = 124 ∧
  octonionPreparedCrossProgram.fineFixedScalarProducts = 0 ∧ octonionPreparedCrossProgram.fineCost = 196 ∧
  octonionPreparedCrossProgram.auxiliaryStorage = 299

/-- The complete actual leaf computes every source coefficient. -/
abbrev OctonionLeafProgramCorrect : Prop := octonionLeafProgram.Computes octonionLeafValue

/-- After inserting the zero unit coordinate, the actual program
output is the literal level-three Cayley–Dickson alternating product. -/
abbrev OctonionLeafProgramAlternating : Prop := ∀ input : OctonionRealInput → ℝ,
  octonionInsert (octonionLeafDecoded input) = alternating (fun _ => (-1 : ℂ)) (1 / 2) 3
    (octonionInsert (octonionOperand input false)) (octonionInsert (octonionOperand input true))

/-- The exact source 243-operation count on the actual complete
instruction list, including preprocessing and all charged halvings. -/
abbrev OctonionLeafProgramCounts : Prop :=
  octonionLeafProgram.variableProducts = 72 ∧ octonionLeafProgram.additions = 156 ∧
  octonionLeafProgram.fineFixedScalarProducts = 15 ∧ octonionLeafProgram.fineCost = 243 ∧
  octonionLeafProgram.auxiliaryStorage = 389

/-- Proposition 3.1's actual evaluation assertion, with a concrete
finite-register program witnessing all three source arithmetic counts. -/
abbrev Octonion243Evaluation : Prop := ∃ p : Program ℝ OctonionRealInput OctonionRealOutput,
  p.Computes octonionLeafValue ∧ p.variableProducts = 72 ∧ p.additions = 156 ∧
    p.fineFixedScalarProducts = 15 ∧ p.fineCost = 243

end Statements
end MachineProofs.CayleyDickson

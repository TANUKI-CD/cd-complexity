module

public import specs.«2609.11588».OctonionCoordinates
public import specs.Arithmetic.BilinearOperations

/-!
# Separate real factors in the actual octonion evaluation

Source: `sources/literature/FastCD2026/paper.pdf`, proof of
Corollary 4.3, the bilinear property of the Proposition 3.1 leaf.
All source input maps and fusion sums act on one original operand
at a time. The actual cross-stage products pair one prepared
coordinate from each operand, and every later row is linear.
These statements certify the prefixes of the emitted programs,
including their initialized frames and final address selection.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic

/-- Prepared coordinate labels of one operand: all four source
maps and the eleven shared real-plus-imaginary fusion sums. -/
abbrev OctonionPreparedOne := (Fin 4 × (Fin 3 × Bool)) ⊕ Fin 11

namespace Statements

/-- The actual preparation is the same fixed real-linear map
on each original operand, with the two sides kept separate. -/
abbrev OctonionPreparedLinear : Prop :=
  ∃ A : (Fin 7 × Bool → ℝ) →ₗ[ℝ] (OctonionPreparedOne → ℝ),
    octonionInputProgram.Computes (fun input => pairedInput
      (A (fun i => input (false, i))) (A (fun i => input (true, i))))

/-- Every product in the actual cross schedule reads a linear
coordinate of the first prepared operand and one of the second. -/
abbrev OctonionCrossCodeSeparated : Prop :=
  Schedule.SeparatedProducts (Fin.elim0 : Fin 0 → ℝ) octonionCrossCode

/-- Compilation preserves the actual cross multiplication prefixes. -/
abbrev OctonionCrossProgramSeparated : Prop := octonionCrossProgram.SeparatedProducts

/-- The entire actual 243-operation leaf has separate real-linear
factors in the original seven complex coordinates of the two operands. -/
abbrev OctonionLeafProgramSeparated : Prop := octonionLeafProgram.SeparatedProducts

/-- The exact source-address wrapper retains that actual
prefix certificate on the original nonunit tower coordinates. -/
abbrev OctonionCoordinatesProgramSeparated : Prop := ∀ layout : OctonionCoordinateLayout,
  (octonionCoordinatesProgram layout).SeparatedProducts

end Statements
end MachineProofs.CayleyDickson

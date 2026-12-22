module

public import specs.Arithmetic.CoordinateForms
public import specs.Arithmetic.Tabulation
public import specs.Arithmetic.FineTabulation

/-!
# Attaining the required sum and sum/difference costs

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition
4.1, pp. 9–10. Directly forming `q` input sums costs `q`
additions; directly forming the `2q` transposed sum/difference
forms costs `2q`. These literal tabulated programs attain
those costs without any variable or fixed product. The
transposed block's repeated and signed copies can therefore
read these forms without further addition or subtraction.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe v
variable {κ : Type v}

/-- One addition for each prescribed source input sum. -/
noncomputable def coordinateSumProgram [Fintype κ] : Program ℝ (Bool × κ) κ :=
  tabulateProgram 0 Fin.elim0 (fun i => .add (false, i) (true, i))

/-- One add or subtract instruction for each source
transposed pair form, selected by its Boolean sign flag. -/
def coordinatePairRow (i : Bool × κ) : InputOperation (Bool × κ) (Fin 0) :=
  if i.1 then .subtract (false, i.2) (true, i.2) else .add (false, i.2) (true, i.2)

/-- The actual two-row-per-pair sum/difference evaluator. -/
noncomputable def coordinatePairProgram [Fintype κ] : Program ℝ (Bool × κ) (Bool × κ) :=
  tabulateProgram 0 Fin.elim0 coordinatePairRow

namespace Statements

/-- Executing the actual input-sum program gives the
required plus forms on every original input array. -/
abbrev CoordinateSumProgramCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  (coordinateSumProgram (κ := κ)).Computes (fun input i => coordinatePairForm (false, i) input)

/-- Exact actual cost `q`, with no product or pool storage. -/
abbrev CoordinateSumProgramCounts [Fintype κ] : Prop :=
  (coordinateSumProgram (κ := κ)).variableProducts = 0 ∧
  (coordinateSumProgram (κ := κ)).additions = Fintype.card κ ∧
  (coordinateSumProgram (κ := κ)).fineFixedScalarProducts = 0 ∧
  (coordinateSumProgram (κ := κ)).fineCost = Fintype.card κ ∧
  (coordinateSumProgram (κ := κ)).auxiliaryStorage = 0

/-- The actual transposed pair program returns both source
sum/difference forms in their prescribed flag order. -/
abbrev CoordinatePairProgramCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  (coordinatePairProgram (κ := κ)).Computes (fun input i => coordinatePairForm i input)

/-- Exact actual cost `2q`, with no products or pool storage. -/
abbrev CoordinatePairProgramCounts [Fintype κ] : Prop :=
  (coordinatePairProgram (κ := κ)).variableProducts = 0 ∧
  (coordinatePairProgram (κ := κ)).additions = 2 * Fintype.card κ ∧
  (coordinatePairProgram (κ := κ)).fineFixedScalarProducts = 0 ∧
  (coordinatePairProgram (κ := κ)).fineCost = 2 * Fintype.card κ ∧
  (coordinatePairProgram (κ := κ)).auxiliaryStorage = 0

end Statements
end MachineProofs.Arithmetic

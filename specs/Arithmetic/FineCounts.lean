module

public import specs.Arithmetic.Counts
public import Mathlib.Basic.Real.Basic

/-!
# The source benchmark's fine arithmetic convention

Source: `sources/2609.11588/main.tex`, Section 5, arithmetic
convention preceding Table `tab:operation-counts`; and
`sources/literature/FastCD2026/paper.pdf`, end of Section 2.
Here fixed multiplication by `0,1,-1` is free. In particular a
sign change can be executed by the existing scale instruction
with stored coefficient `-1`. The register execution, storage,
variable-product counter and addition counter are unchanged.

These counters inspect the actual instruction list and the
actual coefficient pool. They do not replace an executed program
by an uncharged linear-map oracle. The earlier conservative
`fixedScalarProducts` counter remains available separately.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z v' w' z'
variable {R : Type u} [CommRing R]

/-- One fixed scalar costs one exactly when it is outside
the three free values specified in the benchmark convention. -/
noncomputable def fineScalarCost (r : R) : ℕ := by
  classical
  exact if r = 0 ∨ r = 1 ∨ r = -1 then 0 else 1

/-- Fine fixed-product count of an actual instruction, using
the value in its referenced coefficient-pool slot. -/
noncomputable def Instruction.fineFixedScalarProducts {ι : Type v} {σ : Type w} {χ : Type z}
    (constants : χ → R) : Instruction ι σ χ → ℕ
  | .scale _ c _ => fineScalarCost (constants c)
  | _ => 0

/-- The fine total still charges each executed variable product
and each addition or subtraction, in addition to its fine `E`. -/
noncomputable def Instruction.fineCost {ι : Type v} {σ : Type w} {χ : Type z}
    (constants : χ → R) (op : Instruction ι σ χ) : ℕ :=
  op.variableProducts + op.additions + op.fineFixedScalarProducts constants

/-- Fine `E` summed over the actual executed symbolic schedule. -/
noncomputable def Schedule.fineFixedScalarProducts {ι : Type v} {σ : Type w} {χ : Type z}
    (constants : χ → R) (code : Schedule ι σ χ) : ℕ :=
  (code.map (Instruction.fineFixedScalarProducts constants)).sum

/-- Fine total cost of that same finite instruction list. -/
noncomputable def Schedule.fineCost {ι : Type v} {σ : Type w} {χ : Type z}
    (constants : χ → R) (code : Schedule ι σ χ) : ℕ :=
  (code.map (Instruction.fineCost constants)).sum

/-- Fine `E` of a complete program, with its actual stored pool. -/
noncomputable def Program.fineFixedScalarProducts {ι : Type v} {ο : Type w}
    (p : Program R ι ο) : ℕ := Schedule.fineFixedScalarProducts p.constants p.code

/-- Fine total of the complete actual program. -/
noncomputable def Program.fineCost {ι : Type v} {ο : Type w}
    (p : Program R ι ο) : ℕ := Schedule.fineCost p.constants p.code

namespace Statements

/-- The three source free scalars really have zero fine charge;
every other fixed coefficient has charge one. -/
abbrev FineScalarValues : Prop :=
  fineScalarCost (0 : R) = 0 ∧ fineScalarCost (1 : R) = 0 ∧ fineScalarCost (-1 : R) = 0 ∧
  ∀ r : R, r ≠ 0 → r ≠ 1 → r ≠ -1 → fineScalarCost r = 1

/-- Fine scalar charging never exceeds the conservative one. -/
abbrev FineScalarCostBound : Prop := ∀ r : R, fineScalarCost r ≤ 1

/-- Both fine instruction counters are bounded by the original
ones, so the original arithmetic upper bounds still apply. -/
abbrev FineInstructionBounds {ι : Type v} {σ : Type w} {χ : Type z} : Prop :=
  ∀ (constants : χ → R) (op : Instruction ι σ χ),
    op.fineFixedScalarProducts constants ≤ op.fixedScalarProducts ∧ op.fineCost constants ≤ op.cost

/-- The partition `T=M+A+E` on an actual whole schedule. -/
abbrev FineScheduleCostParts {ι : Type v} {σ : Type w} {χ : Type z} : Prop :=
  ∀ (constants : χ → R) (code : Schedule ι σ χ),
    code.fineCost constants = code.variableProducts + code.additions + code.fineFixedScalarProducts constants

/-- Sequential composition adds both value-aware counters. -/
abbrev FineScheduleAppend {ι : Type v} {σ : Type w} {χ : Type z} : Prop :=
  ∀ (constants : χ → R) (a b : Schedule ι σ χ),
    (a ++ b).fineCost constants = a.fineCost constants + b.fineCost constants ∧
    (a ++ b).fineFixedScalarProducts constants = a.fineFixedScalarProducts constants + b.fineFixedScalarProducts constants

/-- Relabeling registers and pool slots preserves fine costs
when the actual referenced coefficient values agree. -/
abbrev FineInstructionPlacement {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'} : Prop :=
  ∀ (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ')
    (constants : χ → R) (parent : χ' → R),
    (∀ c, parent (coefficients c) = constants c) → ∀ op : Instruction ι σ χ,
      (op.place inputs work coefficients).fineCost parent = op.fineCost constants ∧
      (op.place inputs work coefficients).fineFixedScalarProducts parent = op.fineFixedScalarProducts constants

/-- The same preservation law for a complete placed schedule. -/
abbrev FineSchedulePlacement {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'} : Prop :=
  ∀ (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ')
    (constants : χ → R) (parent : χ' → R),
    (∀ c, parent (coefficients c) = constants c) → ∀ code : Schedule ι σ χ,
      Schedule.fineCost parent (code.map (Instruction.place inputs work coefficients)) = code.fineCost constants ∧
      Schedule.fineFixedScalarProducts parent (code.map (Instruction.place inputs work coefficients)) =
        code.fineFixedScalarProducts constants

/-- Fine schedule counts are bounded by conservative counts. -/
abbrev FineScheduleBounds {ι : Type v} {σ : Type w} {χ : Type z} : Prop :=
  ∀ (constants : χ → R) (code : Schedule ι σ χ),
    code.fineFixedScalarProducts constants ≤ code.fixedScalarProducts ∧ code.fineCost constants ≤ code.cost

/-- Complete-program partition and bounds under the fine convention. -/
abbrev FineProgramCounts {ι : Type v} {ο : Type w} : Prop := ∀ p : Program R ι ο,
  p.fineCost = p.variableProducts + p.additions + p.fineFixedScalarProducts ∧
  p.fineFixedScalarProducts ≤ p.fixedScalarProducts ∧ p.fineCost ≤ p.cost

/-- Reinitialization uses only free constant loads. -/
abbrev FineInitializationCounts {ι : Type v} {ο : Type w} [Fintype ο] : Prop :=
  ∀ p : Program R ι ο,
    p.initialize.fineCost p.callConstants = 0 ∧ p.initialize.fineFixedScalarProducts p.callConstants = 0

/-- The initialized complete call retains the child's actual
fine cost and fine fixed-product count. -/
abbrev FineCallCounts {ι : Type v} {ο : Type w} [Fintype ο] : Prop :=
  ∀ p : Program R ι ο,
    p.callSchedule.fineCost p.callConstants = p.fineCost ∧
    p.callSchedule.fineFixedScalarProducts p.callConstants = p.fineFixedScalarProducts

/-- A free sign change has the actual negation semantics in
the register machine, as required for multiplication by `ι`
in pairs of real coefficient registers. -/
abbrev FineSignChange {ι : Type v} {σ : Type w} {χ : Type z}
    [DecidableEq ι] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (state : ι ⊕ σ → R) (d : σ) (c : χ) (a : ι ⊕ σ),
    constants c = -1 →
      (Instruction.scale d c a).fineCost constants = 0 ∧
      Instruction.step constants state (.scale d c a) = Function.update state (.inr d) (-state a)

/-- Each real halving is one charged fixed product in the
technical note's exact count. -/
abbrev FineRealHalving : Prop := fineScalarCost (1 / 2 : ℝ) = 1

end Statements
end MachineProofs.Arithmetic

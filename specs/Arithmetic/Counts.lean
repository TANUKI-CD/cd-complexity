module

public import specs.Arithmetic.Separation

/-!
# Separate arithmetic counters for the optimized evaluation

Source: `sources/2609.11588/main.tex`, Theorem `thm:arithmetic`
and its proof's triples `(M,A,E)`. `M` is already the actual
instruction count `variableProducts`; `A` counts additions and
subtractions, and `E` counts multiplication by fixed scalars.
These counters inspect the same executed instructions as `cost`.
Relabeling a subroutine and initializing its reused frame preserve
the separate counts, so subsequent optimized schedules can use
them without detached recurrences or uncounted call overhead.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z v' w' z'

/-- The source's `A`: each addition or subtraction costs one;
all other instruction kinds contribute zero. -/
def Instruction.additions {ι : Type v} {σ : Type w} {χ : Type z} : Instruction ι σ χ → ℕ
  | .add _ _ _ | .subtract _ _ _ => 1
  | _ => 0

/-- The source's `E`: only the explicit fixed-scalar instruction
contributes. Constants loaded from the shared pool cost no arithmetic. -/
def Instruction.fixedScalarProducts {ι : Type v} {σ : Type w} {χ : Type z} : Instruction ι σ χ → ℕ
  | .scale _ _ _ => 1
  | _ => 0

/-- Additions and subtractions in an actual symbolic schedule. -/
def Schedule.additions {ι : Type v} {σ : Type w} {χ : Type z} (code : Schedule ι σ χ) : ℕ :=
  (code.map Instruction.additions).sum

/-- Fixed-scalar multiplications in an actual symbolic schedule. -/
def Schedule.fixedScalarProducts {ι : Type v} {σ : Type w} {χ : Type z} (code : Schedule ι σ χ) : ℕ :=
  (code.map Instruction.fixedScalarProducts).sum

/-- The complete program's source counter `A`. -/
def Program.additions {R : Type u} {ι : Type v} {ο : Type w} (p : Program R ι ο) : ℕ :=
  Schedule.additions p.code

/-- The complete program's source counter `E`. -/
def Program.fixedScalarProducts {R : Type u} {ι : Type v} {ο : Type w} (p : Program R ι ο) : ℕ :=
  Schedule.fixedScalarProducts p.code

namespace Statements

/-- The three counters exactly partition the unit-cost arithmetic
of each instruction, including zero-cost copy and constant loads. -/
abbrev InstructionCostParts {ι : Type v} {σ : Type w} {χ : Type z} : Prop :=
  ∀ op : Instruction ι σ χ, op.cost = op.variableProducts + op.additions + op.fixedScalarProducts

/-- Register and coefficient-pool placement preserves both linear
arithmetic counters for every actual instruction. -/
abbrev InstructionPlacedLinearCounts {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'} : Prop :=
  ∀ (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') (op : Instruction ι σ χ),
    (op.place inputs work coefficients).additions = op.additions ∧
    (op.place inputs work coefficients).fixedScalarProducts = op.fixedScalarProducts

/-- The partition into `(M,A,E)` holds for a whole finite schedule. -/
abbrev ScheduleCostParts {ι : Type v} {σ : Type w} {χ : Type z} : Prop :=
  ∀ code : Schedule ι σ χ, code.cost = code.variableProducts + code.additions + code.fixedScalarProducts

/-- Sequential composition adds each of the source's linear
arithmetic counters, as required when summing the work per call. -/
abbrev ScheduleLinearCountsAppend {ι : Type v} {σ : Type w} {χ : Type z} : Prop :=
  ∀ first second : Schedule ι σ χ,
    (first ++ second).additions = first.additions + second.additions ∧
    (first ++ second).fixedScalarProducts = first.fixedScalarProducts + second.fixedScalarProducts

/-- Placing an actual finite schedule changes neither `A` nor `E`. -/
abbrev SchedulePlacedLinearCounts {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'} : Prop :=
  ∀ (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') (code : Schedule ι σ χ),
    Schedule.additions (code.map (Instruction.place inputs work coefficients)) = code.additions ∧
    Schedule.fixedScalarProducts (code.map (Instruction.place inputs work coefficients)) = code.fixedScalarProducts

/-- The source's equality `total=M_gen+A_gen+E_gen` for the
complete evaluated instruction program. -/
abbrev ProgramCostParts {R : Type u} {ι : Type v} {ο : Type w} : Prop :=
  ∀ p : Program R ι ο, p.cost = p.variableProducts + p.additions + p.fixedScalarProducts

/-- Reinitializing reused writable registers incurs neither
additions nor fixed-scalar products under the source's cost model. -/
abbrev InitializationLinearCounts {R : Type u} {ι : Type v} {ο : Type w} [Fintype ο] : Prop :=
  ∀ p : Program R ι ο, p.initialize.additions = 0 ∧ p.initialize.fixedScalarProducts = 0

/-- A complete reusable call, including initialization and pool
embedding, has the exact `A,E` counts of its child program. -/
abbrev ProgramCallLinearCounts {R : Type u} {ι : Type v} {ο : Type w} [Fintype ο] : Prop :=
  ∀ p : Program R ι ο, p.callSchedule.additions = p.additions ∧
    p.callSchedule.fixedScalarProducts = p.fixedScalarProducts

/-- The same exact counts hold after the complete call is placed
in a larger frame. Counts do not require an execution aliasing
hypothesis; execution correctness uses the existing safe-placement law. -/
abbrev PlacedProgramCallLinearCounts {R : Type u} {ι : Type v} {ο : Type w} [Fintype ο]
    {ι' : Type v'} {σ' : Type w'} {χ : Type z} : Prop :=
  ∀ (p : Program R ι ο) (inputs : ι → ι' ⊕ σ') (work : (ο ⊕ Fin p.workspace) → σ')
    (coefficients : Option (Fin p.constantCount) → χ),
    (p.placedCall inputs work coefficients).additions = p.additions ∧
    (p.placedCall inputs work coefficients).fixedScalarProducts = p.fixedScalarProducts

end Statements
end MachineProofs.Arithmetic

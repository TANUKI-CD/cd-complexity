module

public import specs.Arithmetic.Programs

/-!
# Executing and placing arithmetic schedules

These are implementation lemmas for the evaluation schedules in
`sources/2609.11588/main.tex`, Section 4 (in particular the depth-first
workspace argument in Proposition `prop:workspace`), and the sequential
evaluation in `sources/quasilinear-loop-algebras/main.tex`, Proposition
`prop:loop-correctness`.

A child schedule may read operands from a parent's input registers or
from previously computed temporary arrays. Its writable registers must
occupy distinct parent registers, disjoint from those operand locations.
Relabeling only changes register and constant-pool indices; it performs
no additional arithmetic. The statements below prove both execution
compatibility and preservation of registers outside the child's frame.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z v' w' z'

/-- The address map for a child call: `inputs` may point into any
parent registers, while `work` places the child's writable frame. -/
def placeAddresses {ι : Type v} {σ : Type w} {ι' : Type v'} {σ' : Type w'}
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') : (ι ⊕ σ) → (ι' ⊕ σ') :=
  Sum.elim inputs (fun s => .inr (work s))

/-- The child frame has no writable aliases and does not overwrite
any register from which that child reads an operand. Parent registers
outside this frame can hold saved recursive results and shared arrays. -/
def SafePlacement {ι : Type v} {σ : Type w} {ι' : Type v'} {σ' : Type w'}
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') : Prop :=
  Function.Injective work ∧ ∀ (i : ι) (s : σ), inputs i ≠ .inr (work s)

/-- Place one child instruction in its parent's registers and shared
constant pool. Constants are referenced by `coefficients`, not copied. -/
def Instruction.place {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'}
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') :
    Instruction ι σ χ → Instruction ι' σ' χ'
  | .constant d c => .constant (work d) (coefficients c)
  | .copy d a => .copy (work d) (placeAddresses inputs work a)
  | .add d a b => .add (work d) (placeAddresses inputs work a) (placeAddresses inputs work b)
  | .subtract d a b => .subtract (work d) (placeAddresses inputs work a) (placeAddresses inputs work b)
  | .multiply d a b => .multiply (work d) (placeAddresses inputs work a) (placeAddresses inputs work b)
  | .scale d c a => .scale (work d) (coefficients c) (placeAddresses inputs work a)

/-- A straight-line arithmetic schedule, before choosing a complete
program's input, output, workspace, and constant-pool sizes. -/
abbrev Schedule (ι : Type v) (σ : Type w) (χ : Type z) := List (Instruction ι σ χ)

/-- Execute instructions in order on an arbitrary current register
state. This permits calls into reusable workspace containing old values. -/
def Schedule.execute {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} [DecidableEq ι] [DecidableEq σ]
    (constants : χ → R) (code : Schedule ι σ χ) (state : (ι ⊕ σ) → R) : (ι ⊕ σ) → R :=
  code.foldl (Instruction.step constants) state

/-- Total unit-cost ring operations in a schedule. -/
def Schedule.cost {ι : Type v} {σ : Type w} {χ : Type z} (code : Schedule ι σ χ) : ℕ :=
  (code.map Instruction.cost).sum

/-- Number of variable-variable multiplications in a schedule. -/
def Schedule.variableProducts {ι : Type v} {σ : Type w} {χ : Type z}
    (code : Schedule ι σ χ) : ℕ :=
  (code.map Instruction.variableProducts).sum

/-- The separated-product condition on a symbolic-frame schedule.
Prefixes start with zero writable cells, exactly as for a complete
program. It is stated at every multiplication instruction, before the
inputs are supplied, so its linear forms are fixed independently of them. -/
def Schedule.SeparatedProducts {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} [DecidableEq ι] [DecidableEq σ]
    (constants : χ → R) (code : Schedule (Bool × ι) σ χ) : Prop :=
  ∀ (k : ℕ) (d : σ) (a b : (Bool × ι) ⊕ σ), code[k]? = some (.multiply d a b) →
    ∃ L M : (ι → R) →ₗ[R] R, ∀ x y : ι → R,
      let input := fun j : Bool × ι => if j.1 then y j.2 else x j.2
      Schedule.execute constants (code.take k) (Sum.elim input (fun _ => 0)) a = L x ∧
      Schedule.execute constants (code.take k) (Sum.elim input (fun _ => 0)) b = M y

namespace Statements

/-- Internal register-update lemma for safely placing a child call.
Restricting the parent's updated state gives exactly the child's update. -/
abbrev PlacedUpdate {R : Type u}
    {ι : Type v} {σ : Type w} {ι' : Type v'} {σ' : Type w'}
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ι'] [DecidableEq σ']
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') : Prop :=
  SafePlacement inputs work → ∀ (state : (ι' ⊕ σ') → R) (d : σ) (value : R),
    (Function.update state (.inr (work d)) value) ∘ placeAddresses inputs work =
      Function.update (state ∘ placeAddresses inputs work) (.inr d) value

/-- One placed instruction agrees with the original instruction on
the child's registers, for every parent state and shared constant pool. -/
abbrev PlacedStep {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'}
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ι'] [DecidableEq σ']
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') : Prop :=
  SafePlacement inputs work → ∀ (constants : χ' → R) (state : (ι' ⊕ σ') → R)
    (op : Instruction ι σ χ),
    (Instruction.step constants state (op.place inputs work coefficients)) ∘
        placeAddresses inputs work =
      Instruction.step (constants ∘ coefficients) (state ∘ placeAddresses inputs work) op

/-- Placing a complete child schedule preserves its execution on its
own frame. This is the call-correctness step in depth-first evaluation. -/
abbrev PlacedExecution {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'}
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ι'] [DecidableEq σ']
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') : Prop :=
  SafePlacement inputs work → ∀ (constants : χ' → R) (code : Schedule ι σ χ)
    (state : (ι' ⊕ σ') → R),
    (Schedule.execute constants (code.map (Instruction.place inputs work coefficients)) state) ∘
        placeAddresses inputs work =
      Schedule.execute (constants ∘ coefficients) code (state ∘ placeAddresses inputs work)

/-- A placed child instruction leaves every register outside its
writable frame unchanged, including saved results of earlier calls. -/
abbrev PlacedStepOutside {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'}
    [DecidableEq ι'] [DecidableEq σ']
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') : Prop :=
  ∀ (constants : χ' → R) (state : (ι' ⊕ σ') → R) (op : Instruction ι σ χ)
    (r : ι' ⊕ σ'), (∀ s : σ, r ≠ .inr (work s)) →
    Instruction.step constants state (op.place inputs work coefficients) r = state r

/-- A complete placed child call leaves the parent's other frames
unchanged. This allows two child calls to share the same writable space. -/
abbrev PlacedExecutionOutside {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'}
    [DecidableEq ι'] [DecidableEq σ']
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') : Prop :=
  ∀ (constants : χ' → R) (code : Schedule ι σ χ) (state : (ι' ⊕ σ') → R)
    (r : ι' ⊕ σ'), (∀ s : σ, r ≠ .inr (work s)) →
    Schedule.execute constants (code.map (Instruction.place inputs work coefficients)) state r = state r

/-- Sequential composition executes the first schedule and then the
second on the resulting register state. -/
abbrev ExecuteAppend {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} [DecidableEq ι] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (first second : Schedule ι σ χ) (state : (ι ⊕ σ) → R),
    Schedule.execute constants (first ++ second) state =
      Schedule.execute constants second (Schedule.execute constants first state)

/-- Instructions never change read-only input registers. -/
abbrev ExecuteInput {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} [DecidableEq ι] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (code : Schedule ι σ χ) (state : (ι ⊕ σ) → R) (i : ι),
    Schedule.execute constants code state (.inl i) = state (.inl i)

/-- The read-only input invariant for the exact prefix states used in
`Program.SeparatedProducts`, including prefixes ending before the first
instruction or beyond the end of the code. -/
abbrev ProgramPrefixInput {R : Type u} [CommRing R]
    {ι : Type v} {ο : Type w} [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (p : Program R ι ο) (input : ι → R) (k : ℕ) (i : ι),
    p.prefixState input k (.inl i) = input i

/-- Placing an instruction does not change either arithmetic count. -/
abbrev PlacedInstructionCounts
    {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'}
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') : Prop :=
  ∀ op : Instruction ι σ χ,
    (op.place inputs work coefficients).cost = op.cost ∧
    (op.place inputs work coefficients).variableProducts = op.variableProducts

/-- Placing a child schedule adds no arithmetic or variable products. -/
abbrev PlacedScheduleCounts
    {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'}
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') : Prop :=
  ∀ code : Schedule ι σ χ,
    Schedule.cost (code.map (Instruction.place inputs work coefficients)) = Schedule.cost code ∧
    Schedule.variableProducts (code.map (Instruction.place inputs work coefficients)) =
      Schedule.variableProducts code

/-- Counts add under sequential composition of schedules. -/
abbrev ScheduleAppendCounts
    {ι : Type v} {σ : Type w} {χ : Type z} : Prop :=
  ∀ first second : Schedule ι σ χ,
    Schedule.cost (first ++ second) = Schedule.cost first + Schedule.cost second ∧
    Schedule.variableProducts (first ++ second) =
      Schedule.variableProducts first + Schedule.variableProducts second

/-- Zero variable-product count certifies absence of every multiplication
instruction. Used for the fixed linear transformations in both algorithms. -/
abbrev ScheduleZeroProductsNoMultiply {ι : Type v} {σ : Type w} {χ : Type z} : Prop :=
  ∀ code : Schedule ι σ χ, Schedule.variableProducts code = 0 →
    ∀ (d : σ) (a b : ι ⊕ σ), Instruction.multiply d a b ∉ code

/-- A linear-stage schedule with no multiplication instructions
automatically satisfies the separated-product requirement. -/
abbrev ScheduleZeroProductsSeparated {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} [DecidableEq ι] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (code : Schedule (Bool × ι) σ χ),
    Schedule.variableProducts code = 0 → Schedule.SeparatedProducts constants code

/-- The corresponding certificate for complete fixed linear programs. -/
abbrev ProgramZeroProductsSeparated {R : Type u} [CommRing R]
    {ι : Type v} {ο : Type w} [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ p : Program R (Bool × ι) ο, p.variableProducts = 0 → p.SeparatedProducts

end Statements
end MachineProofs.Arithmetic

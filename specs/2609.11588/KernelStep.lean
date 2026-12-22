module

public import specs.«2609.11588».NonrecursiveExtension
public import specs.«2609.11588».RecursiveLinear
public import specs.Arithmetic.Separation

/-!
# One complete counted step of the two-call kernel

Source: `sources/2609.11588/main.tex`, Algorithm `alg:multiplication`,
Theorem `thm:two-call`, and the sequential frame reuse in Proposition
`prop:workspace`.

Both recursive calls execute the same supplied child program in the
same frame and share its constant pool. The plus result is saved before
that frame is reused for the minus call. Operand preparation and final
recombination are the verified base-ring linear programs; the
nonrecursive term is the verified general-fusion program.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- One represented coefficient coordinate in a standard-basis array. -/
abbrev CoefficientIndex (model : CoefficientModel R S) (n : ℕ) := (Fin n → Bool) × Fin model.dimension

/-- A recursive child program accepts two represented arrays. -/
abbrev KernelChildProgram (model : CoefficientModel R S) (n : ℕ) :=
  Program R (Bool × CoefficientIndex model n) (CoefficientIndex model n)

/-- Writable frame of a complete called subroutine, including its output. -/
abbrev CallRegisters {ι ο : Type} (p : Program R ι ο) := ο ⊕ Fin p.workspace

/-- Its original constants plus its shared initialization zero. -/
abbrev CallPool {ι ο : Type} (p : Program R ι ο) := Option (Fin p.constantCount)

/-- Buffers for the two prepared child operands, the saved plus output,
and separate local-program frames. Only one recursive child frame occurs. -/
abbrev KernelStepRegisters (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) :=
  ((Bool × CoefficientIndex model n) ⊕ CoefficientIndex model n) ⊕
    (CallRegisters (nonrecursiveExtensionProgram model μ n) ⊕
      (CallRegisters (operandProgram model ρ n) ⊕
        (CallRegisters (operandProgram model (-ρ) n) ⊕
          (CallRegisters child ⊕ CallRegisters (recombinationProgram model half ρinv n)))))

/-- Each local pool occurs once. In particular the child pool is shared
by the two recursive executions rather than duplicated. -/
abbrev KernelStepPool (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) :=
  CallPool (nonrecursiveExtensionProgram model μ n) ⊕
    (CallPool (operandProgram model ρ n) ⊕
      (CallPool (operandProgram model (-ρ) n) ⊕
        (CallPool child ⊕ CallPool (recombinationProgram model half ρinv n))))

/-- Equality of fixed symbolic frame names is independent of all inputs. -/
noncomputable instance (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) : DecidableEq (KernelStepRegisters model μ half ρ ρinv n child) :=
  Classical.decEq _

/-- The single shared pool's values are the original local-program
constants, together with their initialization zeros. -/
noncomputable def kernelStepConstants (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) : KernelStepPool model μ half ρ ρinv n child → R :=
  Sum.elim (nonrecursiveExtensionProgram model μ n).callConstants
    (Sum.elim (operandProgram model ρ n).callConstants
      (Sum.elim (operandProgram model (-ρ) n).callConstants
        (Sum.elim child.callConstants (recombinationProgram model half ρinv n).callConstants)))

/-- One prepared child-input buffer (`false` for the first original operand). -/
def kernelOperandRegister (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (side : Bool) (i : CoefficientIndex model n) :
    KernelStepRegisters model μ half ρ ρinv n child := .inl (.inl (side, i))

/-- The saved plus output, outside the reused recursive frame. -/
def kernelSavedRegister (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (i : CoefficientIndex model n) :
    KernelStepRegisters model μ half ρ ρinv n child := .inl (.inr i)

/-- Frame of the nonrecursive general-fusion program. -/
def kernelNonrecursiveFrame (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (r : CallRegisters (nonrecursiveExtensionProgram model μ n)) :
    KernelStepRegisters model μ half ρ ρinv n child := .inr (.inl r)

/-- Frame of the plus operand-preparation program, reused for both operands. -/
def kernelPlusFrame (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (r : CallRegisters (operandProgram model ρ n)) :
    KernelStepRegisters model μ half ρ ρinv n child := .inr (.inr (.inl r))

/-- Frame of the minus operand-preparation program, reused for both operands. -/
def kernelMinusFrame (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (r : CallRegisters (operandProgram model (-ρ) n)) :
    KernelStepRegisters model μ half ρ ρinv n child := .inr (.inr (.inr (.inl r)))

/-- The one child frame used for both recursive calls. -/
def kernelChildFrame (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (r : CallRegisters child) :
    KernelStepRegisters model μ half ρ ρinv n child := .inr (.inr (.inr (.inr (.inl r))))

/-- The final recombination frame; its output is the parent output. -/
def kernelRecombinationFrame (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (r : CallRegisters (recombinationProgram model half ρinv n)) :
    KernelStepRegisters model μ half ρ ρinv n child := .inr (.inr (.inr (.inr (.inr r))))

/-- Compute the nonrecursive term directly from the original parent inputs. -/
noncomputable def kernelNonrecursiveCall (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) :
    Schedule (Bool × CoefficientIndex model (n + 1)) (KernelStepRegisters model μ half ρ ρinv n child)
      (KernelStepPool model μ half ρ ρinv n child) :=
  (nonrecursiveExtensionProgram model μ n).placedCall Sum.inl
    (kernelNonrecursiveFrame model μ half ρ ρinv n child) Sum.inl

/-- Prepare one original operand with the plus root. -/
noncomputable def kernelPlusCall (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (side : Bool) :
    Schedule (Bool × CoefficientIndex model (n + 1)) (KernelStepRegisters model μ half ρ ρinv n child)
      (KernelStepPool model μ half ρ ρinv n child) :=
  (operandProgram model ρ n).placedCall (fun i => .inl (side, i))
    (kernelPlusFrame model μ half ρ ρinv n child) (fun c => .inr (.inl c))

/-- Prepare one original operand with the minus root. -/
noncomputable def kernelMinusCall (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (side : Bool) :
    Schedule (Bool × CoefficientIndex model (n + 1)) (KernelStepRegisters model μ half ρ ρinv n child)
      (KernelStepPool model μ half ρ ρinv n child) :=
  (operandProgram model (-ρ) n).placedCall (fun i => .inl (side, i))
    (kernelMinusFrame model μ half ρ ρinv n child) (fun c => .inr (.inr (.inl c)))

/-- Copy a prepared plus or minus operand into its child-input buffer. -/
noncomputable def kernelCopyOperand (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (minus side : Bool) :
    Schedule (Bool × CoefficientIndex model (n + 1)) (KernelStepRegisters model μ half ρ ρinv n child)
      (KernelStepPool model μ half ρ ρinv n child) :=
  placedArray (fun i => .inr (if minus then kernelMinusFrame model μ half ρ ρinv n child (.inl i)
      else kernelPlusFrame model μ half ρ ρinv n child (.inl i)))
    (kernelOperandRegister model μ half ρ ρinv n child side) (Fin.elim0 : Fin 0 → _) Finset.univ.toList
    (fun i => (InputOperation.copy i : InputOperation (CoefficientIndex model n) (Fin 0)))

/-- Prepare both operands with one sign, saving the first result
before reusing that sign's preparation frame for the second input. -/
noncomputable def kernelPrepareOperands (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (minus : Bool) :
    Schedule (Bool × CoefficientIndex model (n + 1)) (KernelStepRegisters model μ half ρ ρinv n child)
      (KernelStepPool model μ half ρ ρinv n child) :=
  (if minus then kernelMinusCall model μ half ρ ρinv n child false else kernelPlusCall model μ half ρ ρinv n child false) ++
    kernelCopyOperand model μ half ρ ρinv n child minus false ++
    (if minus then kernelMinusCall model μ half ρ ρinv n child true else kernelPlusCall model μ half ρ ρinv n child true) ++
    kernelCopyOperand model μ half ρ ρinv n child minus true

/-- The selected plus/minus fixed `R`-linear preparation map. -/
noncomputable def kernelOperandMap (model : CoefficientModel R S) (ρ : S) (n : ℕ) (minus : Bool) :
    (CoefficientIndex model (n + 1) → R) →ₗ[R] (CoefficientIndex model n → R) :=
  if minus then operandLinearMap model (-ρ) n else operandLinearMap model ρ n

/-- Execute the supplied child on the current two prepared buffers. -/
noncomputable def kernelRecursiveCall (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) :
    Schedule (Bool × CoefficientIndex model (n + 1)) (KernelStepRegisters model μ half ρ ρinv n child)
      (KernelStepPool model μ half ρ ρinv n child) :=
  child.placedCall (fun j => .inr (kernelOperandRegister model μ half ρ ρinv n child j.1 j.2))
    (kernelChildFrame model μ half ρ ρinv n child) (fun c => .inr (.inr (.inr (.inl c))))

/-- Save the plus result before executing the minus call in the same frame. -/
noncomputable def kernelSavePlus (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) :
    Schedule (Bool × CoefficientIndex model (n + 1)) (KernelStepRegisters model μ half ρ ρinv n child)
      (KernelStepPool model μ half ρ ρinv n child) :=
  placedArray (fun i => .inr (kernelChildFrame model μ half ρ ρinv n child (.inl i)))
    (kernelSavedRegister model μ half ρ ρinv n child) (Fin.elim0 : Fin 0 → _) Finset.univ.toList
    (fun i => (InputOperation.copy i : InputOperation (CoefficientIndex model n) (Fin 0)))

/-- Recombination reads the nonrecursive frame, saved plus output,
and current minus output from their disjoint locations. -/
def kernelRecombinationInputs (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (j : RecombinationInput n × Fin model.dimension) :
    (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child :=
  match j.1 with
  | .inl i => .inr (kernelNonrecursiveFrame model μ half ρ ρinv n child (.inl (i, j.2)))
  | .inr (false, i) => .inr (kernelSavedRegister model μ half ρ ρinv n child (i, j.2))
  | .inr (true, i) => .inr (kernelChildFrame model μ half ρ ρinv n child (.inl (i, j.2)))

/-- Run the verified linear recombination program on the three stored results. -/
noncomputable def kernelRecombinationCall (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) :
    Schedule (Bool × CoefficientIndex model (n + 1)) (KernelStepRegisters model μ half ρ ρinv n child)
      (KernelStepPool model μ half ρ ρinv n child) :=
  (recombinationProgram model half ρinv n).placedCall
    (kernelRecombinationInputs model μ half ρ ρinv n child)
    (kernelRecombinationFrame model μ half ρ ρinv n child) (fun c => .inr (.inr (.inr (.inr c))))

/-- Every instruction in one complete parent call, in depth-first order. -/
noncomputable def kernelStepSchedule (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) :
    Schedule (Bool × CoefficientIndex model (n + 1)) (KernelStepRegisters model μ half ρ ρinv n child)
      (KernelStepPool model μ half ρ ρinv n child) :=
  kernelNonrecursiveCall model μ half ρ ρinv n child ++
  kernelPrepareOperands model μ half ρ ρinv n child false ++
  kernelRecursiveCall model μ half ρ ρinv n child ++ kernelSavePlus model μ half ρ ρinv n child ++
  kernelPrepareOperands model μ half ρ ρinv n child true ++
  kernelRecursiveCall model μ half ρ ρinv n child ++ kernelRecombinationCall model μ half ρ ρinv n child

/-- The complete counted parent program, with only one occurrence of
the recursive child's workspace and constant pool in auxiliary storage. -/
noncomputable def kernelStepProgram (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) : KernelChildProgram model (n + 1) :=
  assembleProgram (Fintype.equivFin (KernelStepRegisters model μ half ρ ρinv n child))
    (Fintype.equivFin (KernelStepPool model μ half ρ ρinv n child))
    (kernelStepConstants model μ half ρ ρinv n child) (kernelStepSchedule model μ half ρ ρinv n child)
    (fun i => .inr (kernelRecombinationFrame model μ half ρ ρinv n child (.inl i)))

/-- The nonrecursive output and two prepared child results supplied
to recombination, stated as values of the actual subroutine programs. -/
noncomputable def kernelStepData (model : CoefficientModel R S) (μ : ℕ → R) (_half ρ _ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (input : (Bool × CoefficientIndex model (n + 1)) → R) :
    (RecombinationInput n × Fin model.dimension) → R :=
  fun j =>
    match j.1 with
    | .inl i => (nonrecursiveExtensionProgram model μ n).run input (i, j.2)
    | .inr (sign, i) => child.run
        (fun a => kernelOperandMap model ρ n sign (fun k => input (a.1, k)) a.2) (i, j.2)

/-- The value obtained by the staged computation, stated in terms
of actual local program runs and the verified preparation linear maps.
This definition assigns no unit-cost oracle status to those calls. -/
noncomputable def kernelStepResult (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
    (child : KernelChildProgram model n) (input : (Bool × CoefficientIndex model (n + 1)) → R) :
    CoefficientIndex model (n + 1) → R :=
  (recombinationProgram model half ρinv n).run (kernelStepData model μ half ρ ρinv n child input)

/-- One two-call step over the coefficient algebra, with an arbitrary
exact lower-level function `F`. This is the value-level formula in the source. -/
def kernelStepValue (μ : ℕ → S) (half ρ ρinv : S) (n : ℕ)
    (F : Coordinates S n → Coordinates S n → Coordinates S n)
    (x y : Coordinates S (n + 1)) : Coordinates S (n + 1) :=
  recombine μ half ρinv n x y
    (F (left x + ρ • imaginaryPart (right x)) (left y + ρ • imaginaryPart (right y)))
    (F (left x + (-ρ) • imaginaryPart (right x)) (left y + (-ρ) • imaginaryPart (right y)))

namespace Statements

/-- Each of the five called programs writes an injective frame
disjoint from the actual input locations from which it reads. -/
abbrev KernelCallPlacements : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R) (half ρ ρinv : S) (n : ℕ)
  (child : KernelChildProgram model n),
  SafePlacement (Sum.inl : (Bool × CoefficientIndex model (n + 1)) →
    (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child)
      (kernelNonrecursiveFrame model μ half ρ ρinv n child) ∧
  (∀ side : Bool, SafePlacement (fun i => (Sum.inl (side, i) :
    (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child))
      (kernelPlusFrame model μ half ρ ρinv n child)) ∧
  (∀ side : Bool, SafePlacement (fun i => (Sum.inl (side, i) :
    (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child))
      (kernelMinusFrame model μ half ρ ρinv n child)) ∧
  SafePlacement (fun j : Bool × CoefficientIndex model n => (Sum.inr
    (kernelOperandRegister model μ half ρ ρinv n child j.1 j.2) :
      (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child))
      (kernelChildFrame model μ half ρ ρinv n child) ∧
  SafePlacement (kernelRecombinationInputs model μ half ρ ρinv n child)
    (kernelRecombinationFrame model μ half ρ ρinv n child)

/-- Operand copies read the selected preparation frame and write
separate child-input buffers, with no aliases among destinations. -/
abbrev KernelOperandCopyPlacement : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n) (minus side : Bool),
  SafePlacement (fun i => (Sum.inr (if minus then kernelMinusFrame model μ half ρ ρinv n child (.inl i)
    else kernelPlusFrame model μ half ρ ρinv n child (.inl i)) :
      (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child))
    (kernelOperandRegister model μ half ρ ρinv n child side)

/-- The saved plus array is disjoint from the reused child frame. -/
abbrev KernelSavePlacement : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n),
  SafePlacement (fun i => (Sum.inr (kernelChildFrame model μ half ρ ρinv n child (.inl i)) :
    (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child))
    (kernelSavedRegister model μ half ρ ρinv n child)

/-- A single preparation call computes the chosen fixed `R`-linear
map on one original operand, independently of old frame contents. -/
abbrev KernelPreparationCallCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n) (minus side : Bool)
  (state : ((Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child) → R)
  (i : CoefficientIndex model n),
  Schedule.execute (kernelStepConstants model μ half ρ ρinv n child)
      (if minus then kernelMinusCall model μ half ρ ρinv n child side else kernelPlusCall model μ half ρ ρinv n child side)
      state (.inr (if minus then kernelMinusFrame model μ half ρ ρinv n child (.inl i)
        else kernelPlusFrame model μ half ρ ρinv n child (.inl i))) =
    kernelOperandMap model ρ n minus (fun j => state (.inl (side, j))) i

/-- Copying a prepared coordinate reads precisely the chosen sign's output. -/
abbrev KernelCopyCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n) (minus side : Bool)
  (state : ((Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child) → R)
  (i : CoefficientIndex model n),
  Schedule.execute (kernelStepConstants model μ half ρ ρinv n child)
      (kernelCopyOperand model μ half ρ ρinv n child minus side) state
      (.inr (kernelOperandRegister model μ half ρ ρinv n child side i)) =
    state (.inr (if minus then kernelMinusFrame model μ half ρ ρinv n child (.inl i)
      else kernelPlusFrame model μ half ρ ρinv n child (.inl i)))

/-- Saving a plus coordinate reads the completed recursive output. -/
abbrev KernelSaveCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n)
  (state : ((Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child) → R)
  (i : CoefficientIndex model n),
  Schedule.execute (kernelStepConstants model μ half ρ ρinv n child)
      (kernelSavePlus model μ half ρ ρinv n child) state (.inr (kernelSavedRegister model μ half ρ ρinv n child i)) =
    state (.inr (kernelChildFrame model μ half ρ ρinv n child (.inl i)))

/-- Exact arithmetic counts of all five called program types. The
child appears once here; its schedule is executed twice in the parent. -/
abbrev KernelCallCounts : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n),
  (Schedule.cost (kernelNonrecursiveCall model μ half ρ ρinv n child) =
      (6 * model.dimension ^ 2 + 12 * model.dimension ^ 3) * 2 ^ n ∧
    Schedule.variableProducts (kernelNonrecursiveCall model μ half ρ ρinv n child) = 6 * model.dimension ^ 2 * 2 ^ n) ∧
  (∀ side : Bool, Schedule.cost (kernelPlusCall model μ half ρ ρinv n child side) = 4 * model.dimension ^ 2 * 2 ^ n ∧
    Schedule.variableProducts (kernelPlusCall model μ half ρ ρinv n child side) = 0) ∧
  (∀ side : Bool, Schedule.cost (kernelMinusCall model μ half ρ ρinv n child side) = 4 * model.dimension ^ 2 * 2 ^ n ∧
    Schedule.variableProducts (kernelMinusCall model μ half ρ ρinv n child side) = 0) ∧
  (Schedule.cost (kernelRecursiveCall model μ half ρ ρinv n child) = child.cost ∧
    Schedule.variableProducts (kernelRecursiveCall model μ half ρ ρinv n child) = child.variableProducts) ∧
  (Schedule.cost (kernelRecombinationCall model μ half ρ ρinv n child) = 12 * model.dimension ^ 2 * 2 ^ n ∧
    Schedule.variableProducts (kernelRecombinationCall model μ half ρ ρinv n child) = 0)

/-- Copies perform no ring arithmetic and no variable multiplication. -/
abbrev KernelCopyCounts : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n) (minus side : Bool),
  Schedule.cost (kernelCopyOperand model μ half ρ ρinv n child minus side) = 0 ∧
  Schedule.variableProducts (kernelCopyOperand model μ half ρ ρinv n child minus side) = 0 ∧
  Schedule.cost (kernelSavePlus model μ half ρ ρinv n child) = 0 ∧
  Schedule.variableProducts (kernelSavePlus model μ half ρ ρinv n child) = 0

/-- Preparing both operands with either sign has linear work and no
new variable multiplication, including both complete initialized calls. -/
abbrev KernelPrepareCounts : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n) (minus : Bool),
  Schedule.cost (kernelPrepareOperands model μ half ρ ρinv n child minus) = 8 * model.dimension ^ 2 * 2 ^ n ∧
  Schedule.variableProducts (kernelPrepareOperands model μ half ρ ρinv n child minus) = 0

/-- The actual full parent instruction list executes two child calls
and linear-size local work; no oracle calls are counted as single operations. -/
abbrev KernelStepScheduleCounts : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n),
  Schedule.cost (kernelStepSchedule model μ half ρ ρinv n child) =
      2 * child.cost + (34 * model.dimension ^ 2 + 12 * model.dimension ^ 3) * 2 ^ n ∧
  Schedule.variableProducts (kernelStepSchedule model μ half ρ ρinv n child) =
      2 * child.variableProducts + 6 * model.dimension ^ 2 * 2 ^ n

/-- Auxiliary storage contains one child pool and frame, all local
program pools/frames, the operand buffers, and the saved plus array.
In contrast to time, the child storage occurs with coefficient one. -/
abbrev KernelStepStorage : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n),
  (kernelStepProgram model μ half ρ ρinv n child).auxiliaryStorage = child.auxiliaryStorage +
    (12 * model.dimension ^ 3 + 26 * model.dimension ^ 2 + 18 * model.dimension) * 2 ^ n + 10

/-- Preparation calls preserve registers outside both possible
preparation frames; in particular they preserve operand buffers. -/
abbrev KernelPreparationCallOutside : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n) (minus side : Bool)
  (state : ((Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child) → R)
  (r : (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child),
  (∀ s, r ≠ .inr (kernelPlusFrame model μ half ρ ρinv n child s)) →
  (∀ s, r ≠ .inr (kernelMinusFrame model μ half ρ ρinv n child s)) →
  Schedule.execute (kernelStepConstants model μ half ρ ρinv n child)
    (if minus then kernelMinusCall model μ half ρ ρinv n child side else kernelPlusCall model μ half ρ ρinv n child side)
    state r = state r

/-- Operand copies preserve every location outside their one destination buffer. -/
abbrev KernelCopyOutside : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n) (minus side : Bool)
  (state : ((Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child) → R)
  (r : (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child),
  (∀ i, r ≠ .inr (kernelOperandRegister model μ half ρ ρinv n child side i)) →
  Schedule.execute (kernelStepConstants model μ half ρ ρinv n child)
    (kernelCopyOperand model μ half ρ ρinv n child minus side) state r = state r

/-- Saving the plus result preserves every other parent register. -/
abbrev KernelSaveOutside : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n)
  (state : ((Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child) → R)
  (r : (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child),
  (∀ i, r ≠ .inr (kernelSavedRegister model μ half ρ ρinv n child i)) →
  Schedule.execute (kernelStepConstants model μ half ρ ρinv n child)
    (kernelSavePlus model μ half ρ ρinv n child) state r = state r

/-- Preparing both operands computes the selected fixed `R`-linear
map in each buffer, including preservation of the first operand while
the preparation frame is reused for the second. -/
abbrev KernelPrepareCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n) (minus side : Bool)
  (state : ((Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child) → R)
  (i : CoefficientIndex model n),
  Schedule.execute (kernelStepConstants model μ half ρ ρinv n child)
    (kernelPrepareOperands model μ half ρ ρinv n child minus) state
      (.inr (kernelOperandRegister model μ half ρ ρinv n child side i)) =
    kernelOperandMap model ρ n minus (fun j => state (.inl (side, j))) i

/-- Preparing operands preserves all other frames and the saved plus
array, so recursive calls can reuse their one writable child frame. -/
abbrev KernelPrepareOutside : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n) (minus : Bool)
  (state : ((Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child) → R)
  (r : (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child),
  (∀ s, r ≠ .inr (kernelPlusFrame model μ half ρ ρinv n child s)) →
  (∀ s, r ≠ .inr (kernelMinusFrame model μ half ρ ρinv n child s)) →
  (∀ (side : Bool) (i : CoefficientIndex model n), r ≠ .inr (kernelOperandRegister model μ half ρ ρinv n child side i)) →
  Schedule.execute (kernelStepConstants model μ half ρ ρinv n child)
    (kernelPrepareOperands model μ half ρ ρinv n child minus) state r = state r

/-- Exact value of the initialized recursive child call on its two buffers. -/
abbrev KernelRecursiveCallCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n)
  (state : ((Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child) → R)
  (i : CoefficientIndex model n),
  Schedule.execute (kernelStepConstants model μ half ρ ρinv n child)
    (kernelRecursiveCall model μ half ρ ρinv n child) state (.inr (kernelChildFrame model μ half ρ ρinv n child (.inl i))) =
      child.run (fun j => state (.inr (kernelOperandRegister model μ half ρ ρinv n child j.1 j.2))) i

/-- The nonrecursive call reads the original parent inputs and computes
the actual previously verified fusion program. -/
abbrev KernelNonrecursiveCallCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n)
  (state : ((Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child) → R)
  (i : CoefficientIndex model (n + 1)),
  Schedule.execute (kernelStepConstants model μ half ρ ρinv n child)
    (kernelNonrecursiveCall model μ half ρ ρinv n child) state
      (.inr (kernelNonrecursiveFrame model μ half ρ ρinv n child (.inl i))) =
    (nonrecursiveExtensionProgram model μ n).run (fun j => state (.inl j)) i

/-- The final call reads exactly the three stored component arrays. -/
abbrev KernelRecombinationCallCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n)
  (state : ((Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child) → R)
  (i : CoefficientIndex model (n + 1)),
  Schedule.execute (kernelStepConstants model μ half ρ ρinv n child)
    (kernelRecombinationCall model μ half ρ ρinv n child) state
      (.inr (kernelRecombinationFrame model μ half ρ ρinv n child (.inl i))) =
    (recombinationProgram model half ρinv n).run (fun j => state (kernelRecombinationInputs model μ half ρ ρinv n child j)) i

/-- The entire parent step, from arbitrary old frame contents, has
exactly the staged value specified above. -/
abbrev KernelStepScheduleCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n)
  (state : ((Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child) → R)
  (i : CoefficientIndex model (n + 1)),
  Schedule.execute (kernelStepConstants model μ half ρ ρinv n child)
    (kernelStepSchedule model μ half ρ ρinv n child) state
      (.inr (kernelRecombinationFrame model μ half ρ ρinv n child (.inl i))) =
    kernelStepResult model μ half ρ ρinv n child (fun j => state (.inl j)) i

/-- Compiling the parent frame preserves the staged value and exact
local-resource bounds on actual instruction execution. -/
abbrev KernelStepProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n),
  (kernelStepProgram model μ half ρ ρinv n child).Computes (kernelStepResult model μ half ρ ρinv n child) ∧
  (kernelStepProgram model μ half ρ ρinv n child).cost =
    2 * child.cost + (34 * model.dimension ^ 2 + 12 * model.dimension ^ 3) * 2 ^ n ∧
  (kernelStepProgram model μ half ρ ρinv n child).variableProducts =
    2 * child.variableProducts + 6 * model.dimension ^ 2 * 2 ^ n

/-- Each child variable multiplication remains separated after fixed
linear operand preparation and reuse of the initialized child frame. -/
abbrev KernelStepSeparated : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n),
  child.SeparatedProducts → (kernelStepProgram model μ half ρ ρinv n child).SeparatedProducts

/-- Correctness of the child on all coordinate representatives lifts
through the parent dataflow to the source's exact two-call formula. -/
abbrev KernelStepDecodeResult : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half ρ ρinv : S) (n : ℕ) (child : KernelChildProgram model n)
  (F : Coordinates S n → Coordinates S n → Coordinates S n),
  (∀ input : (Bool × CoefficientIndex model n) → R,
    decodeArray model (child.run input) = F (decodeArray model (fun i => input (false, i)))
      (decodeArray model (fun i => input (true, i)))) →
  ∀ input : (Bool × CoefficientIndex model (n + 1)) → R,
    decodeArray model (kernelStepResult model μ half ρ ρinv n child input) =
      kernelStepValue (fun k => algebraMap R S (μ k)) half ρ ρinv n F
        (decodeArray model (fun i => input (false, i))) (decodeArray model (fun i => input (true, i)))

/-- The generic two-call value is the positive-level branch of the
recursive kernel definition; the child level is `n+2` and parent is `n+3`. -/
abbrev KernelStepValueRecursion (μ : ℕ → S) (half : S) (ρ ρinv : ℕ → S) : Prop :=
  ∀ (n : ℕ) (x y : Coordinates S (n + 3)),
    kernelStepValue μ half (ρ (n + 3)) (ρinv (n + 3)) (n + 2)
      (recursiveAlternating μ half ρ ρinv (n + 2)) x y = recursiveAlternating μ half ρ ρinv (n + 3) x y

end Statements

end MachineProofs.CayleyDickson

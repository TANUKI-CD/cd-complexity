module

public import specs.«2609.11588».RootArithmetic
public import specs.«2609.11588».Main

/-!
# The full base-ring multiplication program

Source: `sources/2609.11588/main.tex`, Algorithm `alg:multiplication`,
Proposition `prop:correctness`, Theorem `thm:intro-main`, and the
auxiliary-storage convention of Proposition `prop:workspace`.

The root includes the imaginary operands, calls the actual expanded
kernel, evaluates the scalar and mixed terms over `R`, and applies the
fixed recovery form. Each stage is a counted arithmetic program; the
kernel is not treated as a unit-cost oracle. The construction deliberately
uses uniform rather than optimized constants.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Four disjoint complete call frames: preparation, kernel,
scalar/mixed terms, and recovery. All child outputs are counted here. -/
abbrev RootRegisters (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) :=
  CallRegisters (imaginaryInclusionProgram model n) ⊕
    (CallRegisters child ⊕ (CallRegisters (rootResidualProgram μ n) ⊕
      CallRegisters (rootRecoveryProgram model π n)))

/-- One shared occurrence of every stage's fixed coefficient pool,
including the zero used to initialize that stage's writable registers. -/
abbrev RootPool (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) :=
  CallPool (imaginaryInclusionProgram model n) ⊕
    (CallPool child ⊕ (CallPool (rootResidualProgram μ n) ⊕
      CallPool (rootRecoveryProgram model π n)))

/-- Register equality is a fixed finite combinatorial choice. -/
noncomputable instance (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) : DecidableEq (RootRegisters model μ π n child) := Classical.decEq _

/-- The root's fixed constant data, independent of the two inputs. -/
noncomputable def rootConstants (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) : RootPool model μ π n child → R :=
  Sum.elim (imaginaryInclusionProgram model n).callConstants
    (Sum.elim child.callConstants
      (Sum.elim (rootResidualProgram μ n).callConstants (rootRecoveryProgram model π n).callConstants))

/-- Complete frame of the two-operand imaginary inclusion. -/
def rootPreparationFrame (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) (r : CallRegisters (imaginaryInclusionProgram model n)) :
    RootRegisters model μ π n child := .inl r

/-- Complete frame of the expanded recursive kernel. -/
def rootKernelFrame (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) (r : CallRegisters child) :
    RootRegisters model μ π n child := .inr (.inl r)

/-- Complete frame of scalar and mixed reconstruction. -/
def rootResidualFrame (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) (r : CallRegisters (rootResidualProgram μ n)) :
    RootRegisters model μ π n child := .inr (.inr (.inl r))

/-- Complete frame of the final linear recovery. -/
def rootRecoveryFrame (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) (r : CallRegisters (rootRecoveryProgram model π n)) :
    RootRegisters model μ π n child := .inr (.inr (.inr r))

/-- The kernel reads the prepared imaginary operands. -/
def rootKernelInputs (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) (j : Bool × CoefficientIndex model n) :
    (Bool × (Fin n → Bool)) ⊕ RootRegisters model μ π n child :=
  .inr (rootPreparationFrame model μ π n child (.inl j))

/-- Recovery reads the scalar/mixed array and the represented kernel
array from their disjoint, completed frames. -/
def rootRecoveryInputs (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) :
    ((Fin n → Bool) ⊕ CoefficientIndex model n) →
      (Bool × (Fin n → Bool)) ⊕ RootRegisters model μ π n child :=
  Sum.elim (fun i => .inr (rootResidualFrame model μ π n child (.inl i)))
    (fun i => .inr (rootKernelFrame model μ π n child (.inl i)))

/-- Actual initialized inclusion call on the original read-only inputs. -/
noncomputable def rootPreparationCall (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) :
    Schedule (Bool × (Fin n → Bool)) (RootRegisters model μ π n child) (RootPool model μ π n child) :=
  (imaginaryInclusionProgram model n).placedCall Sum.inl
    (rootPreparationFrame model μ π n child) Sum.inl

/-- Actual initialized call of the supplied recursive program. -/
noncomputable def rootKernelCall (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) :
    Schedule (Bool × (Fin n → Bool)) (RootRegisters model μ π n child) (RootPool model μ π n child) :=
  child.placedCall (rootKernelInputs model μ π n child) (rootKernelFrame model μ π n child)
    (fun c => .inr (.inl c))

/-- Actual initialized scalar/mixed reconstruction call on raw inputs. -/
noncomputable def rootResidualCall (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) :
    Schedule (Bool × (Fin n → Bool)) (RootRegisters model μ π n child) (RootPool model μ π n child) :=
  (rootResidualProgram μ n).placedCall Sum.inl (rootResidualFrame model μ π n child)
    (fun c => .inr (.inr (.inl c)))

/-- Actual initialized recovery and addition call. -/
noncomputable def rootRecoveryCall (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) :
    Schedule (Bool × (Fin n → Bool)) (RootRegisters model μ π n child) (RootPool model μ π n child) :=
  (rootRecoveryProgram model π n).placedCall (rootRecoveryInputs model μ π n child)
    (rootRecoveryFrame model μ π n child) (fun c => .inr (.inr (.inr c)))

/-- Full root instruction list in execution order. -/
noncomputable def rootSchedule (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) :
    Schedule (Bool × (Fin n → Bool)) (RootRegisters model μ π n child) (RootPool model μ π n child) :=
  rootPreparationCall model μ π n child ++ rootKernelCall model μ π n child ++
    rootResidualCall model μ π n child ++ rootRecoveryCall model μ π n child

/-- Compile the full root frame and all constant data into a program. -/
noncomputable def rootProgram (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) : Program R (Bool × (Fin n → Bool)) (Fin n → Bool) :=
  assembleProgram (Fintype.equivFin (RootRegisters model μ π n child))
    (Fintype.equivFin (RootPool model μ π n child)) (rootConstants model μ π n child)
    (rootSchedule model μ π n child) (fun i => .inr (rootRecoveryFrame model μ π n child (.inl i)))

/-- The two completed arrays read by the last call, expressed using
actual program runs and the verified fixed preparation map. -/
noncomputable def rootData (model : CoefficientModel R S) (μ : ℕ → R) (n : ℕ)
    (child : KernelChildProgram model n) (input : (Bool × (Fin n → Bool)) → R) :
    ((Fin n → Bool) ⊕ CoefficientIndex model n) → R :=
  Sum.elim ((rootResidualProgram μ n).run input)
    (child.run (fun j => imaginaryInclusionMap model n (fun i => input (j.1, i)) j.2))

/-- Staged output value, with every stage interpreted as actual code. -/
noncomputable def rootResult (model : CoefficientModel R S) (μ : ℕ → R) (π : S →ₗ[R] R) (n : ℕ)
    (child : KernelChildProgram model n) (input : (Bool × (Fin n → Bool)) → R) : Coordinates R n :=
  (rootRecoveryProgram model π n).run (rootData model μ n child input)

/-- The complete family, using the fully expanded recursive kernel
over the finite coefficient model at every level. -/
noncomputable def multiplicationProgram (model : CoefficientModel R S) (μ : ℕ → R)
    (half : S) (ρ ρinv : ℕ → S) (π : S →ₗ[R] R) (n : ℕ) :
    Program R (Bool × (Fin n → Bool)) (Fin n → Bool) :=
  rootProgram model μ π n (kernelProgram model μ half ρ ρinv n)

namespace Statements

/-- Every call frame is injective and disjoint from its actual input
addresses, including the two calls that read completed internal arrays. -/
abbrev RootCallPlacements : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (π : S →ₗ[R] R) (n : ℕ) (child : KernelChildProgram model n),
  SafePlacement (Sum.inl : (Bool × (Fin n → Bool)) →
    (Bool × (Fin n → Bool)) ⊕ RootRegisters model μ π n child) (rootPreparationFrame model μ π n child) ∧
  SafePlacement (rootKernelInputs model μ π n child) (rootKernelFrame model μ π n child) ∧
  SafePlacement (Sum.inl : (Bool × (Fin n → Bool)) →
    (Bool × (Fin n → Bool)) ⊕ RootRegisters model μ π n child) (rootResidualFrame model μ π n child) ∧
  SafePlacement (rootRecoveryInputs model μ π n child) (rootRecoveryFrame model μ π n child)

/-- Placing and initializing the four actual root calls preserves
each program's arithmetic cost and variable-product count. -/
abbrev RootCallCounts : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (π : S →ₗ[R] R) (n : ℕ) (child : KernelChildProgram model n),
  ((rootPreparationCall model μ π n child).cost = 4 * model.dimension * 2 ^ n ∧
    (rootPreparationCall model μ π n child).variableProducts = 0) ∧
  ((rootKernelCall model μ π n child).cost = child.cost ∧
    (rootKernelCall model μ π n child).variableProducts = child.variableProducts) ∧
  ((rootResidualCall model μ π n child).cost = 12 * 2 ^ n ∧
    (rootResidualCall model μ π n child).variableProducts = 4 * 2 ^ n) ∧
  ((rootRecoveryCall model μ π n child).cost = (2 + 2 * model.dimension) * 2 ^ n ∧
    (rootRecoveryCall model μ π n child).variableProducts = 0)

/-- Exact linear arithmetic overhead of the complete root schedule;
the supplied kernel retains all its actual execution costs. -/
abbrev RootScheduleCounts : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (π : S →ₗ[R] R) (n : ℕ) (child : KernelChildProgram model n),
  (rootSchedule model μ π n child).cost = child.cost + (14 + 6 * model.dimension) * 2 ^ n ∧
  (rootSchedule model μ π n child).variableProducts = child.variableProducts + 4 * 2 ^ n

/-- All four complete frames and pools have linear additional
storage; no coefficient data of any stage is omitted. -/
abbrev RootProgramStorage : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (π : S →ₗ[R] R) (n : ℕ) (child : KernelChildProgram model n),
  (rootProgram model μ π n child).auxiliaryStorage =
    child.auxiliaryStorage + (19 + 11 * model.dimension) * 2 ^ n + 8

/-- The staged value follows from actual root-schedule execution,
starting from arbitrary old writable-frame contents. -/
abbrev RootScheduleCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (π : S →ₗ[R] R) (n : ℕ) (child : KernelChildProgram model n)
  (state : ((Bool × (Fin n → Bool)) ⊕ RootRegisters model μ π n child) → R) (i : Fin n → Bool),
  Schedule.execute (rootConstants model μ π n child) (rootSchedule model μ π n child) state
    (.inr (rootRecoveryFrame model μ π n child (.inl i))) =
      rootResult model μ π n child (fun j => state (.inl j)) i

/-- Compiled root correctness and exact arithmetic counts. -/
abbrev RootProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (π : S →ₗ[R] R) (n : ℕ) (child : KernelChildProgram model n),
  (rootProgram model μ π n child).Computes (rootResult model μ π n child) ∧
  (rootProgram model μ π n child).cost = child.cost + (14 + 6 * model.dimension) * 2 ^ n ∧
  (rootProgram model μ π n child).variableProducts = child.variableProducts + 4 * 2 ^ n

/-- Fixed linear inclusion and recovery preserve the child's
separated multiplications; residual products are separated as well. -/
abbrev RootProgramSeparated : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (π : S →ₗ[R] R) (n : ℕ) (child : KernelChildProgram model n),
  child.SeparatedProducts → (rootProgram model μ π n child).SeparatedProducts

/-- Proposition `prop:correctness` for the concrete expanded program
over `R`, using the source's coefficient-algebra hypotheses. -/
abbrev MultiplicationProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half : R) (ρ ρinv : ℕ → S) (π : S →ₗ[R] R), half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (μ k)) (algebraMap R S half) ρ ρinv → π 1 = 1 →
  ∀ n : ℕ, (multiplicationProgram model μ (algebraMap R S half) ρ ρinv π n).Computes
    (fun input => multiply μ n (fun i => input (false, i)) (fun i => input (true, i)))

/-- Uniform resources and separated variable products for the
complete program, with constants independent of level and inputs. -/
abbrev MultiplicationProgramResources : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half : S) (ρ ρinv : ℕ → S) (π : S →ₗ[R] R) (n : ℕ), 1 ≤ n →
  (multiplicationProgram model μ half ρ ρinv π n).SeparatedProducts ∧
  (multiplicationProgram model μ half ρ ρinv π n).cost ≤
    (kernelTimeConstant model + 14 + 6 * model.dimension) * n * 2 ^ n ∧
  (multiplicationProgram model μ half ρ ρinv π n).auxiliaryStorage ≤
    (kernelStorageConstant model + 27 + 11 * model.dimension) * 2 ^ n

end Statements
end MachineProofs.CayleyDickson

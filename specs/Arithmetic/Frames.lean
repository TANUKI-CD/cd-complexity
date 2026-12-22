module

public import specs.Arithmetic.Tabulation

/-!
# Compiling finite register frames into complete programs

Internal implementation of the sequential workspace evaluation in
`sources/2609.11588/main.tex`, Proposition `prop:workspace`, and
`sources/quasilinear-loop-algebras/main.tex`, Proposition
`prop:loop-correctness`.

A schedule can use a finite type of symbolic register names while it
is being constructed. The compiler below enumerates those names into
the program's physical workspace and likewise enumerates a shared
constant pool. It finishes by copying the selected results into the
designated output array. These copies perform no ring arithmetic.
Every temporary register and pool entry is counted in auxiliary storage.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z t

/-- Place the symbolic frame in physical workspace, leaving the
designated output array separate. The enumeration is bijective. -/
def frameAddresses {ι : Type v} {σ : Type z} {ο : Type w} {registerCount : ℕ}
    (registers : σ ≃ Fin registerCount) : (ι ⊕ σ) → ι ⊕ (ο ⊕ Fin registerCount) :=
  placeAddresses Sum.inl (fun s => .inr (registers s))

/-- Translate the original schedule's register and pool indices. -/
def placeFrameCode {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
    {registerCount constantCount : ℕ}
    (registers : σ ≃ Fin registerCount) (coefficients : χ ≃ Fin constantCount)
    (code : Schedule ι σ χ) : Schedule ι (ο ⊕ Fin registerCount) (Fin constantCount) :=
  code.map (Instruction.place Sum.inl (fun s => .inr (registers s)) coefficients)

/-- Copy selected logical results into the physical output array.
Sources may be original inputs or values computed in the symbolic frame. -/
noncomputable def copyFrameOutputs {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
    [Fintype ο] {registerCount constantCount : ℕ}
    (registers : σ ≃ Fin registerCount) (coefficients : χ ≃ Fin constantCount)
    (outputs : ο → ι ⊕ σ) : Schedule ι (ο ⊕ Fin registerCount) (Fin constantCount) :=
  (tabulateSchedule Finset.univ.toList id
    (fun o => (InputOperation.copy (outputs o) : InputOperation (ι ⊕ σ) χ))).map
      (Instruction.place (frameAddresses registers) Sum.inl coefficients)

/-- Assemble the schedule into an actual `Program`. Its workspace
and fixed data have their specified finite sizes, and its result is
given by the selected addresses after executing the original schedule. -/
noncomputable def assembleProgram {R : Type u} {ι : Type v} {σ : Type z}
    {ο : Type w} {χ : Type t} [Fintype ο] {registerCount constantCount : ℕ}
    (registers : σ ≃ Fin registerCount) (coefficients : χ ≃ Fin constantCount)
    (constants : χ → R) (code : Schedule ι σ χ) (outputs : ο → ι ⊕ σ) : Program R ι ο where
  constantCount := constantCount
  constants := fun j => constants (coefficients.symm j)
  workspace := registerCount
  code := placeFrameCode registers coefficients code ++ copyFrameOutputs registers coefficients outputs

namespace Statements

/-- The physical workspace does not alias original input ports. -/
abbrev FramePlacement {ι : Type v} {σ : Type z} {ο : Type w} {registerCount : ℕ} : Prop :=
  ∀ registers : σ ≃ Fin registerCount,
    SafePlacement (Sum.inl : ι → ι ⊕ (ο ⊕ Fin registerCount))
      (fun s : σ => (Sum.inr (registers s) : ο ⊕ Fin registerCount))

/-- Output copies write to a separate output array, so they do not
change any of the logical results being read from the symbolic frame. -/
abbrev OutputPlacement {ι : Type v} {σ : Type z} {ο : Type w} {registerCount : ℕ} : Prop :=
  ∀ registers : σ ≃ Fin registerCount,
    SafePlacement (frameAddresses (ι := ι) (ο := ο) registers)
      (Sum.inl : ο → ο ⊕ Fin registerCount)

/-- Initializing the physical writable cells to zero induces exactly
the zero initial state on the symbolic frame, with original inputs intact. -/
abbrev FrameInitialState {R : Type u} [Zero R]
    {ι : Type v} {σ : Type z} {ο : Type w} {registerCount : ℕ} : Prop :=
  ∀ (registers : σ ≃ Fin registerCount) (input : ι → R),
    (Sum.elim input (fun _ : ο ⊕ Fin registerCount => 0)) ∘ frameAddresses registers =
      Sum.elim input (fun _ : σ => 0)

/-- Executing the placed frame reproduces the symbolic schedule on
every logical address and for every prior physical register state. -/
abbrev FrameExecution {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ο] {registerCount constantCount : ℕ} : Prop :=
  ∀ (registers : σ ≃ Fin registerCount) (coefficients : χ ≃ Fin constantCount)
    (constants : χ → R) (code : Schedule ι σ χ) (state : (ι ⊕ (ο ⊕ Fin registerCount)) → R),
    (Schedule.execute (fun j => constants (coefficients.symm j))
      (placeFrameCode registers coefficients code) state) ∘ frameAddresses registers =
      Schedule.execute constants code (state ∘ frameAddresses registers)

/-- The output-copy phase reads precisely the selected logical
addresses, even when its writable output array contains old values. -/
abbrev CopyFrameOutputsExecution {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ο] [Fintype ο]
    {registerCount constantCount : ℕ} : Prop :=
  ∀ (registers : σ ≃ Fin registerCount) (coefficients : χ ≃ Fin constantCount)
    (constants : χ → R) (outputs : ο → ι ⊕ σ) (state : (ι ⊕ (ο ⊕ Fin registerCount)) → R) (o : ο),
    Schedule.execute (fun j => constants (coefficients.symm j))
      (copyFrameOutputs registers coefficients outputs) state (.inr (.inl o)) =
      state (frameAddresses registers (outputs o))

/-- The frame translation preserves arithmetic counts and the
output copies add no arithmetic or variable products. -/
abbrev FrameCounts {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t} [Fintype ο]
    {registerCount constantCount : ℕ} : Prop :=
  ∀ (registers : σ ≃ Fin registerCount) (coefficients : χ ≃ Fin constantCount)
    (code : Schedule ι σ χ) (outputs : ο → ι ⊕ σ),
    Schedule.cost (placeFrameCode (ο := ο) registers coefficients code) = Schedule.cost code ∧
    Schedule.variableProducts (placeFrameCode (ο := ο) registers coefficients code) =
      Schedule.variableProducts code ∧
    Schedule.cost (copyFrameOutputs registers coefficients outputs) = 0 ∧
    Schedule.variableProducts (copyFrameOutputs registers coefficients outputs) = 0

/-- The assembled program computes the exact symbolic-register
semantics; this is the bridge from constructed schedules to the main
theorems' `Program.Computes` conclusions. -/
abbrev AssembleProgramCorrect {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ο] [Fintype ο]
    {registerCount constantCount : ℕ} : Prop :=
  ∀ (registers : σ ≃ Fin registerCount) (coefficients : χ ≃ Fin constantCount)
    (constants : χ → R) (code : Schedule ι σ χ) (outputs : ο → ι ⊕ σ),
    (assembleProgram registers coefficients constants code outputs).Computes
      (fun input o => Schedule.execute constants code (Sum.elim input (fun _ => 0)) (outputs o))

/-- Exact arithmetic and storage counts of the assembled program.
The storage count includes the shared fixed-coefficient pool. -/
abbrev AssembleProgramCounts {R : Type u} {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
    [Fintype ο] {registerCount constantCount : ℕ} : Prop :=
  ∀ (registers : σ ≃ Fin registerCount) (coefficients : χ ≃ Fin constantCount)
    (constants : χ → R) (code : Schedule ι σ χ) (outputs : ο → ι ⊕ σ),
    (assembleProgram registers coefficients constants code outputs).cost = Schedule.cost code ∧
    (assembleProgram registers coefficients constants code outputs).variableProducts =
      Schedule.variableProducts code ∧
    (assembleProgram registers coefficients constants code outputs).auxiliaryStorage =
      constantCount + registerCount

/-- Before the original schedule ends, the assembled program's
prefix state agrees with the corresponding symbolic prefix on all
logical addresses. Needed to transfer separated-product certificates. -/
abbrev AssembleProgramPrefix {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ο] [Fintype ο]
    {registerCount constantCount : ℕ} : Prop :=
  ∀ (registers : σ ≃ Fin registerCount) (coefficients : χ ≃ Fin constantCount)
    (constants : χ → R) (code : Schedule ι σ χ) (outputs : ο → ι ⊕ σ)
    (input : ι → R) (k : ℕ), k ≤ code.length →
    ((assembleProgram registers coefficients constants code outputs).prefixState input k) ∘
        frameAddresses registers =
      Schedule.execute constants (code.take k) (Sum.elim input (fun _ => 0))

/-- The output-copy phase introduces no variable multiplication. -/
abbrev CopyFrameOutputsNoMultiply {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
    [Fintype ο] {registerCount constantCount : ℕ} : Prop :=
  ∀ (registers : σ ≃ Fin registerCount) (coefficients : χ ≃ Fin constantCount)
    (outputs : ο → ι ⊕ σ) (d : ο ⊕ Fin registerCount)
    (a b : ι ⊕ (ο ⊕ Fin registerCount)),
    Instruction.multiply d a b ∉ copyFrameOutputs registers coefficients outputs

/-- Compiling the symbolic frame preserves the separated-product
certificate on its actual instruction prefixes. This connects the
bilinearity proof of the recursive schedule to `thm:intro-main`. -/
abbrev AssembleProgramSeparated {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ο] [Fintype ο]
    {registerCount constantCount : ℕ} : Prop :=
  ∀ (registers : σ ≃ Fin registerCount) (coefficients : χ ≃ Fin constantCount)
    (constants : χ → R) (code : Schedule (Bool × ι) σ χ) (outputs : ο → (Bool × ι) ⊕ σ),
    Schedule.SeparatedProducts constants code →
      (assembleProgram registers coefficients constants code outputs).SeparatedProducts

end Statements
end MachineProofs.Arithmetic

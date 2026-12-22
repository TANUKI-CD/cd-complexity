module

public import specs.Arithmetic.Ports
public import specs.Arithmetic.Bilinear

/-!
# Composition of actual complete arithmetic programs

Source: `sources/2609.11588/main.tex`, Algorithm `alg:multiplication`,
the successive inclusion, recursive evaluation and projection stages
of the base-ring root, and Proposition `prop:workspace`.

Both programs below execute their actual instruction lists in disjoint
complete initialized frames. Fixed pools occur once. Connecting their
ports and copying results costs no arithmetic, but every frame, saved
output and initialization zero is included in storage.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z a
variable {R : Type u} {ι : Type v} {α : Type w} {ο : Type z}

/-- Two complete stage frames, each including its outputs. -/
abbrev CompositionRegisters (p : Program R ι α) (q : Program R α ο) :=
  (α ⊕ Fin p.workspace) ⊕ (ο ⊕ Fin q.workspace)

/-- One extended constant pool for each initialized complete call. -/
abbrev CompositionPool (p : Program R ι α) (q : Program R α ο) :=
  Option (Fin p.constantCount) ⊕ Option (Fin q.constantCount)

/-- Fixed equality of finite logical register addresses. -/
noncomputable instance (p : Program R ι α) (q : Program R α ο) : DecidableEq (CompositionRegisters p q) := Classical.decEq _

/-- The second stage reads the completed first-stage output array. -/
def compositionSecondInputs (p : Program R ι α) (q : Program R α ο) (i : α) :
    ι ⊕ CompositionRegisters p q := .inr (.inl (.inl i))

/-- All constants are fixed before the original inputs. -/
def compositionConstants [Zero R] (p : Program R ι α) (q : Program R α ο) : CompositionPool p q → R :=
  Sum.elim p.callConstants q.callConstants

/-- Actual complete first call. -/
noncomputable def compositionFirstCall [Fintype α] (p : Program R ι α) (q : Program R α ο) :
    Schedule ι (CompositionRegisters p q) (CompositionPool p q) := p.placedCall Sum.inl Sum.inl Sum.inl

/-- Actual complete second call, with its own reset and shared pool. -/
noncomputable def compositionSecondCall [Fintype ο] (p : Program R ι α) (q : Program R α ο) :
    Schedule ι (CompositionRegisters p q) (CompositionPool p q) :=
  q.placedCall (compositionSecondInputs p q) Sum.inr Sum.inr

/-- The two actual stages in execution order. -/
noncomputable def compositionSchedule [Fintype α] [Fintype ο] (p : Program R ι α) (q : Program R α ο) :
    Schedule ι (CompositionRegisters p q) (CompositionPool p q) :=
  compositionFirstCall p q ++ compositionSecondCall p q

/-- The compiled composite program. -/
noncomputable def composeProgram [CommRing R] [Fintype α] [Fintype ο] (p : Program R ι α) (q : Program R α ο) : Program R ι ο :=
  assembleProgram (Fintype.equivFin (CompositionRegisters p q)) (Fintype.equivFin (CompositionPool p q))
    (compositionConstants p q) (compositionSchedule p q) (fun o => .inr (.inr (.inl o)))

namespace Statements

/-- Complete frames are injective and disjoint from their actual reads. -/
abbrev CompositionPlacements : Prop := ∀ (p : Program R ι α) (q : Program R α ο),
  SafePlacement (Sum.inl : ι → ι ⊕ CompositionRegisters p q)
    (Sum.inl : (α ⊕ Fin p.workspace) → CompositionRegisters p q) ∧
  SafePlacement (compositionSecondInputs p q) (Sum.inr : (ο ⊕ Fin q.workspace) → CompositionRegisters p q)

/-- Arbitrary-old-state execution of both actual complete calls. -/
abbrev CompositionScheduleCorrect [CommRing R] [Fintype α] [Fintype ο]
    [DecidableEq ι] [DecidableEq α] [DecidableEq ο] : Prop := ∀ (p : Program R ι α) (q : Program R α ο)
  (state : ι ⊕ CompositionRegisters p q → R) (o : ο),
    Schedule.execute (compositionConstants p q) (compositionSchedule p q) state (.inr (.inr (.inl o))) =
      q.run (p.run (fun i => state (.inl i))) o

/-- Compiled execution is the actual second run on the actual first run. -/
abbrev ComposeProgramCorrect [CommRing R] [Fintype α] [Fintype ο]
    [DecidableEq ι] [DecidableEq α] [DecidableEq ο] : Prop := ∀ (p : Program R ι α) (q : Program R α ο),
  (composeProgram p q).Computes (fun input => q.run (p.run input))

/-- Exact separate and total arithmetic counts and complete storage. -/
abbrev ComposeProgramCounts [CommRing R] [Fintype α] [Fintype ο] : Prop := ∀ (p : Program R ι α) (q : Program R α ο),
  (composeProgram p q).cost = p.cost + q.cost ∧
  (composeProgram p q).variableProducts = p.variableProducts + q.variableProducts ∧
  (composeProgram p q).additions = p.additions + q.additions ∧
  (composeProgram p q).fixedScalarProducts = p.fixedScalarProducts + q.fixedScalarProducts ∧
  (composeProgram p q).auxiliaryStorage = p.auxiliaryStorage + q.auxiliaryStorage + Fintype.card α + Fintype.card ο + 2

/-- A final program without variable products preserves separation
of the first actual program's multiplication prefixes. -/
abbrev ComposeSeparatedPostLinear [CommRing R] [Fintype α] [Fintype ο]
    [DecidableEq ι] [DecidableEq α] [DecidableEq ο] : Prop :=
  ∀ (p : Program R (Bool × ι) α) (q : Program R α ο), p.SeparatedProducts → q.variableProducts = 0 →
    (composeProgram p q).SeparatedProducts

/-- Separately linear preparation with no variable products can
precede an actually separated child, even with saved nonlinear values
in other writable locations. -/
abbrev ComposeSeparatedPreLinear [CommRing R] {κ : Type a} [Fintype κ] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (p : Program R (Bool × ι) (Bool × κ)) (q : Program R (Bool × κ) ο)
    (A B : (ι → R) →ₗ[R] (κ → R)), p.variableProducts = 0 → q.SeparatedProducts →
    p.Computes (fun input => pairedInput (A (fun i => input (false, i))) (B (fun i => input (true, i)))) →
      (composeProgram p q).SeparatedProducts

end Statements
end MachineProofs.Arithmetic

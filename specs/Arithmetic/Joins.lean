module

public import specs.Arithmetic.Composition

/-!
# Two actual computations sharing the original read-only inputs

Source: `sources/2609.11588/main.tex`, the independent nonrecursive
and recursive parts of `AltR_n` in Algorithm `alg:multiplication`,
Corollary `cor:one-call`, and Proposition `prop:workspace`.
Both programs execute sequentially in disjoint complete initialized
frames; the first result survives the second call. The joined output
contains both actual results and costs only free copies beyond the
two complete instruction lists. All saved outputs and pools count.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z
variable {R : Type u} {ι : Type v} {α : Type w} {ο : Type z}

/-- Complete disjoint frames of the two actual calls. -/
abbrev JoinRegisters (p : Program R ι α) (q : Program R ι ο) :=
  (α ⊕ Fin p.workspace) ⊕ (ο ⊕ Fin q.workspace)

/-- Both fixed pools occur once, with their initialization zero. -/
abbrev JoinPool (p : Program R ι α) (q : Program R ι ο) :=
  Option (Fin p.constantCount) ⊕ Option (Fin q.constantCount)

/-- Finite address equality is fixed independently of the inputs. -/
noncomputable instance (p : Program R ι α) (q : Program R ι ο) : DecidableEq (JoinRegisters p q) := Classical.decEq _

/-- Joined fixed pool for the two initialized executions. -/
def joinConstants [Zero R] (p : Program R ι α) (q : Program R ι ο) : JoinPool p q → R :=
  Sum.elim p.callConstants q.callConstants

/-- Actual first complete call on the original external inputs. -/
noncomputable def joinFirstCall [Fintype α] (p : Program R ι α) (q : Program R ι ο) :
    Schedule ι (JoinRegisters p q) (JoinPool p q) := p.placedCall Sum.inl Sum.inl Sum.inl

/-- Actual second complete call on those same external inputs. -/
noncomputable def joinSecondCall [Fintype ο] (p : Program R ι α) (q : Program R ι ο) :
    Schedule ι (JoinRegisters p q) (JoinPool p q) := q.placedCall Sum.inl Sum.inr Sum.inr

/-- Evaluate both results in order, retaining the first frame. -/
noncomputable def joinSchedule [Fintype α] [Fintype ο] (p : Program R ι α) (q : Program R ι ο) :
    Schedule ι (JoinRegisters p q) (JoinPool p q) := joinFirstCall p q ++ joinSecondCall p q

/-- Fixed selectors for both saved actual result arrays. -/
def joinOutputs (p : Program R ι α) (q : Program R ι ο) : α ⊕ ο → ι ⊕ JoinRegisters p q :=
  Sum.elim (fun a => .inr (.inl (.inl a))) (fun o => .inr (.inr (.inl o)))

/-- Complete actual joined program. -/
noncomputable def joinProgram [CommRing R] [Fintype α] [Fintype ο] (p : Program R ι α) (q : Program R ι ο) :
    Program R ι (α ⊕ ο) :=
  assembleProgram (Fintype.equivFin (JoinRegisters p q)) (Fintype.equivFin (JoinPool p q))
    (joinConstants p q) (joinSchedule p q) (joinOutputs p q)

namespace Statements

/-- The disjoint writable frames cannot overwrite external reads. -/
abbrev JoinPlacements : Prop := ∀ (p : Program R ι α) (q : Program R ι ο),
  SafePlacement (Sum.inl : ι → ι ⊕ JoinRegisters p q) (Sum.inl : (α ⊕ Fin p.workspace) → JoinRegisters p q) ∧
  SafePlacement (Sum.inl : ι → ι ⊕ JoinRegisters p q) (Sum.inr : (ο ⊕ Fin q.workspace) → JoinRegisters p q)

/-- Both actual results survive the complete schedule, starting
from arbitrary old values in both writable frames. -/
abbrev JoinScheduleCorrect [CommRing R] [Fintype α] [Fintype ο]
    [DecidableEq ι] [DecidableEq α] [DecidableEq ο] : Prop :=
  ∀ (p : Program R ι α) (q : Program R ι ο) (state : ι ⊕ JoinRegisters p q → R) (o : α ⊕ ο),
  Schedule.execute (joinConstants p q) (joinSchedule p q) state (joinOutputs p q o) =
    Sum.elim (p.run (fun i => state (.inl i))) (q.run (fun i => state (.inl i))) o

/-- Compiled output consists of the two actual full program runs. -/
abbrev JoinProgramCorrect [CommRing R] [Fintype α] [Fintype ο]
    [DecidableEq ι] [DecidableEq α] [DecidableEq ο] : Prop :=
  ∀ (p : Program R ι α) (q : Program R ι ο), (joinProgram p q).Computes (fun input => Sum.elim (p.run input) (q.run input))

/-- Exact additive arithmetic and full saved-frame storage. -/
abbrev JoinProgramCounts [CommRing R] [Fintype α] [Fintype ο] : Prop :=
  ∀ (p : Program R ι α) (q : Program R ι ο),
  (joinProgram p q).cost = p.cost + q.cost ∧
  (joinProgram p q).variableProducts = p.variableProducts + q.variableProducts ∧
  (joinProgram p q).additions = p.additions + q.additions ∧
  (joinProgram p q).fixedScalarProducts = p.fixedScalarProducts + q.fixedScalarProducts ∧
  (joinProgram p q).auxiliaryStorage = p.auxiliaryStorage + q.auxiliaryStorage + Fintype.card α + Fintype.card ο + 2

/-- Separation in the two original operands survives the second
call even when the first frame holds nonlinear saved results. -/
abbrev JoinProgramSeparated [CommRing R] [Fintype α] [Fintype ο]
    [DecidableEq ι] [DecidableEq α] [DecidableEq ο] : Prop :=
  ∀ (p : Program R (Bool × ι) α) (q : Program R (Bool × ι) ο), p.SeparatedProducts → q.SeparatedProducts →
    (joinProgram p q).SeparatedProducts

end Statements
end MachineProofs.Arithmetic

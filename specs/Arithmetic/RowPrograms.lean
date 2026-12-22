module

public import specs.Arithmetic.CoefficientExtension
public import specs.Arithmetic.Tabulation
public import specs.Arithmetic.Counts
public import Mathlib.Data.Fintype.Option

/-!
# Scalar expansion of coefficient-valued instruction schedules

Source: `sources/quasilinear-loop-algebras/main.tex`, Algorithm
`alg:signed` and Proposition `prop:central-correctness`. One shared child
frame evaluates one row product at a time. Every operation first writes
a temporary row and then copies it to its destination, so even an aliased
source/destination is safe. Copies and zero assignments cost no arithmetic.
-/

set_option autoImplicit false

@[expose] public section
namespace MachineProofs.Arithmetic
universe u v w z
variable {R : Type u} [CommRing R] {I : Type v} {O : Type w} {J : Type z}
variable [Fintype J]

/-- Enlarged outer registers and the one reusable inner output/work frame. -/
abbrev RowRegisters (p : Program R (Bool × I) O) (q : Program R (Bool × J) J) :=
  ((O ⊕ Fin p.workspace) × J) ⊕ (J ⊕ Fin q.workspace)

/-- Both fixed coefficient pools are shared, with one additional zero. -/
abbrev RowPool (p : Program R (Bool × I) O) (q : Program R (Bool × J) J) :=
  Option (Fin p.constantCount ⊕ Fin q.constantCount)

/-- The actual fixed data of the expanded program. -/
def rowConstants (p : Program R (Bool × I) O) (q : Program R (Bool × J) J) : RowPool p q → R :=
  Option.elim' 0 (Sum.elim p.constants q.constants)

/-- Read one scalar coordinate of an outer input or writable row. -/
def rowAddress (p : Program R (Bool × I) O) (q : Program R (Bool × J) J)
    (a : (Bool × I) ⊕ (O ⊕ Fin p.workspace)) (j : J) :
    (Bool × (I × J)) ⊕ RowRegisters p q :=
  match a with
  | .inl a => .inl (a.1,a.2,j)
  | .inr a => .inr (.inl (a,j))

/-- Address of the shared temporary output row. -/
def rowTemporary (p : Program R (Bool × I) O) (q : Program R (Bool × J) J)
    (j : J) : RowRegisters p q := .inr (.inl j)

/-- The original destination row of a scalar instruction. -/
def Instruction.destination {A : Type v} {S : Type w} {K : Type z} : Instruction A S K → S
  | .constant d _ | .copy d _ | .scale d _ _ => d
  | .add d _ _ | .subtract d _ _ | .multiply d _ _ => d

/-- A nonproduct instruction applied coordinatewise. A product is handled
by a complete inner call instead of this elementary row. -/
def rowLinearOperation (p : Program R (Bool × I) O) (q : Program R (Bool × J) J)
    (op : Instruction (Bool × I) (O ⊕ Fin p.workspace) (Fin p.constantCount)) (j : J) :
    InputOperation (((Bool × I) ⊕ (O ⊕ Fin p.workspace)) × J) (RowPool p q) :=
  match op with
  | .constant _ _ => .constant none
  | .copy _ a => .copy (a,j)
  | .add _ a b => .add (a,j) (b,j)
  | .subtract _ a b => .subtract (a,j) (b,j)
  | .scale _ c a => .scale (some (.inl c)) (a,j)
  | .multiply _ a _ => .copy (a,j)

/-- Compute a linear row into the shared temporary row. -/
noncomputable def rowLinear (p : Program R (Bool × I) O) (q : Program R (Bool × J) J)
    (op : Instruction (Bool × I) (O ⊕ Fin p.workspace) (Fin p.constantCount)) :
    Schedule (Bool × (I × J)) (RowRegisters p q) (RowPool p q) :=
  placedArray (fun a => rowAddress p q a.1 a.2) (rowTemporary p q) id
    Finset.univ.toList (rowLinearOperation p q op)

/-- One ordered product of outer rows, using an initialized complete
child call. Its output is the shared temporary row. -/
noncomputable def rowProduct (p : Program R (Bool × I) O) (q : Program R (Bool × J) J)
    (a b : (Bool × I) ⊕ (O ⊕ Fin p.workspace)) :
    Schedule (Bool × (I × J)) (RowRegisters p q) (RowPool p q) :=
  q.placedCall (fun j => rowAddress p q (if j.1 then b else a) j.2) Sum.inr
    (Option.map Sum.inr)

/-- Copy the finished temporary row to its outer destination. -/
noncomputable def rowSave (p : Program R (Bool × I) O) (q : Program R (Bool × J) J)
    (d : O ⊕ Fin p.workspace) :
    Schedule (Bool × (I × J)) (RowRegisters p q) (RowPool p q) :=
  placedArray (fun j => .inr (rowTemporary p q j)) (fun j => .inl (d,j))
    (id : RowPool p q → RowPool p q) Finset.univ.toList (fun j => .copy j)

/-- The actual expansion of one outer instruction, including its free
copy-back. An inner product call is never nested with another inner call. -/
noncomputable def rowInstruction (p : Program R (Bool × I) O) (q : Program R (Bool × J) J)
    (op : Instruction (Bool × I) (O ⊕ Fin p.workspace) (Fin p.constantCount)) :
    Schedule (Bool × (I × J)) (RowRegisters p q) (RowPool p q) :=
  (match op with
   | .multiply _ a b => rowProduct p q a b
   | _ => rowLinear p q op) ++ rowSave p q op.destination

/-- Algorithm `alg:signed`: expand the original instruction list in order. -/
noncomputable def rowSchedule (p : Program R (Bool × I) O) (q : Program R (Bool × J) J) :
    Schedule (Bool × (I × J)) (RowRegisters p q) (RowPool p q) :=
  p.code.flatMap (rowInstruction p q)

/-- Scalar program for the signed routine, with physically counted arrays,
the one reusable child frame, and both shared fixed coefficient pools. -/
noncomputable def rowProgram [Fintype O] (p : Program R (Bool × I) O)
    (q : Program R (Bool × J) J) : Program R (Bool × (I × J)) (O × J) :=
  assembleProgram (Fintype.equivFin (RowRegisters p q)) (Fintype.equivFin (RowPool p q))
    (rowConstants p q) (rowSchedule p q) (fun o => .inr (.inl (.inl o.1,o.2)))

namespace Statements
variable [DecidableEq I] [DecidableEq O] [DecidableEq J]

/-- Temporary linear operations and inner calls preserve all outer rows. -/
abbrev RowPreparationCorrect : Prop := ∀ (p : Program R (Bool × I) O)
  (q : Program R (Bool × J) J) (β : (J → R) →ₗ[R] (J → R) →ₗ[R] (J → R)),
  q.Computes (fun input => β (fun j => input (false,j)) (fun j => input (true,j))) →
  ∀ (op : Instruction (Bool × I) (O ⊕ Fin p.workspace) (Fin p.constantCount))
    (state : (Bool × (I × J)) ⊕ RowRegisters p q → R),
  let code := match op with | .multiply _ a b => rowProduct p q a b | _ => rowLinear p q op
  let s := Schedule.execute (rowConstants p q) code state
  (∀ a j, s (rowAddress p q a j) = state (rowAddress p q a j)) ∧
  ∀ j, s (.inr (rowTemporary p q j)) =
    Instruction.coefficientStep p.constants β (fun a j => state (rowAddress p q a j)) op
      (.inr op.destination) j

/-- Copy-back updates exactly the selected outer row. -/
abbrev RowSaveCorrect : Prop := ∀ (p : Program R (Bool × I) O)
  (q : Program R (Bool × J) J) (d : O ⊕ Fin p.workspace)
  (state : (Bool × (I × J)) ⊕ RowRegisters p q → R) a j,
  Schedule.execute (rowConstants p q) (rowSave p q d) state (rowAddress p q a j) =
    if a = .inr d then state (.inr (rowTemporary p q j)) else state (rowAddress p q a j)

/-- One expanded instruction has exactly the coefficient-valued semantics
of the scalar instruction, from every prior state and with arbitrary aliases. -/
abbrev RowInstructionCorrect : Prop := ∀ (p : Program R (Bool × I) O)
  (q : Program R (Bool × J) J) (β : (J → R) →ₗ[R] (J → R) →ₗ[R] (J → R)),
  q.Computes (fun input => β (fun j => input (false,j)) (fun j => input (true,j))) →
  ∀ (op : Instruction (Bool × I) (O ⊕ Fin p.workspace) (Fin p.constantCount))
  (state : (Bool × (I × J)) ⊕ RowRegisters p q → R) a j,
  Schedule.execute (rowConstants p q) (rowInstruction p q op) state (rowAddress p q a j) =
    Instruction.coefficientStep p.constants β (fun a j => state (rowAddress p q a j)) op a j

/-- The scalar expanded program executes the original row schedule. -/
abbrev RowProgramCorrect [Fintype O] : Prop := ∀ (p : Program R (Bool × I) O)
  (q : Program R (Bool × J) J) (β : (J → R) →ₗ[R] (J → R) →ₗ[R] (J → R)),
  q.Computes (fun input => β (fun j => input (false,j)) (fun j => input (true,j))) →
  (rowProgram p q).Computes (fun input o =>
    p.coefficientRun β (fun i j => input (false,i,j)) (fun i j => input (true,i,j)) o.1 o.2)

/-- Exact counts for one expanded instruction. The inner call is charged
only for a variable product; every linear operation costs one per coordinate. -/
abbrev RowInstructionCost : Prop := ∀ (p : Program R (Bool × I) O)
  (q : Program R (Bool × J) J) op,
  Schedule.cost (rowInstruction p q op) =
    Fintype.card J * (op.additions + op.fixedScalarProducts) + op.variableProducts * q.cost

/-- Proposition `prop:central-correctness`: `N_m ℓ_n + p_n τ_m`, with
`ℓ_n` the actual sum of addition/subtraction and fixed-scalar instructions. -/
abbrev RowProgramCost [Fintype O] : Prop := ∀ (p : Program R (Bool × I) O)
  (q : Program R (Bool × J) J), (rowProgram p q).cost =
    Fintype.card J * (p.additions + p.fixedScalarProducts) + p.variableProducts * q.cost

/-- Only enlarged outer registers, one child frame, and shared fixed data
are stored. This bound includes the temporary row and the whole child pool. -/
abbrev RowProgramStorage [Fintype O] [Nonempty J] : Prop := ∀ (p : Program R (Bool × I) O)
  (q : Program R (Bool × J) J), (rowProgram p q).auxiliaryStorage ≤
    (Fintype.card O + p.auxiliaryStorage) * Fintype.card J +
      Fintype.card J + q.auxiliaryStorage + 1

end Statements
end MachineProofs.Arithmetic

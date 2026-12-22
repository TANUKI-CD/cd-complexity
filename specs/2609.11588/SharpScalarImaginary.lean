module

public import specs.«2609.11588».SharpResidual

/-!
# Complete sharp scalar-imaginary reconstruction

Source: `sources/2609.11588/main.tex`, equation
`eq:scalar--imaginary` and "Reconstruction and weights" in the
proof of Theorem `thm:arithmetic`. The root's already computed
alternating vector is supplied as a separate input array. Its
evaluation cost belongs to the other root stage.

Here `m=card κ=N-1`. A complete initialized scalar/mixed call
is followed by the `m` additions of the alternating result. The
actual full reconstruction therefore has counts
`(3m+1,3m,m)=(3N-2,3N-3,N-1)`. Its constant pool, full child
frame and final result frame are counted. A prefix certificate
allows the supplied alternating vector to depend arbitrarily
on both original operands; all variable products still use
separate linear coordinates of those original operands.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

/-- Original two operands and the separately evaluated alternating
vector. The latter is not an additional multiplication operand. -/
abbrev SharpScalarImaginaryInput (κ : Type v) := (Bool × SharpResidualIndex κ) ⊕ κ

/-- The complete scalar/mixed child frame and final results. -/
abbrev SharpScalarImaginaryRegisters (p : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)) :=
  (SharpResidualIndex κ ⊕ Fin p.workspace) ⊕ SharpResidualIndex κ

/-- The child call writes only its own complete frame. -/
def sharpScalarImaginaryChildFrame (p : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ))
    (r : SharpResidualIndex κ ⊕ Fin p.workspace) : SharpScalarImaginaryRegisters p := .inl r

/-- Final scalar/vector results occupy separate cells. -/
def sharpScalarImaginaryFinalFrame (p : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ))
    (o : SharpResidualIndex κ) : SharpScalarImaginaryRegisters p := .inr o

/-- Child input ports select the original two operands. -/
def sharpScalarImaginaryChildInputs (p : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ))
    (j : Bool × SharpResidualIndex κ) : SharpScalarImaginaryInput κ ⊕ SharpScalarImaginaryRegisters p := .inl (.inl j)

/-- The last phase reads the completed scalar/mixed values and
the original, separately supplied alternating vector. -/
def sharpScalarImaginaryFinalInputs (p : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)) :
    (SharpResidualIndex κ ⊕ κ) → SharpScalarImaginaryInput κ ⊕ SharpScalarImaginaryRegisters p :=
  Sum.elim (fun o => .inr (sharpScalarImaginaryChildFrame p (.inl o))) (fun i => .inl (.inr i))

/-- Copy the scalar result freely and add the alternating term
once at each nonunit coordinate. -/
def sharpScalarImaginaryRow (p : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ))
    (o : SharpResidualIndex κ) : InputOperation (SharpResidualIndex κ ⊕ κ) (Option (Fin p.constantCount)) :=
  match o with
  | .inl _ => .copy (.inl o)
  | .inr i => .add (.inl o) (.inr i)

/-- Actual complete initialized scalar/mixed evaluation. -/
noncomputable def sharpScalarImaginaryCall [Fintype κ]
    (p : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)) :
    Schedule (SharpScalarImaginaryInput κ) (SharpScalarImaginaryRegisters p) (Option (Fin p.constantCount)) :=
  p.placedCall (sharpScalarImaginaryChildInputs p) (sharpScalarImaginaryChildFrame p) id

/-- The final `m` additions, with no product instructions. -/
noncomputable def sharpScalarImaginaryFinal [Fintype κ]
    (p : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)) :
    Schedule (SharpScalarImaginaryInput κ) (SharpScalarImaginaryRegisters p) (Option (Fin p.constantCount)) :=
  placedArray (sharpScalarImaginaryFinalInputs p) (sharpScalarImaginaryFinalFrame p) id
    Finset.univ.toList (sharpScalarImaginaryRow p)

/-- Both stages, in execution order. -/
noncomputable def sharpScalarImaginarySchedule [Fintype κ]
    (p : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)) :
    Schedule (SharpScalarImaginaryInput κ) (SharpScalarImaginaryRegisters p) (Option (Fin p.constantCount)) :=
  sharpScalarImaginaryCall p ++ sharpScalarImaginaryFinal p

/-- The source's reconstruction value with the already evaluated
alternating vector `z`. All products involving variable quantities
are exactly the scalar/mixed products of the two original inputs. -/
def sharpScalarImaginaryValue [Fintype κ] (weights : κ → R)
    (x y : SharpResidualIndex κ → R) (z : κ → R) : SharpResidualIndex κ → R :=
  Sum.elim (fun _ => x (.inl ()) * y (.inl ()) - ∑ i, weights i * (x (.inr i) * y (.inr i)))
    (fun i => x (.inl ()) * y (.inr i) + x (.inr i) * y (.inl ()) + z i)

/-- Compile the actual complete source reconstruction, using
the sharp scalar/mixed child proved separately. -/
noncomputable def sharpScalarImaginaryProgram [Fintype κ] [DecidableEq κ] (pivot : κ) (weights : κ → R) :
    Program R (SharpScalarImaginaryInput κ) (SharpResidualIndex κ) :=
  let p := sharpResidualProgram pivot weights
  assembleProgram (Fintype.equivFin (SharpScalarImaginaryRegisters p)) (Fintype.equivFin (Option (Fin p.constantCount)))
    p.callConstants (sharpScalarImaginarySchedule p) (fun o => .inr (sharpScalarImaginaryFinalFrame p o))

namespace Statements

/-- Both stage placements are injective and disjoint from their
actual read locations, including the supplied alternating array. -/
abbrev SharpScalarImaginaryPlacements : Prop := ∀ p : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ),
  SafePlacement (sharpScalarImaginaryChildInputs p) (sharpScalarImaginaryChildFrame p) ∧
  SafePlacement (sharpScalarImaginaryFinalInputs p) (sharpScalarImaginaryFinalFrame p)

/-- Exact counts of the last phase: its scalar copy is free,
and only the `m` vector additions are charged. -/
abbrev SharpScalarImaginaryFinalCounts [Fintype κ] : Prop :=
  ∀ p : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ),
    (sharpScalarImaginaryFinal p).variableProducts = 0 ∧
    (sharpScalarImaginaryFinal p).additions = Fintype.card κ ∧
    (sharpScalarImaginaryFinal p).fixedScalarProducts = 0

/-- Actual full schedule execution, from arbitrary old writable
values, equals equation `eq:scalar--imaginary` on the supplied arrays. -/
abbrev SharpScalarImaginaryScheduleCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (weights : κ → R)
    (state : SharpScalarImaginaryInput κ ⊕ SharpScalarImaginaryRegisters (sharpResidualProgram pivot weights) → R)
    (o : SharpResidualIndex κ),
    Schedule.execute (sharpResidualProgram pivot weights).callConstants
      (sharpScalarImaginarySchedule (sharpResidualProgram pivot weights)) state
      (.inr (sharpScalarImaginaryFinalFrame (sharpResidualProgram pivot weights) o)) =
        sharpScalarImaginaryValue weights (fun i => state (.inl (.inl (false, i))))
          (fun i => state (.inl (.inl (true, i)))) (fun i => state (.inl (.inr i))) o

/-- Strong actual-prefix separation, allowing any dependence of
the supplied alternating array and old workspace on both operands. -/
abbrev SharpScalarImaginarySeparatedFrom [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (p : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)), p.SeparatedProducts →
    ∀ (states : (SharpResidualIndex κ → R) → (SharpResidualIndex κ → R) →
      (SharpScalarImaginaryInput κ ⊕ SharpScalarImaginaryRegisters p → R)),
      (∀ x y side i, states x y (.inl (.inl (side, i))) = if side then y i else x i) →
        Schedule.SeparatedFrom p.callConstants (sharpScalarImaginarySchedule p) states

/-- The complete compiled reconstruction computes its specified
value; the alternating vector's evaluation remains separately charged. -/
abbrev SharpScalarImaginaryProgramCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (pivot : κ) (weights : κ → R),
  (sharpScalarImaginaryProgram pivot weights).Computes (fun input => sharpScalarImaginaryValue weights
    (fun i => input (.inl (false, i))) (fun i => input (.inl (true, i))) (fun i => input (.inr i)))

/-- Exact reconstruction counts `(3N-2,3N-3,N-1)` with `N=m+1`,
total `7m+1`, and full auxiliary storage `8m+9`. -/
abbrev SharpScalarImaginaryProgramResources [Fintype κ] [DecidableEq κ] : Prop := ∀ (pivot : κ) (weights : κ → R),
  (sharpScalarImaginaryProgram pivot weights).variableProducts = 3 * Fintype.card κ + 1 ∧
  (sharpScalarImaginaryProgram pivot weights).additions = 3 * Fintype.card κ ∧
  (sharpScalarImaginaryProgram pivot weights).fixedScalarProducts = Fintype.card κ ∧
  (sharpScalarImaginaryProgram pivot weights).cost = 7 * Fintype.card κ + 1 ∧
  (sharpScalarImaginaryProgram pivot weights).auxiliaryStorage = 8 * Fintype.card κ + 9

end Statements
end MachineProofs.CayleyDickson

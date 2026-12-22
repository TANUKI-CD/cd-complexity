module

public import specs.«2609.11588».SharpOperands

/-!
# Sharp linear recombination of the two recursive results

Source: `sources/2609.11588/main.tex`, equation
`eq:two-call-formula` and the last three rows of the work-per-call
table in Theorem `thm:arithmetic`. The inputs are the represented
nonrecursive result `(F,λ,G)` and the two nonunit recursive result
vectors `Z₊,Z₋`, each of length `m=card κ` over `S`.

The emitted stages form `Z₊±Z₋`, halve the sum over `R`, multiply
the difference by fixed `c=(2ρ)⁻¹` in `S`, and combine with `F,G`.
The scalar `λ` is copied freely. Fixed multiplication uses its
precomputed matrix and hence meets the source's table with stronger
counts. All constants, result arrays and the complete initialized
matrix-child frame are counted in auxiliary storage.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

/-- Nonrecursive coordinates and two nonunit recursive vectors.
In the second summand `false` means `Z₊`, `true` means `Z₋`. -/
abbrev SharpRecombinationInput (model : CoefficientModel R S) (κ : Type w) :=
  (SharpBIndex κ ⊕ (Bool × κ)) × Fin model.dimension

/-- The sum/difference buffer uses `false` for the sum and
`true` for the difference, followed by vector and coefficient indices. -/
abbrev SharpRecombinationPairs (model : CoefficientModel R S) (κ : Type w) := (Bool × κ) × Fin model.dimension

/-- The fixed matrix for multiplication by `c`; its columns
represent only the fixed elements `cζ_h`. -/
noncomputable def sharpRecombinationScaleProgram [Fintype κ] (model : CoefficientModel R S) (c : S) :
    Program R (κ × Fin model.dimension) (κ × Fin model.dimension) :=
  efficientMatrixProgram (coefficientPivot model) (fun o h => (o.1, h))
    (fun o h => model.represent (c * model.generator h) o.2)

/-- The actual fixed linear map of the matrix child. -/
noncomputable def sharpRecombinationScaleMap (model : CoefficientModel R S) (c : S) :
    (κ × Fin model.dimension → R) →ₗ[R] (κ × Fin model.dimension → R) :=
  efficientMatrixMap (fun o h => (o.1, h)) (fun o h => model.represent (c * model.generator h) o.2)

/-- Original recursive-result differences as a fixed linear map. -/
def sharpRecombinationDifferenceMap (model : CoefficientModel R S) :
    (SharpRecombinationInput model κ → R) →ₗ[R] (κ × Fin model.dimension → R) :=
  LinearMap.pi (fun o => (LinearMap.proj (.inr (false, o.1), o.2) :
    (SharpRecombinationInput model κ → R) →ₗ[R] R) - LinearMap.proj (.inr (true, o.1), o.2))

/-- The complete fixed linear map: `F+half(Z₊+Z₋)`, a free
copy of `λ`, and `G-c(Z₊-Z₋)`. The parameter `half` lies in `R`. -/
noncomputable def sharpRecombinationMap (model : CoefficientModel R S) (half : R) (c : S) :
    (SharpRecombinationInput model κ → R) →ₗ[R] (SharpBIndex κ × Fin model.dimension → R) :=
  LinearMap.pi (fun o => match o.1 with
    | .inl i => (LinearMap.proj (.inl (.inl i), o.2) : (SharpRecombinationInput model κ → R) →ₗ[R] R) +
      half • (LinearMap.proj (.inr (false, i), o.2) + LinearMap.proj (.inr (true, i), o.2))
    | .inr (.inl _) => LinearMap.proj (.inl o.1, o.2)
    | .inr (.inr i) => LinearMap.proj (.inl o.1, o.2) -
      (LinearMap.proj (i, o.2)).comp
        ((sharpRecombinationScaleMap model c).comp (sharpRecombinationDifferenceMap model)))

/-- Sum/difference arrays, halved sums, complete matrix-child
frame, and final `(F,λ,G)` representatives are all disjoint. -/
abbrev SharpRecombinationRegisters [Fintype κ] (model : CoefficientModel R S) (c : S) :=
  SharpRecombinationPairs model κ ⊕ ((κ × Fin model.dimension) ⊕
    (((κ × Fin model.dimension) ⊕ Fin (sharpRecombinationScaleProgram (κ := κ) model c).workspace) ⊕
      (SharpBIndex κ × Fin model.dimension)))

/-- The fixed base-ring half and the matrix child's shared pool,
including one initialization zero for its complete frame. -/
abbrev SharpRecombinationPool [Fintype κ] (model : CoefficientModel R S) (c : S) :=
  Unit ⊕ Option (Fin (sharpRecombinationScaleProgram (κ := κ) model c).constantCount)

/-- Equality of the finite logical registers is fixed before inputs. -/
noncomputable instance [Fintype κ] (model : CoefficientModel R S) (c : S) :
    DecidableEq (SharpRecombinationRegisters (κ := κ) model c) := Classical.decEq _

/-- Sum/difference storage. -/
def sharpRecombinationPairFrame [Fintype κ] (model : CoefficientModel R S) (c : S)
    (j : SharpRecombinationPairs model κ) : SharpRecombinationRegisters (κ := κ) model c := .inl j

/-- Separate halved-sum storage. -/
def sharpRecombinationHalfFrame [Fintype κ] (model : CoefficientModel R S) (c : S)
    (j : κ × Fin model.dimension) : SharpRecombinationRegisters (κ := κ) model c := .inr (.inl j)

/-- Complete initialized matrix-child frame, including outputs. -/
def sharpRecombinationScaleFrame [Fintype κ] (model : CoefficientModel R S) (c : S)
    (r : (κ × Fin model.dimension) ⊕ Fin (sharpRecombinationScaleProgram (κ := κ) model c).workspace) :
    SharpRecombinationRegisters (κ := κ) model c := .inr (.inr (.inl r))

/-- The final output representatives. -/
def sharpRecombinationFinalFrame [Fintype κ] (model : CoefficientModel R S) (c : S)
    (o : SharpBIndex κ × Fin model.dimension) : SharpRecombinationRegisters (κ := κ) model c := .inr (.inr (.inr o))

/-- All fixed data used in the actual recombination schedule. -/
noncomputable def sharpRecombinationConstants [Fintype κ] (model : CoefficientModel R S) (half : R) (c : S) :
    SharpRecombinationPool (κ := κ) model c → R :=
  Sum.elim (fun _ => half) (sharpRecombinationScaleProgram (κ := κ) model c).callConstants

/-- Read the two original recursive result vectors. -/
def sharpRecombinationPairInputs [Fintype κ] (model : CoefficientModel R S) (c : S)
    (j : SharpRecombinationPairs model κ) :
    SharpRecombinationInput model κ ⊕ SharpRecombinationRegisters (κ := κ) model c := .inl (.inr j.1, j.2)

/-- Each sum or difference reads the same plus/minus coordinate. -/
def sharpRecombinationPairRow [Fintype κ] (model : CoefficientModel R S) (c : S)
    (o : SharpRecombinationPairs model κ) :
    InputOperation (SharpRecombinationPairs model κ) (SharpRecombinationPool (κ := κ) model c) :=
  if o.1.1 then .subtract ((false, o.1.2), o.2) ((true, o.1.2), o.2)
  else .add ((false, o.1.2), o.2) ((true, o.1.2), o.2)

/-- Halving reads only the previously computed sum array. -/
def sharpRecombinationHalfInputs [Fintype κ] (model : CoefficientModel R S) (c : S) (o : κ × Fin model.dimension) :
    SharpRecombinationInput model κ ⊕ SharpRecombinationRegisters (κ := κ) model c :=
  .inr (sharpRecombinationPairFrame model c ((false, o.1), o.2))

/-- The matrix child reads only the previously computed difference. -/
def sharpRecombinationScaleInputs [Fintype κ] (model : CoefficientModel R S) (c : S) (o : κ × Fin model.dimension) :
    SharpRecombinationInput model κ ⊕ SharpRecombinationRegisters (κ := κ) model c :=
  .inr (sharpRecombinationPairFrame model c ((true, o.1), o.2))

/-- Final rows read original `F,λ,G`, the halved sums, or the
completed matrix-child outputs. Every read is outside the final frame. -/
def sharpRecombinationFinalInputs [Fintype κ] (model : CoefficientModel R S) (c : S)
    (j : SharpRecombinationInput model κ) :
    SharpRecombinationInput model κ ⊕ SharpRecombinationRegisters (κ := κ) model c :=
  match j.1 with
  | .inl o => .inl (.inl o, j.2)
  | .inr (false, i) => .inr (sharpRecombinationHalfFrame model c (i, j.2))
  | .inr (true, i) => .inr (sharpRecombinationScaleFrame model c (.inl (i, j.2)))

/-- Two vector additions/subtractions; the scalar `λ` is copied. -/
def sharpRecombinationFinalRow [Fintype κ] (model : CoefficientModel R S) (c : S)
    (o : SharpBIndex κ × Fin model.dimension) :
    InputOperation (SharpRecombinationInput model κ) (SharpRecombinationPool (κ := κ) model c) :=
  match o.1 with
  | .inl i => .add (.inl o.1, o.2) (.inr (false, i), o.2)
  | .inr (.inl _) => .copy (.inl o.1, o.2)
  | .inr (.inr i) => .subtract (.inl o.1, o.2) (.inr (true, i), o.2)

/-- Form all sums and differences once. -/
noncomputable def sharpRecombinationPairs [Fintype κ] (model : CoefficientModel R S) (c : S) :
    Schedule (SharpRecombinationInput model κ) (SharpRecombinationRegisters (κ := κ) model c)
      (SharpRecombinationPool (κ := κ) model c) :=
  placedArray (sharpRecombinationPairInputs model c) (sharpRecombinationPairFrame model c) id
    Finset.univ.toList (sharpRecombinationPairRow model c)

/-- One fixed base-ring scaling per sum coordinate. -/
noncomputable def sharpRecombinationHalf [Fintype κ] (model : CoefficientModel R S) (c : S) :
    Schedule (SharpRecombinationInput model κ) (SharpRecombinationRegisters (κ := κ) model c)
      (SharpRecombinationPool (κ := κ) model c) :=
  placedArray (sharpRecombinationHalfInputs model c) (sharpRecombinationHalfFrame model c) id Finset.univ.toList
    (fun o => (InputOperation.scale (.inl ()) o : InputOperation (κ × Fin model.dimension) (SharpRecombinationPool model c)))

/-- Actual initialized multiplication of the differences by `c`. -/
noncomputable def sharpRecombinationScaleCall [Fintype κ] (model : CoefficientModel R S) (c : S) :
    Schedule (SharpRecombinationInput model κ) (SharpRecombinationRegisters (κ := κ) model c)
      (SharpRecombinationPool (κ := κ) model c) :=
  (sharpRecombinationScaleProgram (κ := κ) model c).placedCall (sharpRecombinationScaleInputs model c)
    (sharpRecombinationScaleFrame model c) Sum.inr

/-- Add to `F`, subtract from `G`, and copy `λ`. -/
noncomputable def sharpRecombinationFinal [Fintype κ] (model : CoefficientModel R S) (c : S) :
    Schedule (SharpRecombinationInput model κ) (SharpRecombinationRegisters (κ := κ) model c)
      (SharpRecombinationPool (κ := κ) model c) :=
  placedArray (sharpRecombinationFinalInputs model c) (sharpRecombinationFinalFrame model c) id
    Finset.univ.toList (sharpRecombinationFinalRow model c)

/-- All four stages in actual execution order. -/
noncomputable def sharpRecombinationSchedule [Fintype κ] (model : CoefficientModel R S) (c : S) :
    Schedule (SharpRecombinationInput model κ) (SharpRecombinationRegisters (κ := κ) model c)
      (SharpRecombinationPool (κ := κ) model c) :=
  sharpRecombinationPairs model c ++ sharpRecombinationHalf model c ++ sharpRecombinationScaleCall model c ++
    sharpRecombinationFinal model c

/-- Recombination on decoded `S` values, with the source's fixed
coefficient `c=(2ρ)⁻¹` supplied as data. -/
def sharpRecombinationValue (half c : S) (input : SharpBIndex κ ⊕ (Bool × κ) → S) : SharpBIndex κ → S :=
  Sum.elim (fun i => input (.inl (.inl i)) + half * (input (.inr (false, i)) + input (.inr (true, i))))
    (Sum.elim (fun _ => input (.inl (.inr (.inl ()))))
      (fun i => input (.inl (.inr (.inr i))) - c * (input (.inr (false, i)) - input (.inr (true, i)))))

/-- Compile every actual recombination stage and all its fixed data. -/
noncomputable def sharpRecombinationProgram [Fintype κ] (model : CoefficientModel R S) (half : R) (c : S) :
    Program R (SharpRecombinationInput model κ) (SharpBIndex κ × Fin model.dimension) :=
  assembleProgram (Fintype.equivFin (SharpRecombinationRegisters (κ := κ) model c))
    (Fintype.equivFin (SharpRecombinationPool (κ := κ) model c)) (sharpRecombinationConstants model half c)
    (sharpRecombinationSchedule model c) (fun o => .inr (sharpRecombinationFinalFrame model c o))

namespace Statements

/-- Actual matrix execution, separate counts, pool and workspace
sizes for all `m` fixed coefficient multiplications. -/
abbrev SharpRecombinationScaleCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (c : S),
  (sharpRecombinationScaleProgram (κ := κ) model c).Computes (sharpRecombinationScaleMap model c) ∧
  (sharpRecombinationScaleProgram (κ := κ) model c).variableProducts = 0 ∧
  (sharpRecombinationScaleProgram (κ := κ) model c).additions = (Fintype.card κ * model.dimension) * (model.dimension - 1) ∧
  (sharpRecombinationScaleProgram (κ := κ) model c).fixedScalarProducts = Fintype.card κ * model.dimension ^ 2 ∧
  (sharpRecombinationScaleProgram (κ := κ) model c).constantCount = Fintype.card κ * model.dimension ^ 2 + 1 ∧
  (sharpRecombinationScaleProgram (κ := κ) model c).workspace = Fintype.card κ * model.dimension + model.dimension

/-- Coordinates of the fixed matrix agree with fixed coefficient
multiplication on every input representative. -/
abbrev SharpRecombinationScaleValue : Prop := ∀ (model : CoefficientModel R S) (c : S)
  (input : κ × Fin model.dimension → R) (o : κ × Fin model.dimension),
    sharpRecombinationScaleMap model c input o = coefficientFixedMultiply model c (fun h => input (o.1, h)) o.2

/-- Each stage's write frame is injective and disjoint from its
actual reads, including the saved sum/difference and child arrays. -/
abbrev SharpRecombinationPlacements [Fintype κ] : Prop := ∀ (model : CoefficientModel R S) (c : S),
  SafePlacement (sharpRecombinationPairInputs (κ := κ) model c) (sharpRecombinationPairFrame model c) ∧
  SafePlacement (sharpRecombinationHalfInputs (κ := κ) model c) (sharpRecombinationHalfFrame model c) ∧
  SafePlacement (sharpRecombinationScaleInputs (κ := κ) model c) (sharpRecombinationScaleFrame model c) ∧
  SafePlacement (sharpRecombinationFinalInputs (κ := κ) model c) (sharpRecombinationFinalFrame model c)

/-- Actual sum/difference values from arbitrary old writable states. -/
abbrev SharpRecombinationPairsCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (half : R) (c : S)
  (state : SharpRecombinationInput model κ ⊕ SharpRecombinationRegisters (κ := κ) model c → R)
  (o : SharpRecombinationPairs model κ),
    Schedule.execute (sharpRecombinationConstants model half c) (sharpRecombinationPairs model c) state
      (.inr (sharpRecombinationPairFrame model c o)) =
      if o.1.1 then state (.inl (.inr (false, o.1.2), o.2)) - state (.inl (.inr (true, o.1.2), o.2))
      else state (.inl (.inr (false, o.1.2), o.2)) + state (.inl (.inr (true, o.1.2), o.2))

/-- Actual halving reads only the completed sum array. -/
abbrev SharpRecombinationHalfCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (half : R) (c : S)
  (state : SharpRecombinationInput model κ ⊕ SharpRecombinationRegisters (κ := κ) model c → R) (o : κ × Fin model.dimension),
    Schedule.execute (sharpRecombinationConstants model half c) (sharpRecombinationHalf model c) state
      (.inr (sharpRecombinationHalfFrame model c o)) = half * state (sharpRecombinationHalfInputs model c o)

/-- Actual last-phase rows for any prior saved or original values. -/
abbrev SharpRecombinationFinalCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (half : R) (c : S)
  (state : SharpRecombinationInput model κ ⊕ SharpRecombinationRegisters (κ := κ) model c → R)
  (o : SharpBIndex κ × Fin model.dimension),
    Schedule.execute (sharpRecombinationConstants model half c) (sharpRecombinationFinal model c) state
      (.inr (sharpRecombinationFinalFrame model c o)) =
      (sharpRecombinationFinalRow model c o).eval (sharpRecombinationConstants model half c)
        (fun j => state (sharpRecombinationFinalInputs model c j))

/-- Exact elementary-array counts: two sums/differences, one
halving and two final vector updates per represented coefficient. -/
abbrev SharpRecombinationArrayCounts [Fintype κ] : Prop := ∀ (model : CoefficientModel R S) (c : S),
  (sharpRecombinationPairs (κ := κ) model c).variableProducts = 0 ∧
  (sharpRecombinationPairs (κ := κ) model c).additions = 2 * Fintype.card κ * model.dimension ∧
  (sharpRecombinationPairs (κ := κ) model c).fixedScalarProducts = 0 ∧
  (sharpRecombinationHalf (κ := κ) model c).variableProducts = 0 ∧
  (sharpRecombinationHalf (κ := κ) model c).additions = 0 ∧
  (sharpRecombinationHalf (κ := κ) model c).fixedScalarProducts = Fintype.card κ * model.dimension ∧
  (sharpRecombinationFinal (κ := κ) model c).variableProducts = 0 ∧
  (sharpRecombinationFinal (κ := κ) model c).additions = 2 * Fintype.card κ * model.dimension ∧
  (sharpRecombinationFinal (κ := κ) model c).fixedScalarProducts = 0

/-- Coordinate values of the fixed recombination map. -/
abbrev SharpRecombinationMapValues : Prop := ∀ (model : CoefficientModel R S) (half : R) (c : S)
  (input : SharpRecombinationInput model κ → R) (i : κ) (h : Fin model.dimension),
  sharpRecombinationMap model half c input (.inl i, h) =
    input (.inl (.inl i), h) + half * (input (.inr (false, i), h) + input (.inr (true, i), h)) ∧
  sharpRecombinationMap model half c input (.inr (.inl ()), h) = input (.inl (.inr (.inl ())), h) ∧
  sharpRecombinationMap model half c input (.inr (.inr i), h) = input (.inl (.inr (.inr i)), h) -
    coefficientFixedMultiply model c (fun k => input (.inr (false, i), k) - input (.inr (true, i), k)) h

/-- Arbitrary-old-state correctness of the complete four-stage
schedule, including the initialized matrix call. -/
abbrev SharpRecombinationScheduleCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (half : R) (c : S)
  (state : SharpRecombinationInput model κ ⊕ SharpRecombinationRegisters (κ := κ) model c → R)
  (o : SharpBIndex κ × Fin model.dimension),
    Schedule.execute (sharpRecombinationConstants model half c) (sharpRecombinationSchedule model c) state
      (.inr (sharpRecombinationFinalFrame model c o)) = sharpRecombinationMap model half c (fun j => state (.inl j)) o

/-- All arithmetic counts of the actual four-stage schedule. -/
abbrev SharpRecombinationScheduleCounts [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (c : S),
  (sharpRecombinationSchedule (κ := κ) model c).variableProducts = 0 ∧
  (sharpRecombinationSchedule (κ := κ) model c).additions =
    (Fintype.card κ * model.dimension) * (model.dimension - 1) + 4 * Fintype.card κ * model.dimension ∧
  (sharpRecombinationSchedule (κ := κ) model c).fixedScalarProducts = Fintype.card κ * model.dimension ^ 2 + Fintype.card κ * model.dimension

/-- The compiled evaluator computes the fixed linear map used
by the source's two-call reconstruction. -/
abbrev SharpRecombinationProgramCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (half : R) (c : S),
  (sharpRecombinationProgram (κ := κ) model half c).Computes (sharpRecombinationMap model half c)

/-- Decoded actual execution equals the source's recombination
over `S`, on all coordinate representatives. -/
abbrev SharpRecombinationProgramDecode [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (half : R) (c : S)
  (input : SharpRecombinationInput model κ → R),
    decodeArray model ((sharpRecombinationProgram (κ := κ) model half c).run input) =
      sharpRecombinationValue (algebraMap R S half) c (decodeArray model input)

/-- Exact linear arithmetic and complete storage, including
the fixed matrix pool, saved arrays and initialized child frame. -/
abbrev SharpRecombinationProgramResources [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (half : R) (c : S),
  (sharpRecombinationProgram (κ := κ) model half c).variableProducts = 0 ∧
  (sharpRecombinationProgram (κ := κ) model half c).additions =
    (Fintype.card κ * model.dimension) * (model.dimension - 1) + 4 * Fintype.card κ * model.dimension ∧
  (sharpRecombinationProgram (κ := κ) model half c).fixedScalarProducts = Fintype.card κ * model.dimension ^ 2 + Fintype.card κ * model.dimension ∧
  (sharpRecombinationProgram (κ := κ) model half c).auxiliaryStorage =
    Fintype.card κ * model.dimension ^ 2 + 7 * Fintype.card κ * model.dimension + 2 * model.dimension + 3

/-- The recombination meets the remaining part of the source's
last three rows: one fixed coefficient multiplication, halving,
and four coefficient additions per vector coordinate. -/
abbrev SharpRecombinationSourceBounds [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (half : R) (c : S),
  (sharpRecombinationProgram (κ := κ) model half c).additions ≤
    (model.dimension ^ 3 - model.dimension) * Fintype.card κ + 4 * model.dimension * Fintype.card κ ∧
  (sharpRecombinationProgram (κ := κ) model half c).fixedScalarProducts ≤
    (model.dimension ^ 3 + model.dimension ^ 2) * Fintype.card κ + model.dimension * Fintype.card κ

/-- Together with shared operand preparation, the actual linear
programs meet all three last rows of the source's per-call table. -/
abbrev SharpLinearWorkSourceBounds [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (ρ c : S) (half : R),
  (sharpOperandProgram (κ := κ) model ρ).additions + (sharpRecombinationProgram (κ := κ) model half c).additions ≤
    3 * (model.dimension ^ 3 - model.dimension) * Fintype.card κ + 8 * model.dimension * Fintype.card κ ∧
  (sharpOperandProgram (κ := κ) model ρ).fixedScalarProducts + (sharpRecombinationProgram (κ := κ) model half c).fixedScalarProducts ≤
    3 * (model.dimension ^ 3 + model.dimension ^ 2) * Fintype.card κ + model.dimension * Fintype.card κ

end Statements
end MachineProofs.CayleyDickson

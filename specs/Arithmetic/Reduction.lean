module

public import specs.Arithmetic.Frames
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

/-!
# Accumulation and weighted bilinear contractions

Source: `sources/2609.11588/main.tex`, equation `eq:nonrecursive-map`,
the weighted pairings in Algorithm `alg:multiplication`, and the
nonrecursive work estimates in Theorem `thm:arithmetic`.

The list reduction below is a concrete sequential sum, with a single
accumulator distinct from all terms. The weighted dot-product program
computes each variable product once, scales it by its fixed weight,
then sums the weighted terms. Its instruction counts and storage are
part of its specification, not inferred from the mathematical formula.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z t

/-- Sequentially add the designated terms to one accumulator. The
sum starts with its previous value; callers may first assign zero. -/
def accumulate {ι : Type v} {σ : Type w} {χ : Type z} {κ : Type t}
    (keys : List κ) (accumulator : σ) (terms : κ → ι ⊕ σ) : Schedule ι σ χ :=
  keys.map (fun i => .add accumulator (.inr accumulator) (terms i))

/-- One accumulator and two arrays for variable and weighted products. -/
abbrev DotRegisters (κ : Type t) := Unit ⊕ (κ ⊕ κ)

/-- The single scalar result location. -/
def dotResult {κ : Type t} : DotRegisters κ := .inl ()

/-- One product of an original first-input and second-input coordinate. -/
def dotProductRegister {κ : Type t} (i : κ) : DotRegisters κ := .inr (.inl i)

/-- One product after scaling by its prescribed fixed weight. -/
def dotWeightedRegister {κ : Type t} (i : κ) : DotRegisters κ := .inr (.inr i)

/-- Compute the coordinate products from the read-only original inputs. -/
noncomputable def dotProducts {κ : Type t} [Fintype κ] :
    Schedule (Bool × κ) (DotRegisters κ) (Option κ) :=
  placedArray Sum.inl dotProductRegister (id : Option κ → Option κ) Finset.univ.toList
    (fun i => (InputOperation.multiply (false, i) (true, i) : InputOperation (Bool × κ) (Option κ)))

/-- Scale each coordinate product by its fixed weight. -/
noncomputable def dotWeight {κ : Type t} [Fintype κ] :
    Schedule (Bool × κ) (DotRegisters κ) (Option κ) :=
  placedArray (fun i => .inr (dotProductRegister i)) dotWeightedRegister
    (id : Option κ → Option κ) Finset.univ.toList
    (fun i => (InputOperation.scale (some i) i : InputOperation κ (Option κ)))

/-- All instructions of the weighted bilinear contraction, including
the accumulator initialization and sequential sum. -/
noncomputable def dotSchedule {κ : Type t} [Fintype κ] :
    Schedule (Bool × κ) (DotRegisters κ) (Option κ) :=
  dotProducts ++ dotWeight ++ [.constant dotResult none] ++
    accumulate Finset.univ.toList dotResult (fun i => .inr (dotWeightedRegister i))

/-- The shared zero and the input-independent weight table. -/
def dotConstants {R : Type u} [Zero R] {κ : Type t} (weights : κ → R) : Option κ → R :=
  fun i => i.elim 0 weights

/-- The complete weighted dot-product program. All two term arrays,
the accumulator, the zero constant, and the weight table are counted. -/
noncomputable def weightedDotProgram {R : Type u} [CommRing R] {κ : Type t} [Fintype κ]
    (weights : κ → R) : Program R (Bool × κ) Unit :=
  assembleProgram (Fintype.equivFin (DotRegisters κ)) (Fintype.equivFin (Option κ))
    (dotConstants weights) dotSchedule (fun _ => .inr dotResult)

namespace Statements

/-- Only the designated accumulator is modified during reduction. -/
abbrev AccumulateOutside {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} {κ : Type t}
    [DecidableEq ι] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (keys : List κ) (accumulator : σ) (terms : κ → ι ⊕ σ)
    (state : (ι ⊕ σ) → R) (r : ι ⊕ σ), r ≠ .inr accumulator →
    Schedule.execute constants (accumulate keys accumulator terms) state r = state r

/-- The accumulator's final value is its initial value plus the
listed original terms. The nonaliasing condition permits repeated terms. -/
abbrev AccumulateCorrect {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} {κ : Type t}
    [DecidableEq ι] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (keys : List κ) (accumulator : σ) (terms : κ → ι ⊕ σ),
    (∀ i : κ, terms i ≠ .inr accumulator) → ∀ state : (ι ⊕ σ) → R,
      Schedule.execute constants (accumulate keys accumulator terms) state (.inr accumulator) =
        state (.inr accumulator) + (keys.map (fun i => state (terms i))).sum

/-- One ring addition per listed term and no variable multiplication. -/
abbrev AccumulateCounts {ι : Type v} {σ : Type w} {χ : Type z} {κ : Type t} : Prop :=
  ∀ (keys : List κ) (accumulator : σ) (terms : κ → ι ⊕ σ),
    Schedule.cost (accumulate (χ := χ) keys accumulator terms) = keys.length ∧
    Schedule.variableProducts (accumulate (χ := χ) keys accumulator terms) = 0

/-- The product phase reads the two original input coordinates. -/
abbrev DotProductsCorrect {R : Type u} [CommRing R] {κ : Type t} [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (constants : Option κ → R) (state : ((Bool × κ) ⊕ DotRegisters κ) → R) (i : κ),
    Schedule.execute constants dotProducts state (.inr (dotProductRegister i)) =
      state (.inl (false, i)) * state (.inl (true, i))

/-- The weight phase scales the already computed product by its fixed weight. -/
abbrev DotWeightCorrect {R : Type u} [CommRing R] {κ : Type t} [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (constants : Option κ → R) (state : ((Bool × κ) ⊕ DotRegisters κ) → R) (i : κ),
    Schedule.execute constants dotWeight state (.inr (dotWeightedRegister i)) =
      constants (some i) * state (.inr (dotProductRegister i))

/-- Exact array phase costs: `q` products and `q` fixed multiplications. -/
abbrev DotPhaseCounts {κ : Type t} [Fintype κ] : Prop :=
  Schedule.cost (dotProducts (κ := κ)) = Fintype.card κ ∧
  Schedule.variableProducts (dotProducts (κ := κ)) = Fintype.card κ ∧
  Schedule.cost (dotWeight (κ := κ)) = Fintype.card κ ∧
  Schedule.variableProducts (dotWeight (κ := κ)) = 0

/-- The actual reduction schedule uses `3q` operations, of which
exactly `q` are products of two input-dependent quantities. -/
abbrev DotScheduleCounts {κ : Type t} [Fintype κ] : Prop :=
  Schedule.cost (dotSchedule (κ := κ)) = 3 * Fintype.card κ ∧
  Schedule.variableProducts (dotSchedule (κ := κ)) = Fintype.card κ

/-- The only multiply instructions pair matching original input ports. -/
abbrev DotMultiplyOperands {κ : Type t} [Fintype κ] : Prop :=
  ∀ (d : DotRegisters κ) (a b : (Bool × κ) ⊕ DotRegisters κ),
    Instruction.multiply d a b ∈ dotSchedule →
      ∃ i : κ, a = .inl (false, i) ∧ b = .inl (true, i)

/-- Each multiplication's operand values are fixed linear forms
in the separate inputs at its actual execution prefix. -/
abbrev DotScheduleSeparated {R : Type u} [CommRing R] {κ : Type t} [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ weights : κ → R, Schedule.SeparatedProducts (dotConstants weights) dotSchedule

/-- Full correctness from arbitrary initial accumulator and term-array values. -/
abbrev DotScheduleCorrect {R : Type u} [CommRing R] {κ : Type t} [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (weights : κ → R) (state : ((Bool × κ) ⊕ DotRegisters κ) → R),
    Schedule.execute (dotConstants weights) dotSchedule state (.inr dotResult) =
      ∑ i, weights i * (state (.inl (false, i)) * state (.inl (true, i)))

/-- A concrete separated bilinear program for the weighted pairing,
with exact time and storage counts (also valid for an empty index set). -/
abbrev WeightedDotProgramCorrect {R : Type u} [CommRing R] {κ : Type t}
    [Fintype κ] [DecidableEq κ] : Prop := ∀ weights : κ → R,
  (weightedDotProgram weights).Computes (fun input _ => ∑ i, weights i * (input (false, i) * input (true, i))) ∧
  (weightedDotProgram weights).SeparatedProducts ∧
  (weightedDotProgram weights).cost = 3 * Fintype.card κ ∧
  (weightedDotProgram weights).variableProducts = Fintype.card κ ∧
  (weightedDotProgram weights).auxiliaryStorage = 3 * Fintype.card κ + 2

end Statements
end MachineProofs.Arithmetic

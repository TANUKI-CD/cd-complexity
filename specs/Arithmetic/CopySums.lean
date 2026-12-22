module

public import specs.Arithmetic.LinearCounts
public import specs.Arithmetic.FinePools

/-!
# Nonempty sums initialized by copying their first term

Source: `sources/literature/FastCD2026/paper.pdf`, p. 17,
the `r-1` additions for each nonempty correction sum. Different
output rows can have different finite lists, including empty
lists. Copies and zero loads cost no arithmetic; every remaining
term costs one addition. The program executes these literal
instructions and stores all output accumulators in its frame.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w

/-- An empty sum is loaded as zero. A nonempty sum copies its
first original input and adds just the remaining listed terms. -/
def copySumRow {ι : Type v} {ο : Type w} (rows : ο → List ι) (o : ο) : Schedule ι ο Unit :=
  match rows o with
  | [] => [.constant o ()]
  | i :: rest => [.copy o (.inl i)] ++ accumulate rest o Sum.inl

/-- Evaluate the specified rows successively in their own
accumulators; repeated row indices are permitted. -/
def copySumRows {ι : Type v} {ο : Type w} (rows : ο → List ι) (keys : List ο) : Schedule ι ο Unit :=
  keys.flatMap (copySumRow rows)

/-- Complete actual row-sum evaluator. Its sole fixed
coefficient is zero, and its frame has one cell per output. -/
noncomputable def copySumProgram {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} [Fintype ο]
    (rows : ο → List ι) : Program R ι ο :=
  assembleProgram (Fintype.equivFin ο) (Fintype.equivFin Unit) (fun _ => 0)
    (copySumRows rows Finset.univ.toList) (fun o => .inr o)

namespace Statements

/-- A literal row computes its listed sum from any prior
writable values; its input ports retain the original values. -/
abbrev CopySumRowCorrect {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [DecidableEq ι] [DecidableEq ο] : Prop := ∀ (rows : ο → List ι) (o : ο) (state : ι ⊕ ο → R),
  Schedule.execute (fun _ : Unit => 0) (copySumRow rows o) state (.inr o) =
    ((rows o).map (fun i => state (.inl i))).sum

/-- A row changes no other output accumulator. -/
abbrev CopySumRowPreservesOther {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [DecidableEq ι] [DecidableEq ο] : Prop := ∀ (rows : ο → List ι) (o o' : ο), o' ≠ o →
  ∀ state : ι ⊕ ο → R,
    Schedule.execute (fun _ : Unit => 0) (copySumRow rows o) state (.inr o') = state (.inr o')

/-- A row with `r` terms costs `r-1` additions, with zero
cost in the empty case, and contains no product instructions. -/
abbrev CopySumRowCounts {ι : Type v} {ο : Type w} : Prop := ∀ (rows : ο → List ι) (o : ο),
  (copySumRow rows o).cost = (rows o).length - 1 ∧
  (copySumRow rows o).variableProducts = 0 ∧
  (copySumRow rows o).additions = (rows o).length - 1 ∧
  (copySumRow rows o).fixedScalarProducts = 0

/-- Executing a list of rows computes precisely the listed
outputs and preserves every unlisted output. -/
abbrev CopySumRowsCorrect {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (rows : ο → List ι) (keys : List ο) (state : ι ⊕ ο → R) (o : ο),
    Schedule.execute (fun _ : Unit => 0) (copySumRows rows keys) state (.inr o) =
      if o ∈ keys then ((rows o).map (fun i => state (.inl i))).sum else state (.inr o)

/-- The literal row-list counters sum the exact `r-1` costs. -/
abbrev CopySumRowsCounts {ι : Type v} {ο : Type w} : Prop := ∀ (rows : ο → List ι) (keys : List ο),
  (copySumRows rows keys).cost = (keys.map (fun o => (rows o).length - 1)).sum ∧
  (copySumRows rows keys).variableProducts = 0 ∧
  (copySumRows rows keys).additions = (keys.map (fun o => (rows o).length - 1)).sum ∧
  (copySumRows rows keys).fixedScalarProducts = 0

/-- Every actual compiled output is its designated sum. -/
abbrev CopySumProgramCorrect {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [Fintype ο] [DecidableEq ι] [DecidableEq ο] : Prop := ∀ rows : ο → List ι,
  (copySumProgram (R := R) rows).Computes (fun input o => ((rows o).map input).sum)

/-- Exact compiled arithmetic and complete auxiliary storage,
including the shared initialization zero. -/
abbrev CopySumProgramCounts {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} [Fintype ο] : Prop :=
  ∀ rows : ο → List ι,
    (copySumProgram (R := R) rows).variableProducts = 0 ∧
    (copySumProgram (R := R) rows).additions = ∑ o, ((rows o).length - 1) ∧
    (copySumProgram (R := R) rows).fineFixedScalarProducts = 0 ∧
    (copySumProgram (R := R) rows).fineCost = ∑ o, ((rows o).length - 1) ∧
    (copySumProgram (R := R) rows).auxiliaryStorage = Fintype.card ο + 1

end Statements
end MachineProofs.Arithmetic

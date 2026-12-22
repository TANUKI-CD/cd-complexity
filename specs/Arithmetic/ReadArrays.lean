module

public import specs.Arithmetic.FineCounts
public import specs.Arithmetic.LinearCounts

/-!
# Array stages reading previously computed registers

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 3.1,
the successive input-map, cross-product and reconstruction stages.
Each stage reads original inputs or earlier registers and writes
distinct destinations. The disjointness condition below refers
only to addresses actually read by the rows, allowing a direct,
human-readable register schedule with shared intermediate values.

Execution and all counts are those of the existing register
machine. No simultaneous-update or uncharged evaluation oracle
is added by this array notation.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z t

/-- The literal register addresses read by an elementary row;
constant loads read only the fixed coefficient pool. -/
def InputOperation.reads {α : Type v} {χ : Type z} : InputOperation α χ → List α
  | .constant _ => []
  | .copy a | .scale _ a => [a]
  | .add a b | .subtract a b | .multiply a b => [a, b]

/-- Emit a row whose source indices already are actual parent
addresses. Its destination is one writable parent register. -/
def InputOperation.emitAt {ι : Type v} {σ : Type w} {χ : Type z}
    (d : σ) : InputOperation (ι ⊕ σ) χ → Instruction ι σ χ
  | .constant c => .constant d c
  | .copy a => .copy d a
  | .add a b => .add d a b
  | .subtract a b => .subtract d a b
  | .multiply a b => .multiply d a b
  | .scale c a => .scale d c a

/-- Fine fixed-product cost of an elementary row. -/
noncomputable def InputOperation.fineFixedScalarProducts {R : Type u} [CommRing R]
    {α : Type v} {χ : Type z} (constants : χ → R) : InputOperation α χ → ℕ
  | .scale c _ => fineScalarCost (constants c)
  | _ => 0

/-- A row stage as an actual finite list of assignments. -/
def readArray {ι : Type v} {σ : Type w} {χ : Type z} {β : Type t}
    (keys : List β) (destination : β → σ) (rows : β → InputOperation (ι ⊕ σ) χ) : Schedule ι σ χ :=
  keys.map (fun i => (rows i).emitAt (destination i))

/-- Every address actually read is outside every destination
written by this stage. This records the source's data dependencies. -/
def ArrayReadsFrozen {ι : Type v} {σ : Type w} {χ : Type z} {β : Type t}
    (keys : List β) (destination : β → σ) (rows : β → InputOperation (ι ⊕ σ) χ) : Prop :=
  ∀ (i : β) (r : ι ⊕ σ), r ∈ (rows i).reads → ∀ j ∈ keys, r ≠ .inr (destination j)

namespace Statements

/-- A row depends only on its actual read addresses, so
changing unrelated registers leaves its value unchanged. -/
abbrev InputOperationReadCongruence {R : Type u} [CommRing R] {α : Type v} {χ : Type z} : Prop :=
  ∀ (constants : χ → R) (row : InputOperation α χ) (a b : α → R),
    (∀ r ∈ row.reads, a r = b r) → row.eval constants a = row.eval constants b

/-- Each emitted row performs its stated operation and changes
only its actual destination, for arbitrary prior state. -/
abbrev InputOperationStepAt {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} [DecidableEq ι] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (state : ι ⊕ σ → R) (row : InputOperation (ι ⊕ σ) χ) (d : σ),
    Instruction.step constants state (row.emitAt d) =
      Function.update state (.inr d) (row.eval constants state)

/-- Emission preserves the literal source `M,A,E` row counters. -/
abbrev InputOperationEmitAtCounts {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} : Prop :=
  ∀ (constants : χ → R) (row : InputOperation (ι ⊕ σ) χ) (d : σ),
    (row.emitAt d).variableProducts = row.variableProducts ∧
    (row.emitAt d).additions = row.additions ∧
    (row.emitAt d).fineFixedScalarProducts constants = row.fineFixedScalarProducts constants

/-- Reading frozen addresses makes the actual sequential
assignments equal to the source row formulas on the prior state.
Repeated keys, if present, simply recompute the same values. -/
abbrev ReadArrayExecution {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} {β : Type t}
    [DecidableEq ι] [DecidableEq σ] [DecidableEq β] : Prop :=
  ∀ (constants : χ → R) (keys : List β) (destination : β → σ)
    (rows : β → InputOperation (ι ⊕ σ) χ), Function.Injective destination →
    ArrayReadsFrozen keys destination rows → ∀ (state : ι ⊕ σ → R) (i : β),
      Schedule.execute constants (readArray keys destination rows) state (.inr (destination i)) =
        if i ∈ keys then (rows i).eval constants state else state (.inr (destination i))

/-- A stage preserves every register outside its listed
destinations, including all the original input ports. -/
abbrev ReadArrayOutside {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} {β : Type t}
    [DecidableEq ι] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (keys : List β) (destination : β → σ)
    (rows : β → InputOperation (ι ⊕ σ) χ) (state : ι ⊕ σ → R) (r : ι ⊕ σ),
    (∀ i ∈ keys, r ≠ .inr (destination i)) →
      Schedule.execute constants (readArray keys destination rows) state r = state r

/-- The exact source counters of a stage are the sums of the
actual emitted rows, also for the value-aware fine `E`. -/
abbrev ReadArrayCounts {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} {β : Type t} : Prop :=
  ∀ (constants : χ → R) (keys : List β) (destination : β → σ)
    (rows : β → InputOperation (ι ⊕ σ) χ),
    (readArray keys destination rows).variableProducts = (keys.map fun i => (rows i).variableProducts).sum ∧
    (readArray keys destination rows).additions = (keys.map fun i => (rows i).additions).sum ∧
    (readArray keys destination rows).fineFixedScalarProducts constants =
      (keys.map fun i => (rows i).fineFixedScalarProducts constants).sum

/-- A source row model describes each computed destination.
It suffices that the actual prior state agrees with that model
on the row's actual reads; other prior registers are arbitrary. -/
abbrev ReadArrayModelExecution {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} {β : Type t}
    [DecidableEq ι] [DecidableEq σ] [DecidableEq β] : Prop :=
  ∀ (constants : χ → R) (keys : List β) (destination : β → σ)
    (rows : β → InputOperation (ι ⊕ σ) χ), Function.Injective destination →
    ArrayReadsFrozen keys destination rows → ∀ (model state : ι ⊕ σ → R),
    (∀ i, (rows i).eval constants model = model (.inr (destination i))) →
    (∀ i, ∀ r ∈ (rows i).reads, state r = model r) →
    ∀ i ∈ keys, Schedule.execute constants (readArray keys destination rows) state
      (.inr (destination i)) = model (.inr (destination i))

end Statements
end MachineProofs.Arithmetic

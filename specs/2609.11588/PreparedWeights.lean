module

public import specs.«2609.11588».WeightsSchedule
public import specs.Arithmetic.LinearCounts

/-!
# Executed weight preparation and installation of the evaluation pool

Source: `sources/2609.11588/main.tex`, the weight-preparation
paragraph of Theorem `thm:arithmetic`, Algorithm `alg:multiplication`,
and the shared-data argument of Proposition `prop:workspace`.

The source prepares fixed weights before evaluating the variable
operands. We use three actual programs in that order: preparation
from `μ₁,…,μₙ,0,1`, installation of the evaluation pool by copies
and constant loads, and evaluation with the installed pool. The
arithmetic counters add the three instruction-list counters.

The evaluator is already compiled with a fixed pool. To reuse its
code, bind every pool entry whose value is a weight to an address
of the prepared top table. Equal weights may share an address.
All lower tables occur in that top table by inherited left halves.
The installation program's other fixed data contain zero in the
bound entries; those entries are obtained by actual copies from
the preparation output. Other fixed coefficient data are retained.
This binding depends only on fixed data, before either operand.

The installed program's variable-input code is unchanged. Its
pool is the result of the two preceding actual runs. Preparation
is charged separately, as in the source; fixed multiplication in
the evaluator remains multiplication by an input-independent
coefficient. The storage budget retains every stage's arrays and
pools, allowing even separate copies of the installed pool.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v w
variable {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}

/-- A lower weight occurs in the top table by repeatedly choosing
the inherited left half; address operations cost no ring arithmetic. -/
def weightAncestor (lower : ℕ) : (distance : ℕ) → (Fin lower → Bool) → (Fin (lower + distance) → Bool)
  | 0, i => i
  | distance + 1, i => Fin.cons false (weightAncestor lower distance i)

/-- Fixed binding of an evaluator pool entry to a prepared weight
address, whenever its value is a weight. Coincident weights may
share any such address. This is a finite choice of read locations. -/
noncomputable def weightConstantAddress (μ : ℕ → R) (n : ℕ) (p : Program R ι ο) (c : Fin p.constantCount) :
    Option (Fin n → Bool) := by
  classical
  exact if h : ∃ i : Fin n → Bool, p.constants c = pairingWeights μ n i then some (Classical.choose h) else none

/-- Fixed installation data. A weight-bound entry stores only
zero here, because its value will be copied from preparation. -/
noncomputable def weightOtherConstant (μ : ℕ → R) (n : ℕ) (p : Program R ι ο) (c : Fin p.constantCount) : R :=
  match weightConstantAddress μ n p c with
  | some _ => 0
  | none => p.constants c

/-- Actual pool installation: copy a prepared weight or load
one of the remaining fixed coefficients. Both operations are free
ring arithmetic and are counted in coefficient storage. -/
noncomputable def weightInstallRow (μ : ℕ → R) (n : ℕ) (p : Program R ι ο) (c : Fin p.constantCount) :
    InputOperation (Fin n → Bool) (Fin p.constantCount) :=
  match weightConstantAddress μ n p c with
  | some i => .copy i
  | none => .constant c

/-- Actual finite installation program for all evaluator constants. -/
noncomputable def weightInstallProgram (μ : ℕ → R) (n : ℕ) (p : Program R ι ο) :
    Program R (Fin n → Bool) (Fin p.constantCount) :=
  tabulateProgram p.constantCount (weightOtherConstant μ n p) (weightInstallRow μ n p)

/-- The evaluator with precisely its original code and the pool
returned by actual preparation followed by actual installation.
Both preceding runs have no dependence on the two variable inputs. -/
noncomputable def weightPreparedProgram (μ : ℕ → R) (n : ℕ) (p : Program R ι ο) : Program R ι ο :=
  { p with constants := (weightInstallProgram μ n p).run ((weightsProgram μ n).run Empty.elim) }

/-- Total input-dependent products in the three actual stages. -/
noncomputable def weightPreparedVariableProducts (μ : ℕ → R) (n : ℕ) (p : Program R ι ο) : ℕ :=
  (weightsProgram μ n).variableProducts + (weightInstallProgram μ n p).variableProducts +
    (weightPreparedProgram μ n p).variableProducts

/-- Total additions/subtractions, including preparation. -/
noncomputable def weightPreparedAdditions (μ : ℕ → R) (n : ℕ) (p : Program R ι ο) : ℕ :=
  (weightsProgram μ n).additions + (weightInstallProgram μ n p).additions + (weightPreparedProgram μ n p).additions

/-- Total fixed-coefficient products, including preparation. -/
noncomputable def weightPreparedFixedProducts (μ : ℕ → R) (n : ℕ) (p : Program R ι ο) : ℕ :=
  (weightsProgram μ n).fixedScalarProducts + (weightInstallProgram μ n p).fixedScalarProducts +
    (weightPreparedProgram μ n p).fixedScalarProducts

/-- Total ring arithmetic in preparation, installation and evaluation. -/
noncomputable def weightPreparedCost (μ : ℕ → R) (n : ℕ) (p : Program R ι ο) : ℕ :=
  (weightsProgram μ n).cost + (weightInstallProgram μ n p).cost + (weightPreparedProgram μ n p).cost

/-- A conservative complete allocation budget: preparation pool
and workspace, its top output, installation pool and output,
and the evaluator's full pool and workspace. Original variable
input and final output arrays are excluded, as in the source. -/
noncomputable def weightPreparedStorage (μ : ℕ → R) (n : ℕ) (p : Program R ι ο) : ℕ :=
  (weightsProgram μ n).auxiliaryStorage + 2 ^ n + (weightInstallProgram μ n p).auxiliaryStorage +
    p.constantCount + (weightPreparedProgram μ n p).auxiliaryStorage

namespace Statements

/-- Exact separate arithmetic of the three source array phases. -/
abbrev WeightPhaseLinearCounts : Prop := ∀ n : ℕ,
  (weightCopy n).additions = 0 ∧ (weightCopy n).fixedScalarProducts = 0 ∧
  (weightScale n).additions = 0 ∧ (weightScale n).fixedScalarProducts = 2 ^ n ∧
  (weightNegate n).additions = 2 ^ n ∧ (weightNegate n).fixedScalarProducts = 0

/-- Each created weight uses one subtraction and one fixed
product. The `+1` identities avoid truncated subtraction. -/
abbrev WeightScheduleLinearCounts : Prop := ∀ n : ℕ,
  (weightSchedule n).additions + 1 = 2 ^ n ∧ (weightSchedule n).fixedScalarProducts + 1 = 2 ^ n

/-- The actual compiled preparation's two separate source
counters are both exactly `N-1`. -/
abbrev WeightsProgramLinearCounts : Prop := ∀ (μ : ℕ → R) (n : ℕ),
  (weightsProgram μ n).additions = 2 ^ n - 1 ∧ (weightsProgram μ n).fixedScalarProducts = 2 ^ n - 1

/-- Repeated inherited left halves preserve the lower weight. -/
abbrev WeightAncestorValue : Prop := ∀ (μ : ℕ → R) (lower distance : ℕ) (i : Fin lower → Bool),
  pairingWeights μ (lower + distance) (weightAncestor lower distance i) = pairingWeights μ lower i

/-- Every lower-level weight is present in the computed top table. -/
abbrev WeightLowerInTop : Prop := ∀ (μ : ℕ → R) (lower n : ℕ), lower ≤ n →
  ∀ i : Fin lower → Bool, ∃ j : Fin n → Bool, pairingWeights μ n j = pairingWeights μ lower i

/-- A selected prepared address has exactly the original pool
value; an unbound entry cannot equal any top-table weight. -/
abbrev WeightConstantAddressCorrect : Prop := ∀ (μ : ℕ → R) (n : ℕ) (p : Program R ι ο) (c : Fin p.constantCount),
  (∀ i, weightConstantAddress μ n p c = some i → p.constants c = pairingWeights μ n i) ∧
  (weightConstantAddress μ n p c = none → ∀ i, p.constants c ≠ pairingWeights μ n i)

/-- Every pool entry equal to any lower source weight is bound
to a prepared top address. Its installation row is a copy, and
that slot contains only zero in the installation's static data. -/
abbrev WeightConstantPreparedOrigin : Prop := ∀ (μ : ℕ → R) (n : ℕ) (p : Program R ι ο)
  (c : Fin p.constantCount) (lower : ℕ), lower ≤ n → ∀ i : Fin lower → Bool,
  p.constants c = pairingWeights μ lower i → ∃ j : Fin n → Bool,
    weightConstantAddress μ n p c = some j ∧ pairingWeights μ n j = pairingWeights μ lower i ∧
    weightInstallRow μ n p c = .copy j ∧ weightOtherConstant μ n p c = 0

/-- Actual execution of installation on arbitrary supplied data,
with zero charged arithmetic and its complete residual fixed pool. -/
abbrev WeightInstallProgramCorrect : Prop := ∀ (μ : ℕ → R) (n : ℕ) (p : Program R ι ο),
  (weightInstallProgram μ n p).Computes (fun prepared c =>
    (weightConstantAddress μ n p c).elim (weightOtherConstant μ n p c) prepared) ∧
  (weightInstallProgram μ n p).variableProducts = 0 ∧ (weightInstallProgram μ n p).additions = 0 ∧
  (weightInstallProgram μ n p).fixedScalarProducts = 0 ∧ (weightInstallProgram μ n p).cost = 0 ∧
  (weightInstallProgram μ n p).auxiliaryStorage = p.constantCount

/-- Running preparation and then installation recovers the
original evaluator pool, with every weight-bound entry read from
the actual preparation output. -/
abbrev WeightInstalledConstants : Prop := ∀ (μ : ℕ → R) (n : ℕ) (p : Program R ι ο),
  (weightInstallProgram μ n p).run ((weightsProgram μ n).run Empty.elim) = p.constants

/-- Consequently the program with the actually installed pool
is equal to the intended fixed-data evaluator. -/
abbrev WeightPreparedProgramEq : Prop := ∀ (μ : ℕ → R) (n : ℕ) (p : Program R ι ο),
  weightPreparedProgram μ n p = p

/-- Exact total counters of the three actual stages. Preparation
adds no input-dependent products and adds `N-1` to both `A,E`. -/
abbrev WeightPreparedCounts : Prop := ∀ (μ : ℕ → R) (n : ℕ) (p : Program R ι ο),
  weightPreparedVariableProducts μ n p = p.variableProducts ∧
  weightPreparedAdditions μ n p = p.additions + (2 ^ n - 1) ∧
  weightPreparedFixedProducts μ n p = p.fixedScalarProducts + (2 ^ n - 1) ∧
  weightPreparedCost μ n p = p.cost + 2 * (2 ^ n - 1)

/-- The source's `T=M+A+E` for the complete three-stage
computation, by the actual instruction partition in every stage. -/
abbrev WeightPreparedCostParts : Prop := ∀ (μ : ℕ → R) (n : ℕ) (p : Program R ι ο),
  weightPreparedCost μ n p = weightPreparedVariableProducts μ n p +
    weightPreparedAdditions μ n p + weightPreparedFixedProducts μ n p

/-- All retained preparation/installation/evaluation arrays and
pools are bounded by `8N` plus three copies of the evaluation's
complete auxiliary storage. Hence linear evaluation storage
remains linear after the source's weight preparation. -/
abbrev WeightPreparedStorageBound : Prop := ∀ (μ : ℕ → R) (n : ℕ) (p : Program R ι ο),
  weightPreparedStorage μ n p ≤ 8 * 2 ^ n + 3 * p.auxiliaryStorage

end Statements
end MachineProofs.CayleyDickson

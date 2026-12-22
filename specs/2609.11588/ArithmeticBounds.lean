module

public import specs.«2609.11588».PackedFusion
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Numerical bookkeeping in the sharp arithmetic-count proof

Source: `sources/2609.11588/main.tex`, Theorem `thm:arithmetic`,
its work-per-call table, equations `eq:call-bound`, `eq:root-bound`,
`eq:general-arithmetic-counts`, `eq:one-call-counts`, and the call
sums in its proof. These statements verify the numerical identities
and inequalities separately from construction of the optimized full
recursive and root programs. They do not assume those programs exist.

All instruction budgets and per-call bounds are natural numbers.
The closed product formulas use integers: the displayed `n-3` is
signed, in particular at `n=2`, and is never truncated subtraction.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u v

/-- The source's constant `κ_A`, with `d` coefficient generators
and the chosen coefficient product count `β=β_S`. -/
def arithmeticKappaA (d β : ℕ) : ℕ := 3 * d ^ 3 + 6 * d * β + 3 * d

/-- The source's constant `κ_E` for fixed-scalar products. -/
def arithmeticKappaE (d β : ℕ) : ℕ := 3 * d ^ 3 + 3 * d ^ 2 + d + (6 * d + 3) * β

/-- Add the six addition/subtraction entries in the source's
work-per-call table, with `q=2m+1`. This is a budget for a call's
own work, excluding its recursive calls. -/
def callAdditionTable (d β m : ℕ) : ℕ :=
  β * (4 * m - 1) + (2 * (2 * m + 1) * β) * (d - 1) + ((2 * m + 1) * d) * (β - 1) +
    3 * (d ^ 3 - d) * m + 8 * d * m

/-- Add the fixed-product entries of the same six rows; the
halving row contributes `dm` and coefficient additions contribute zero. -/
def callFixedTable (d β m : ℕ) : ℕ :=
  3 * β * m + (2 * (2 * m + 1) * β) * d + ((2 * m + 1) * d) * β +
    3 * (d ^ 3 + d ^ 2) * m + d * m

/-- The root's addition budget before domination by `κ_A`:
one direct base-ring `B`, three fixed multiplications, eight
coefficient additions, and `2m` projections. -/
def rootAdditionTable (d m : ℕ) : ℕ :=
  (4 * m - 1) + 3 * (d ^ 3 - d) * m + 8 * d * m + 2 * m * (d - 1)

/-- The root's fixed-product budget, with its `2m` projections
and the fixed multiplications and halving of the two-call schedule. -/
def rootFixedTable (d m : ℕ) : ℕ :=
  3 * m + 3 * (d ^ 3 + d ^ 2) * m + d * m + 2 * m * d

/-- Count the level-`j` nodes of the source's binary coefficient
recursion. Levels zero and one have no counted nodes; a level-two
node has no counted descendants; every higher node has two copies
of the preceding level's subtree. -/
def kernelLevelCalls : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, j => (if j = n + 2 then 1 else 0) + 2 * kernelLevelCalls (n + 1) j

/-- The source's closed expression for coefficient-kernel calls
below a two-call root, zero outside `2≤j<n`. Its agreement with
the recursive tree is stated separately below. -/
def twoRootLevelCalls (n j : ℕ) : ℕ := if 2 ≤ j ∧ j < n then 2 ^ (n - j) else 0

/-- The corresponding call multiplicity below a one-call root. -/
def oneRootLevelCalls (n j : ℕ) : ℕ := if 2 ≤ j ∧ j < n then 2 ^ (n - 1 - j) else 0

/-- The literal integer-valued sum of the coefficient-kernel
product budgets below the two-call root. Each summand is the
number of calls times `6β(2^(j-1)-1)`. -/
def twoRootProductSum (β n : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ico 2 n, (2 : ℤ) ^ (n - j) * (6 * (β : ℤ) * ((2 : ℤ) ^ (j - 1) - 1))

/-- The source's one-call subtree product sum, on the same levels. -/
def oneRootProductSum (β n : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ico 2 n, (2 : ℤ) ^ (n - 1 - j) * (6 * (β : ℤ) * ((2 : ℤ) ^ (j - 1) - 1))

/-- Equation `eq:general-arithmetic-counts`, multiplication column.
The subtraction in `(n:ℤ)-3` is signed as in the paper. -/
def generalProductBound (β n : ℕ) : ℤ :=
  (3 * (β : ℤ) * ((n : ℤ) - 3) + 6) * (2 : ℤ) ^ n + 12 * (β : ℤ) - 8

/-- Equation `eq:one-call-counts`, with its signed `n-3`. -/
def oneCallProductBound (β n : ℕ) : ℤ :=
  (3 * (β : ℤ) * ((n : ℤ) - 3) + 12) * (2 : ℤ) ^ (n - 1) + 6 * (β : ℤ) - 8

namespace Statements

/-- Summing the addition column of the six-row table gives
`κ_A m + 3β(d-1)-d`. Writing `+d` avoids any truncated correction. -/
abbrev CallAdditionTableTotal : Prop := ∀ d β m : ℕ, 1 ≤ d → 1 ≤ β → 1 ≤ m →
  callAdditionTable d β m + d = arithmeticKappaA d β * m + 3 * β * (d - 1)

/-- The corresponding fixed-product column sums without a
negative correction: `κ_E m + 3dβ`. -/
abbrev CallFixedTableTotal : Prop := ∀ d β m : ℕ,
  callFixedTable d β m = arithmeticKappaE d β * m + 3 * d * β

/-- The constant terms are absorbed by the source constants.
The slightly stronger addition estimate implies its printed inequality. -/
abbrev CallConstantAbsorption : Prop := ∀ d β : ℕ,
  3 * β * (d - 1) ≤ arithmeticKappaA d β ∧ 3 * d * β ≤ arithmeticKappaE d β

/-- Equation `eq:call-bound` for the addition and fixed-product
table columns, since `m+1=2^(j-1)` at the source level. -/
abbrev CallTableBound : Prop := ∀ d β m : ℕ, 1 ≤ d → 1 ≤ β → 1 ≤ m →
  callAdditionTable d β m ≤ arithmeticKappaA d β * (m + 1) ∧
  callFixedTable d β m ≤ arithmeticKappaE d β * (m + 1)

/-- The root's displayed two-call addition and fixed-product
formulas. Its `-1` is expressed by adding one to both sides. -/
abbrev RootTableTotal : Prop := ∀ d m : ℕ, 1 ≤ d → 1 ≤ m →
  rootAdditionTable d m + 1 = (3 * d ^ 3 + 7 * d + 2) * m ∧
  rootFixedTable d m = 3 * (d ^ 3 + d ^ 2 + d + 1) * m

/-- The two root coefficients are dominated by `κ_A,κ_E`
under the source's `d≥1, β≥1` hypotheses. -/
abbrev RootConstantsDominated : Prop := ∀ d β : ℕ, 1 ≤ d → 1 ≤ β →
  3 * d ^ 3 + 7 * d + 2 ≤ arithmeticKappaA d β ∧
  3 * (d ^ 3 + d ^ 2 + d + 1) ≤ arithmeticKappaE d β

/-- Equation `eq:root-bound` for the two linear arithmetic
columns, following the displayed root table. -/
abbrev RootTableBound : Prop := ∀ d β m : ℕ, 1 ≤ d → 1 ≤ β → 1 ≤ m →
  rootAdditionTable d m ≤ arithmeticKappaA d β * (m + 1) ∧
  rootFixedTable d m ≤ arithmeticKappaE d β * (m + 1)

/-- The exact chosen-formula fusion program already satisfies
the per-call linear bounds; the remaining three rows only enlarge
its budget. This connects the table bookkeeping to actual code. -/
abbrev PackedFusionCallBound {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β) (formula : CoefficientFormula model β)
    (μ : ℕ → R) (n : ℕ) (pivot : NonunitIndex n),
    (packedFusionProgram model β hβ formula μ n pivot).additions ≤ arithmeticKappaA model.dimension β * 2 ^ n ∧
    (packedFusionProgram model β hβ formula μ n pivot).fixedScalarProducts ≤ arithmeticKappaE model.dimension β * 2 ^ n

/-- The actual binary-tree node count has the expected closed
form, including zero outside the counted levels and the direct
level-two base case. -/
abbrev KernelLevelCallsFormula : Prop := ∀ n j : ℕ,
  kernelLevelCalls n j = if 2 ≤ j ∧ j ≤ n then 2 ^ (n - j) else 0

/-- The two-call root has two preceding-level kernel subtrees;
the one-call root has one. At root levels at most two these
counts vanish, as the source's direct base cases require. -/
abbrev RootLevelCallsFormula : Prop := ∀ n j : ℕ,
  twoRootLevelCalls n j = 2 * kernelLevelCalls (n - 1) j ∧
  oneRootLevelCalls n j = kernelLevelCalls (n - 1) j

/-- At any coefficient-kernel level `2≤j<n`, all calls together
give the same linear budget `κ·2^(n-1)`. -/
abbrev SameLevelLinearBudget : Prop := ∀ n j κ : ℕ, 2 ≤ j → j < n →
  twoRootLevelCalls n j * (κ * 2 ^ (j - 1)) = κ * 2 ^ (n - 1)

/-- Replacing a two-call root by a one-call root halves each
coefficient-kernel call multiplicity on its nonempty levels. -/
abbrev HalfLevelCalls : Prop := ∀ n j : ℕ, 2 ≤ j → j < n →
  2 * oneRootLevelCalls n j = twoRootLevelCalls n j

/-- Summing the equal level budgets and the root gives the
source's `n-1` levels, with no kernel level when `n=2`. -/
abbrev AllLevelsLinearBudget : Prop := ∀ n κ : ℕ, 2 ≤ n →
  (∑ j ∈ Finset.Ico 2 n, twoRootLevelCalls n j * (κ * 2 ^ (j - 1))) + κ * 2 ^ (n - 1) =
    (n - 1) * κ * 2 ^ (n - 1)

/-- The exact two-call coefficient-kernel product sum in the
source proof, including the empty sum at `n=2`. -/
abbrev TwoRootProductSumFormula : Prop := ∀ β n : ℕ, 2 ≤ n →
  twoRootProductSum β n = 6 * (β : ℤ) * (((n : ℤ) - 3) * (2 : ℤ) ^ (n - 1) + 2)

/-- The one-call sum in the source proof. Again `n=2` is an
empty sum, and the signed closed expression evaluates to zero. -/
abbrev OneRootProductSumFormula : Prop := ∀ β n : ℕ, 2 ≤ n →
  oneRootProductSum β n = 6 * (β : ℤ) * (((n : ℤ) - 3) * (2 : ℤ) ^ (n - 2) + 1)

/-- Adding the two-call root's `6(2^(n-1)-1)` products and
scalar-imaginary reconstruction's `3·2^n-2` gives precisely the
multiplication expression in `eq:general-arithmetic-counts`. -/
abbrev GeneralProductBudgetIdentity : Prop := ∀ β n : ℕ, 2 ≤ n →
  twoRootProductSum β n + 6 * ((2 : ℤ) ^ (n - 1) - 1) + (3 * (2 : ℤ) ^ n - 2) = generalProductBound β n

/-- The identical reconstruction and direct root, with the
one-call subtree, give `eq:one-call-counts`. This is a numerical
identity; program correctness is a separate construction obligation. -/
abbrev OneCallProductBudgetIdentity : Prop := ∀ β n : ℕ, 2 ≤ n →
  oneRootProductSum β n + 6 * ((2 : ℤ) ^ (n - 1) - 1) + (3 * (2 : ℤ) ^ n - 2) = oneCallProductBound β n

/-- The source's linear arithmetic columns result from `n-1`
level budgets, `3N-3,N-1` reconstruction work and `N-1,N-1`
weight preparation. Corrections are expressed without truncation. -/
abbrev GeneralLinearBudgetIdentities : Prop := ∀ d β n : ℕ, 2 ≤ n →
  ((n - 1) * arithmeticKappaA d β * 2 ^ (n - 1) + (3 * 2 ^ n - 3) + (2 ^ n - 1)) + 4 =
    (arithmeticKappaA d β * (n - 1) + 8) * 2 ^ (n - 1) ∧
  ((n - 1) * arithmeticKappaE d β * 2 ^ (n - 1) + (2 ^ n - 1) + (2 ^ n - 1)) + 2 =
    (arithmeticKappaE d β * (n - 1) + 4) * 2 ^ (n - 1)

/-- The specialization `β_S=3` gives the source's displayed
field/real rank polynomial `(9n-21)2^n+28`. -/
abbrev QuadraticProductBudget : Prop := ∀ n : ℕ,
  generalProductBound 3 n = (9 * (n : ℤ) - 21) * (2 : ℤ) ^ n + 28

/-- Proposition `prop:workspace`: all pairing-weight tables,
from level zero through `n`, have combined length `2N-1`.
The equation with `+1` avoids natural subtraction. -/
abbrev PairingWeightTotalLength : Prop := ∀ n : ℕ,
  (∑ j ∈ Finset.range (n + 1), 2 ^ j) + 1 = 2 ^ (n + 1)

/-- The source's elementary `n≤N`, used to absorb the levelwise
fixed parameter lists into linear auxiliary storage. -/
abbrev LevelLeDimension : Prop := ∀ n : ℕ, n ≤ 2 ^ n

end Statements
end MachineProofs.CayleyDickson

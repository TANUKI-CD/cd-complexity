module

public import specs.«2609.11588».StandardComplexNode
public import specs.«2609.11588».OctonionCoordinates
public import specs.«2609.11588».PackedKernel

/-!
# The complete standard complex kernel with the octonion leaf

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 4.2,
its complex kernels `C_k`, level-two direct evaluation, level-three
octonion base case, and the exact complex-node recurrences.

The public arrays contain the real and imaginary parts of precisely
the `2^k-1` nonunit tower coordinates. All recursive calls expand
into actual programs. The exact source-address equivalences connect
the split nodes and the seven-coordinate leaf to this common basis.
The zero unit coefficient is inserted only when decoding results.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} [CommRing R]

/-- Decode two actual real coefficients of each complex coordinate. -/
def standardComplexArray {ι : Type v} (data : ι × Bool → ℝ) : ι → ℂ :=
  fun i => ⟨data (i, false), data (i, true)⟩

/-- Fixed exact tower layouts, nonempty first-term pivots, and
the exact source octonion-coordinate layout. -/
structure StandardComplexKernelChoices where
  tower : PackedKernelChoices
  octonion : OctonionCoordinateLayout

/-- The actual real-port interface of the source complex kernel. -/
abbrev StandardComplexKernelProgram (n : ℕ) := StandardComplexChild (NonunitIndex n)

/-- Split real-port equality uses the componentwise source
coordinate equality already fixed by the finite tower basis. -/
instance (n : ℕ) : DecidableEq (StandardBComplexOutput (NonunitIndex n)) :=
  letI : DecidableEq (SharpBIndex (NonunitIndex n)) := instDecidableEqSum
  instDecidableEqProd

/-- Operand-side labels use the same componentwise equality. -/
instance (n : ℕ) : DecidableEq (StandardBComplexInput (NonunitIndex n)) := instDecidableEqProd

/-- Original complex operand in full tower coordinates after
inserting its known zero whole-unit coefficient. -/
def standardComplexKernelOperand (n : ℕ) (input : Bool × (NonunitIndex n × Bool) → ℝ) (side : Bool) :
    Coordinates ℂ n := insertNonunit n (standardComplexArray (fun j => input (side, j)))

/-- Free fixed source-address selection for a split node's input. -/
def standardComplexKernelReadInput (choices : StandardComplexKernelChoices) (n : ℕ)
    (input : Bool × (NonunitIndex (n + 1) × Bool) → ℝ) : StandardBComplexInput (NonunitIndex n) → ℝ :=
  fun j => input (j.1, (choices.tower.layout.split n j.2.1, j.2.2))

/-- Actual initialized wrapper selecting the exact split inputs
and copying its outputs to their exact nonunit tower addresses. -/
noncomputable def standardComplexKernelRelabel (choices : StandardComplexKernelChoices) (n : ℕ)
    (p : Program ℝ (StandardBComplexInput (NonunitIndex n)) (StandardBComplexOutput (NonunitIndex n))) :
    StandardComplexKernelProgram (n + 1) :=
  selectProgram p (fun j => (choices.tower.layout.split n j.1, j.2))
    (fun o => ((choices.tower.layout.split n).symm o.1, o.2))

/-- Actual zero code for scalar and one-dimensional imaginary
base levels. The sole fixed zero remains counted in storage. -/
noncomputable def standardComplexKernelZero (n : ℕ) : StandardComplexKernelProgram n :=
  tabulateProgram 1 (fun _ => 0) (fun _ => .constant 0)

/-- One complete standard complex node, in public tower addresses. -/
noncomputable def standardComplexKernelNode (choices : StandardComplexKernelChoices) (n : ℕ)
    (pivot : NonunitIndex n) (child : StandardComplexKernelProgram n) : StandardComplexKernelProgram (n + 1) :=
  standardComplexKernelRelabel choices n (standardComplexNodeProgram pivot child)

/-- Complete actual source kernel: direct level two, the actual
243-operation octonion at level three, and two-call recursion above. -/
noncomputable def standardComplexKernelProgram (choices : StandardComplexKernelChoices) :
    (n : ℕ) → StandardComplexKernelProgram n
  | 0 => standardComplexKernelZero 0
  | 1 => standardComplexKernelZero 1
  | 2 => standardComplexKernelRelabel choices 1 (standardComplexBProgram (choices.tower.pivot 0))
  | 3 => octonionCoordinatesProgram choices.octonion
  | n + 4 => standardComplexKernelNode choices (n + 3) (choices.tower.pivot (n + 2))
      (standardComplexKernelProgram choices (n + 3))

/-- Prescribed original-input linear operands of the plus or
minus actual child call, in the child's public real-port convention. -/
def standardComplexKernelChildInput (choices : StandardComplexKernelChoices) (n : ℕ)
    (input : Bool × (NonunitIndex (n + 1) × Bool) → ℝ) (sign : Bool) :
    Bool × (NonunitIndex n × Bool) → ℝ :=
  standardComplexChildInput (standardComplexKernelReadInput choices n input) (finTwoEquiv.symm sign)

/-- The full source node value with the two actual child runs.
The coefficient `i/2` equals `-(2i)⁻¹` in the source formula. -/
noncomputable def standardComplexKernelNodeValue (choices : StandardComplexKernelChoices) (n : ℕ)
    (child : StandardComplexKernelProgram n) (input : Bool × (NonunitIndex (n + 1) × Bool) → ℝ) :
    Coordinates ℂ (n + 1) :=
  let x := standardComplexKernelOperand (n + 1) input false
  let y := standardComplexKernelOperand (n + 1) input true
  let z := fun sign => insertNonunit n (standardComplexArray
    (child.run (standardComplexKernelChildInput choices n input sign)))
  nonrecursive (fun _ => (-1 : ℂ)) n x y +
    pair ((1 / 2 : ℂ) • (z false + z true)) ((Complex.I / 2) • (z false - z true))

namespace Statements

/-- All exact fixed address data and accumulation pivots exist. -/
abbrev StandardComplexKernelChoicesExist : Prop := Nonempty StandardComplexKernelChoices

/-- Every diagonal pairing weight of the standard tower is one. -/
abbrev StandardPairingWeights : Prop := ∀ n : ℕ,
  pairingWeights (fun _ => (-1 : R)) n = fun _ => 1

/-- The standard split polynomial in the benchmark is precisely
the previously specified full-coordinate nonrecursive map. -/
abbrev StandardNonrecursiveBridge : Prop := ∀ (n : ℕ) (x y : SharpBIndex (NonunitIndex n) → R),
  unpackSharp n (sharpBValue (-1) (fun _ => 1) x y) =
    nonrecursive (fun _ => (-1 : R)) n (unpackSharp n x) (unpackSharp n y)

/-- Actual coordinate selection decodes by the exact source unpacking. -/
abbrev StandardComplexKernelRelabelDecode : Prop :=
  ∀ (choices : StandardComplexKernelChoices) (n : ℕ)
    (p : Program ℝ (StandardBComplexInput (NonunitIndex n)) (StandardBComplexOutput (NonunitIndex n)))
    (input : Bool × (NonunitIndex (n + 1) × Bool) → ℝ),
    insertNonunit (n + 1) (standardComplexArray ((standardComplexKernelRelabel choices n p).run input)) =
      unpackSharp n (standardComplexArray (p.run (standardComplexKernelReadInput choices n input)))

/-- The selected split input unpacks to the original imaginary
operand in the complete tower basis. -/
abbrev StandardComplexKernelReadDecode : Prop :=
  ∀ (choices : StandardComplexKernelChoices) (n : ℕ)
    (input : Bool × (NonunitIndex (n + 1) × Bool) → ℝ) (side : Bool),
    unpackSharp n (standardBComplexOperand (standardComplexKernelReadInput choices n input) side) =
      standardComplexKernelOperand (n + 1) input side

/-- Zero branches have no arithmetic and decode to zero;
their stored fixed zero is included in auxiliary storage. -/
abbrev StandardComplexKernelZeroCorrect : Prop := ∀ n : ℕ,
  (standardComplexKernelZero n).Computes (fun _ _ => 0) ∧
  (standardComplexKernelZero n).variableProducts = 0 ∧
  (standardComplexKernelZero n).additions = 0 ∧
  (standardComplexKernelZero n).fineFixedScalarProducts = 0 ∧
  (standardComplexKernelZero n).fineCost = 0 ∧
  (standardComplexKernelZero n).auxiliaryStorage = 1 ∧
  ∀ input, insertNonunit n (standardComplexArray ((standardComplexKernelZero n).run input)) = 0

/-- Each actual child operand decodes to exactly the source's
`u±is` or `v±it` in full lower-level coordinates. -/
abbrev StandardComplexKernelChildDecode : Prop :=
  ∀ (choices : StandardComplexKernelChoices) (n : ℕ)
    (input : Bool × (NonunitIndex (n + 1) × Bool) → ℝ) (sign side : Bool),
    standardComplexKernelOperand n (standardComplexKernelChildInput choices n input sign) side =
      left (standardComplexKernelOperand (n + 1) input side) +
        (if sign then -Complex.I else Complex.I) •
          imaginaryPart (right (standardComplexKernelOperand (n + 1) input side))

/-- Actual node execution equals its source formula with both
actual child runs, without assuming a child's mathematical correctness. -/
abbrev StandardComplexKernelNodeDecode : Prop :=
  ∀ (choices : StandardComplexKernelChoices) (n : ℕ) (pivot : NonunitIndex n)
    (child : StandardComplexKernelProgram n) (input : Bool × (NonunitIndex (n + 1) × Bool) → ℝ),
    insertNonunit (n + 1) (standardComplexArray ((standardComplexKernelNode choices n pivot child).run input)) =
      standardComplexKernelNodeValue choices n child input

/-- Exact actual node arithmetic in terms of the lower dimension,
including the complete fixed-address wrapper and its storage. -/
abbrev StandardComplexKernelNodeCounts : Prop :=
  ∀ (choices : StandardComplexKernelChoices) (n : ℕ) (pivot : NonunitIndex n) (child : StandardComplexKernelProgram n),
    (standardComplexKernelNode choices n pivot child).variableProducts = 2 * child.variableProducts + 18 * (2 ^ n - 1) ∧
    (standardComplexKernelNode choices n pivot child).additions = 2 * child.additions + 38 * (2 ^ n - 1) + 2 ∧
    (standardComplexKernelNode choices n pivot child).fineFixedScalarProducts =
      2 * child.fineFixedScalarProducts + 4 * (2 ^ n - 1) ∧
    (standardComplexKernelNode choices n pivot child).fineCost = 2 * child.fineCost + 60 * (2 ^ n - 1) + 2 ∧
    (standardComplexKernelNode choices n pivot child).auxiliaryStorage = child.auxiliaryStorage + 108 * (2 ^ n - 1) + 53

/-- A correct actual child makes the complete node compute the
standard tower's alternating product on all represented operands. -/
abbrev StandardComplexKernelNodeAlternating : Prop :=
  ∀ (choices : StandardComplexKernelChoices) (n : ℕ) (pivot : NonunitIndex n) (child : StandardComplexKernelProgram n),
    (∀ input, insertNonunit n (standardComplexArray (child.run input)) =
      alternating (fun _ => (-1 : ℂ)) (1 / 2) n
        (standardComplexKernelOperand n input false) (standardComplexKernelOperand n input true)) →
    ∀ input, insertNonunit (n + 1) (standardComplexArray ((standardComplexKernelNode choices n pivot child).run input)) =
      alternating (fun _ => (-1 : ℂ)) (1 / 2) (n + 1)
        (standardComplexKernelOperand (n + 1) input false) (standardComplexKernelOperand (n + 1) input true)

/-- The complete actual standard complex family, including the
optimized octonion leaf, computes the literal alternating product. -/
abbrev StandardComplexKernelProgramAlternating : Prop :=
  ∀ (choices : StandardComplexKernelChoices) (n : ℕ) (input : Bool × (NonunitIndex n × Bool) → ℝ),
    insertNonunit n (standardComplexArray ((standardComplexKernelProgram choices n).run input)) =
      alternating (fun _ => (-1 : ℂ)) (1 / 2) n
        (standardComplexKernelOperand n input false) (standardComplexKernelOperand n input true)

/-- The exact two small complex-kernel bases, including full storage. -/
abbrev StandardComplexKernelSmallCounts : Prop := ∀ choices : StandardComplexKernelChoices,
  (standardComplexKernelProgram choices 2).variableProducts = 18 ∧
  (standardComplexKernelProgram choices 2).additions = 24 ∧
  (standardComplexKernelProgram choices 2).fineFixedScalarProducts = 0 ∧
  (standardComplexKernelProgram choices 2).fineCost = 42 ∧
  (standardComplexKernelProgram choices 2).auxiliaryStorage = 95 ∧
  (standardComplexKernelProgram choices 3).variableProducts = 72 ∧
  (standardComplexKernelProgram choices 3).additions = 156 ∧
  (standardComplexKernelProgram choices 3).fineFixedScalarProducts = 15 ∧
  (standardComplexKernelProgram choices 3).fineCost = 243 ∧
  (standardComplexKernelProgram choices 3).auxiliaryStorage = 404

/-- Proposition 4.2's complex recurrences now hold for the
complete expanded actual recursive programs, for every `k≥3`. -/
abbrev StandardComplexKernelRecurrences : Prop :=
  ∀ (choices : StandardComplexKernelChoices) (k : ℕ), 3 ≤ k →
    (standardComplexKernelProgram choices (k + 1)).variableProducts =
      2 * (standardComplexKernelProgram choices k).variableProducts + 18 * (2 ^ k - 1) ∧
    (standardComplexKernelProgram choices (k + 1)).additions =
      2 * (standardComplexKernelProgram choices k).additions + 38 * (2 ^ k - 1) + 2 ∧
    (standardComplexKernelProgram choices (k + 1)).fineFixedScalarProducts =
      2 * (standardComplexKernelProgram choices k).fineFixedScalarProducts + 4 * (2 ^ k - 1) ∧
    (standardComplexKernelProgram choices (k + 1)).fineCost =
      2 * (standardComplexKernelProgram choices k).fineCost + 60 * (2 ^ k - 1) + 2

/-- Full auxiliary real coefficient storage is linear in `2^k`,
including all local pools, saved outputs and the reused child frame. -/
abbrev StandardComplexKernelStorage : Prop := ∀ (choices : StandardComplexKernelChoices) (k : ℕ),
  (standardComplexKernelProgram choices k).auxiliaryStorage ≤ 108 * 2 ^ k

end Statements
end MachineProofs.CayleyDickson

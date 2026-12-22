module

public import specs.«2609.11588».PackedOneRoot

/-!
# The branching base-ring routine `AltR_n`

Source: `sources/2609.11588/main.tex`, Algorithm `alg:multiplication`
(the routine `AltR_n` with its three branches), Corollary
`cor:one-call` and the paragraph following it, Proposition
`prop:correctness`, the paragraph "The `R`-valued calls" in the proof
of Theorem `thm:arithmetic`, and the proof of Proposition
`prop:workspace`.

For operands with coefficients in `R`, a call to `AltR_k` with `k ≥ 3`
evaluates `B_k` over `R` and then takes one of three branches: the
one-call root of Corollary `cor:one-call` when its maps `π₀,π₁` are
given; two calls to `AltR_{k-1}` on `u ± ρ_k s`, `v ± ρ_k t` over `R`
when `ρ_k ∈ R`; and otherwise two calls to the kernel `AltC_{k-1}`
over `S` followed by `π`. A branch choice is fixed for every level
together with the other data, before the level `n` of a product.

The first part states the algorithm on coordinate values and
Proposition `prop:correctness` for it. The second part builds the
actual arithmetic program. Its base-ring branch is the verified sharp
root step over the dimension-one coefficient model of `R` over
itself, with `π` the identity and the recursive base-ring program as
its child. The other two branches are the verified one-call and
two-call root nodes over `S`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The branch taken by a call to `AltR_k`, `k ≥ 3`, in Algorithm
`alg:multiplication`. `oneCall π₀ π₁` is the one-call root of
Corollary `cor:one-call` with its two maps; `baseRing r` is the
branch for `ρ_k ∈ R`, where `r ∈ R` is the element equal to `ρ_k`;
`twoCall` is the remaining branch with two calls to `AltC_{k-1}`. -/
inductive RootBranch (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] where
  | oneCall (projectionZero projectionOne : S →ₗ[R] R)
  | baseRing (root : R)
  | twoCall

/-- The source condition of each branch at a level with root `ρ`:
for the one-call root, the two identities `π₀(r+ρr')=r` and
`π₁(r+ρr')=r'` of Corollary `cor:one-call`; for the branch
`ρ ∈ R`, that the recorded `r ∈ R` maps to `ρ`; none otherwise. -/
def RootBranch.Admissible (ρ : S) : RootBranch R S → Prop
  | .oneCall π₀ π₁ => (∀ r r' : R, π₀ (algebraMap R S r + ρ * algebraMap R S r') = r) ∧
      (∀ r r' : R, π₁ (algebraMap R S r + ρ * algebraMap R S r') = r')
  | .baseRing r => algebraMap R S r = ρ
  | .twoCall => True

/-- A branch for every level `k ≥ 3`, each satisfying its source
condition for the fixed root `ρ_k` of `eq:coefficient-hypothesis`. -/
def AdmissibleRootPolicy (ρ : ℕ → S) (policy : ℕ → RootBranch R S) : Prop :=
  ∀ k : ℕ, 3 ≤ k → (policy k).Admissible (ρ k)

/-- The selection rule of Algorithm `alg:multiplication`: at level
`k`, the one-call root if maps `π₀,π₁` are given (`projections k`), else
the branch for `ρ_k ∈ R` if `ρ_k` lies in `R`, else two calls over
`S`. The element of `R` equal to `ρ_k` is chosen once, as fixed data. -/
noncomputable def sourceRootPolicy (ρ : ℕ → S) (projections : ℕ → Option ((S →ₗ[R] R) × (S →ₗ[R] R))) :
    ℕ → RootBranch R S := fun k => by
  classical
  exact match projections k with
    | some π => .oneCall π.1 π.2
    | none => if h : ∃ r : R, algebraMap R S r = ρ k then .baseRing (Classical.choose h) else .twoCall

/-- Algorithm `alg:multiplication`, the routine `AltR_n` on operands
`x=(u,γ+s)`, `y=(v,δ+t)` with coefficients in `R`. Levels `0,1`
return zero and level `2` returns `B_2(x,y)`. At level `n+3`,
`nonrecursive μ (n+2) x y` is `(𝓕, λ+𝓖)` and the branches are:
one-call, `Z=AltC_{n+2}(u+ρs,v+ρt)` over `S`, returning
`(π₀Z+𝓕, λ+𝓖-π₁Z)`; `ρ_{n+3}=r ∈ R`, two calls to `AltR_{n+2}` on
`u±rs, v±rt` with `D=(Z₊+Z₋)/2`, `H=(Z₊-Z₋)/(2r)`, which is
`recombine` with the inverse `π(ρ_{n+3}⁻¹)` of `r` in `R`; two calls
over `S`, returning `(π((Z₊+Z₋)/2)+𝓕, λ+𝓖-π((Z₊-Z₋)/(2ρ)))`. The
kernel `AltC` over `S` is `recursiveAlternating` with the level-two
base case; `ρinv k` is `ρ_k⁻¹` and `half` is `1/2`. -/
noncomputable def branchRootAlternating (μ : ℕ → R) (half : R) (ρ ρinv : ℕ → S) (π : S →ₗ[R] R)
    (policy : ℕ → RootBranch R S) : (n : ℕ) → Coordinates R n → Coordinates R n → Coordinates R n
  | 0, _, _ => 0
  | 1, _, _ => 0
  | 2, x, y => nonrecursive μ 1 x y
  | n + 3, x, y =>
      match policy (n + 3) with
      | .oneCall π₀ π₁ =>
          let z := recursiveAlternating (fun k => algebraMap R S (μ k)) (algebraMap R S half) ρ ρinv (n + 2)
            (mapCoefficients (algebraMap R S) (n + 2) (left x) +
              ρ (n + 3) • mapCoefficients (algebraMap R S) (n + 2) (imaginaryPart (right x)))
            (mapCoefficients (algebraMap R S) (n + 2) (left y) +
              ρ (n + 3) • mapCoefficients (algebraMap R S) (n + 2) (imaginaryPart (right y)))
          nonrecursive μ (n + 2) x y +
            pair (projectCoefficients π₀ (n + 2) z) (-projectCoefficients π₁ (n + 2) z)
      | .baseRing r =>
          let zPlus := branchRootAlternating μ half ρ ρinv π policy (n + 2)
            (left x + r • imaginaryPart (right x)) (left y + r • imaginaryPart (right y))
          let zMinus := branchRootAlternating μ half ρ ρinv π policy (n + 2)
            (left x + (-r) • imaginaryPart (right x)) (left y + (-r) • imaginaryPart (right y))
          recombine μ half (π (ρinv (n + 3))) (n + 2) x y zPlus zMinus
      | .twoCall =>
          let zPlus := recursiveAlternating (fun k => algebraMap R S (μ k)) (algebraMap R S half) ρ ρinv (n + 2)
            (mapCoefficients (algebraMap R S) (n + 2) (left x) +
              ρ (n + 3) • mapCoefficients (algebraMap R S) (n + 2) (imaginaryPart (right x)))
            (mapCoefficients (algebraMap R S) (n + 2) (left y) +
              ρ (n + 3) • mapCoefficients (algebraMap R S) (n + 2) (imaginaryPart (right y)))
          let zMinus := recursiveAlternating (fun k => algebraMap R S (μ k)) (algebraMap R S half) ρ ρinv (n + 2)
            (mapCoefficients (algebraMap R S) (n + 2) (left x) +
              (-ρ (n + 3)) • mapCoefficients (algebraMap R S) (n + 2) (imaginaryPart (right x)))
            (mapCoefficients (algebraMap R S) (n + 2) (left y) +
              (-ρ (n + 3)) • mapCoefficients (algebraMap R S) (n + 2) (imaginaryPart (right y)))
          nonrecursive μ (n + 2) x y +
            pair (projectCoefficients π (n + 2) (algebraMap R S half • (zPlus + zMinus)))
              (-projectCoefficients π (n + 2) ((algebraMap R S half * ρinv (n + 3)) • (zPlus - zMinus)))

/-- Algorithm `alg:multiplication`, the routine `Mul_n`: with
`α=Re(x)`, `X=Im(x)`, `β=Re(y)`, `Y=Im(y)` and `Z=AltR_n(X,Y)`, return
`(αβ-⟨X,Y⟩_n)+αY+βX+Z`. At `n=0` this is the product in `R`. -/
noncomputable def branchRootMultiply (μ : ℕ → R) (half : R) (ρ ρinv : ℕ → S) (π : S →ₗ[R] R)
    (policy : ℕ → RootBranch R S) (n : ℕ) (x y : Coordinates R n) : Coordinates R n :=
  scalar n (realPart x * realPart y - pairing μ n (imaginaryPart x) (imaginaryPart y)) +
    realPart x • imaginaryPart y + realPart y • imaginaryPart x +
      branchRootAlternating μ half ρ ρinv π policy n (imaginaryPart x) (imaginaryPart y)

/-- The coefficient algebra `S=R` with the single generator
`ζ₁=1`, used for the arithmetic of the branch `ρ_k ∈ R`. -/
def baseRingModel (R : Type u) [CommRing R] : CoefficientModel R R where
  dimension := 1
  dimension_pos := Nat.one_pos
  generator := fun _ => 1
  represent := fun s _ => s
  represent_correct := by
    intro s
    simp [Fintype.linearCombination_apply]

/-- Its unit generator `ζ₁=1`. -/
def baseRingUnit (R : Type u) [CommRing R] : CoefficientUnit (baseRingModel R) where
  index := ⟨0, Nat.one_pos⟩
  generator_eq_one := rfl

/-- Data of the branch `ρ_{n+1}=r ∈ R` at source level `n+1`: the
sharp root step over `baseRingModel R`, whose projection is the
identity of `R`. The coefficient `half * π(ρ_{n+1}⁻¹)` is
`(2ρ_{n+1})⁻¹` in `R`. The child is the given level-`n` base-ring
program, read in the one-coordinate layout of `baseRingModel R`. -/
noncomputable def branchBaseStepData (model : CoefficientModel R S) (data : PackedRootData model)
    (n : ℕ) (pivot : NonunitIndex n) (r : R) (child : PackedRootProgram R n) :
    SharpRootStepData (baseRingModel R) (NonunitIndex n) where
  unit := baseRingUnit R
  projection := LinearMap.id
  projection_one := rfl
  root := r
  half := data.kernel.half
  inverseTwoRoot := data.kernel.half * data.projection (data.kernel.rootInv (n + 1))
  parameter := data.kernel.parameter (n + 1)
  weights := fun i => pairingWeights data.kernel.parameter n i.val
  pivot := pivot
  child := selectProgram child (fun i => (i, (baseRingUnit R).index)) Prod.fst

/-- The complete node of the branch `ρ_{n+1} ∈ R`, in the original
nonunit addresses: `B_{n+1}` over `R`, two executions of the child,
and the recombination with `1/2` and `(2r)⁻¹`. -/
noncomputable def branchBaseNode (model : CoefficientModel R S) (data : PackedRootData model)
    (n : ℕ) (pivot : NonunitIndex n) (r : R) (child : PackedRootProgram R n) : PackedRootProgram R (n + 1) :=
  packedRootRelabel data.kernel.choices n (sharpRootStepProgram (baseRingModel R)
    (branchBaseStepData model data n pivot r child))

/-- The operand `u±rs` (or `v±rt` for `side = true`) passed to one
child execution of that node; `sign = false` is the plus call. -/
noncomputable def branchBaseChildInput (choices : PackedKernelChoices) (n : ℕ) (r : R)
    (input : Bool × NonunitIndex (n + 1) → R) (sign : Bool) : Bool × NonunitIndex n → R :=
  fun j => sharpStepPrepared (baseRingModel R) r
    (pairedInput
      (unitArrayMap (baseRingModel R) (baseRingUnit R) (fun i => packedRootReadInput choices n input (false, i)))
      (unitArrayMap (baseRingModel R) (baseRingUnit R) (fun i => packedRootReadInput choices n input (true, i))))
    sign (j.1, (j.2, (baseRingUnit R).index))

/-- The one-call root data with the maps `π₀,π₁` of one branch,
sharing the kernel data and unit generator of `data`. -/
def branchOneData (model : CoefficientModel R S) (data : PackedRootData model) (π₀ π₁ : S →ₗ[R] R) :
    PackedOneRootData model where
  kernel := data.kernel
  unit := data.unit
  projectionZero := fun _ => π₀
  projectionOne := fun _ => π₁

/-- One call to `AltR_{n+1}`, `n+1 ≥ 3`, with the given branch: the
one-call root node, the base-ring node with the given level-`n`
program as child, or the two-call root node over `S`. -/
noncomputable def branchRootNode (model : CoefficientModel R S) (data : PackedRootData model)
    (branch : RootBranch R S) (n : ℕ) (pivot : NonunitIndex n) (child : PackedRootProgram R n) :
    PackedRootProgram R (n + 1) :=
  match branch with
  | .oneCall π₀ π₁ => packedOneRootNode model (branchOneData model data π₀ π₁) n pivot
  | .baseRing r => branchBaseNode model data n pivot r child
  | .twoCall => packedRootNode model data n pivot

/-- The complete actual program for `AltR_n` of Algorithm
`alg:multiplication` with the level-two base case: zero at levels
`0,1`, `B_2` over `R` at level `2`, and the chosen branch at every
higher level, whose base-ring branch calls this program again. -/
noncomputable def branchRootProgram (model : CoefficientModel R S) (data : PackedRootData model)
    (policy : ℕ → RootBranch R S) : (n : ℕ) → PackedRootProgram R n
  | 0 => packedRootZero 0
  | 1 => packedRootZero 1
  | 2 => packedRootRelabel data.kernel.choices 1
      (packedNonrecursiveProgram data.kernel.parameter 1 (data.kernel.choices.pivot 0))
  | n + 3 => branchRootNode model data (policy (n + 3)) (n + 2) (data.kernel.choices.pivot (n + 1))
      (branchRootProgram model data policy (n + 2))

/-- One storage constant for every level and every branch choice:
it dominates the two-call and one-call root constants and the `70`
coefficients per `2^n` added by a base-ring node. -/
def branchRootStorageConstant (model : CoefficientModel R S) (data : PackedRootData model) : ℕ :=
  packedRootStorageConstant model data + packedKernelStorageConstant model data.kernel +
    13 * model.dimension + 123

namespace Statements

/-- The selection rule of Algorithm `alg:multiplication` satisfies
the branch conditions whenever every given pair `π₀,π₁` satisfies the
identities of Corollary `cor:one-call` at its level. -/
abbrev SourceRootPolicyAdmissible : Prop := ∀ (ρ : ℕ → S)
  (projections : ℕ → Option ((S →ₗ[R] R) × (S →ₗ[R] R))),
  (∀ k : ℕ, 3 ≤ k → ∀ π : (S →ₗ[R] R) × (S →ₗ[R] R), projections k = some π →
    (∀ r r' : R, π.1 (algebraMap R S r + ρ k * algebraMap R S r') = r) ∧
    (∀ r r' : R, π.2 (algebraMap R S r + ρ k * algebraMap R S r') = r')) →
  AdmissibleRootPolicy ρ (sourceRootPolicy ρ projections)

/-- Proposition `prop:correctness` for `AltR_n`: under the
coefficient hypotheses (`1/2`, `ρ_k²=μ_k` and `ρ_kρ_k⁻¹=1` in `S` for
`k ≥ 3`, `π(1)=1`) and admissible branches,
`AltR_n(X,Y)=X ×_n Y` for all `X,Y ∈ V_n` and every `n`. -/
abbrev BranchRootAlternatingCorrect : Prop := ∀ (μ : ℕ → R) (half : R) (ρ ρinv : ℕ → S)
  (π : S →ₗ[R] R) (policy : ℕ → RootBranch R S), half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (μ k)) (algebraMap R S half) ρ ρinv → π 1 = 1 →
  AdmissibleRootPolicy ρ policy →
  ∀ (n : ℕ) (x y : Coordinates R n), IsImaginary x → IsImaginary y →
    branchRootAlternating μ half ρ ρinv π policy n x y = alternating μ half n x y

/-- Proposition `prop:correctness`, last assertion, for this `AltR`:
`Mul_n(x,y)=xy` for all `n ≥ 0` and `x,y ∈ A_n`. -/
abbrev BranchRootMultiplyCorrect : Prop := ∀ (μ : ℕ → R) (half : R) (ρ ρinv : ℕ → S)
  (π : S →ₗ[R] R) (policy : ℕ → RootBranch R S), half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (μ k)) (algebraMap R S half) ρ ρinv → π 1 = 1 →
  AdmissibleRootPolicy ρ policy →
  ∀ (n : ℕ) (x y : Coordinates R n),
    branchRootMultiply μ half ρ ρinv π policy n x y = multiply μ n x y

/-- Decoding in `baseRingModel R` reads the single coordinate. -/
abbrev BaseRingDecode : Prop := ∀ a : Fin (baseRingModel R).dimension → R,
  coefficientDecode (baseRingModel R) a = a (baseRingUnit R).index

/-- The child operands of a base-ring node are `u±rs` and `v±rt`,
each formed from its own original operand. -/
abbrev BranchBaseChildDecode : Prop := ∀ (choices : PackedKernelChoices) (n : ℕ) (r : R)
  (input : Bool × NonunitIndex (n + 1) → R) (sign side : Bool),
  insertNonunit n (fun i => branchBaseChildInput choices n r input sign (side, i)) =
    left (insertNonunit (n + 1) (fun i => input (side, i))) +
      (if sign then -r else r) • imaginaryPart (right (insertNonunit (n + 1) (fun i => input (side, i))))

/-- Execution of a base-ring node is the source recombination of
`B_{n+1}` with the two actual child runs, `D=(Z₊+Z₋)/2` and
`H=(Z₊-Z₋)/(2r)`, where `(2r)⁻¹ = half * π(ρ_{n+1}⁻¹)`. -/
abbrev BranchBaseNodeCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (n : ℕ) (pivot : NonunitIndex n) (r : R) (child : PackedRootProgram R n)
  (input : Bool × NonunitIndex (n + 1) → R),
  insertNonunit (n + 1) ((branchBaseNode model data n pivot r child).run input) =
    recombine data.kernel.parameter data.kernel.half (data.projection (data.kernel.rootInv (n + 1))) n
      (insertNonunit (n + 1) (fun i => input (false, i))) (insertNonunit (n + 1) (fun i => input (true, i)))
      (insertNonunit n (child.run (branchBaseChildInput data.kernel.choices n r input false)))
      (insertNonunit n (child.run (branchBaseChildInput data.kernel.choices n r input true)))

/-- The paragraph "The `R`-valued calls" in the proof of Theorem
`thm:arithmetic`: a base-ring node makes `6(2^n-1)` products outside
its two child executions, and its linear work fits the per-call
bound `eq:root-bound` with the constants `κ_A,κ_E` of `S`. -/
abbrev BranchBaseNodeCounts : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (n : ℕ) (pivot : NonunitIndex n) (r : R) (child : PackedRootProgram R n),
  (branchBaseNode model data n pivot r child).variableProducts = 6 * (2 ^ n - 1) + 2 * child.variableProducts ∧
  (branchBaseNode model data n pivot r child).additions ≤
    arithmeticKappaA model.dimension data.kernel.beta * 2 ^ n + 2 * child.additions ∧
  (branchBaseNode model data n pivot r child).fixedScalarProducts ≤
    arithmeticKappaE model.dimension data.kernel.beta * 2 ^ n + 2 * child.fixedScalarProducts

/-- The frame of a base-ring node, with its single reused child
frame, all saved arrays and both wrappers, adds at most `70·2^n`
coefficients to the storage of its child program. -/
abbrev BranchBaseNodeStorage : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (n : ℕ) (pivot : NonunitIndex n) (r : R) (child : PackedRootProgram R n),
  (branchBaseNode model data n pivot r child).auxiliaryStorage ≤ child.auxiliaryStorage + 70 * 2 ^ n

/-- A base-ring node keeps every product separated in the two
original operands when its child does. -/
abbrev BranchBaseNodeSeparated : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (n : ℕ) (pivot : NonunitIndex n) (r : R) (child : PackedRootProgram R n),
  child.SeparatedProducts → (branchBaseNode model data n pivot r child).SeparatedProducts

/-- Proposition `prop:correctness` for the actual program of
`AltR_n`: with admissible branches its execution on the stored
imaginary operands is `X ×_n Y` at every level. -/
abbrev BranchRootProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (policy : ℕ → RootBranch R S), data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv → AdmissibleRootPolicy data.kernel.root policy →
  ∀ (n : ℕ) (input : Bool × NonunitIndex n → R),
  insertNonunit n ((branchRootProgram model data policy n).run input) =
    alternating data.kernel.parameter data.kernel.half n
      (insertNonunit n (fun i => input (false, i))) (insertNonunit n (fun i => input (true, i)))

/-- Every actual product of the program for `AltR_n` multiplies a
fixed linear form in the first operand by one in the second, for
every branch choice. -/
abbrev BranchRootProgramSeparated : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (policy : ℕ → RootBranch R S) (n : ℕ), (branchRootProgram model data policy n).SeparatedProducts

/-- The product count in the proof of Theorem `thm:arithmetic`: for
every branch choice the evaluation of `AltR_n`, `n ≥ 2`, makes at
most the two-call count, the descendant sum plus the root's
`6(2^(n-1)-1)`. -/
abbrev BranchRootProgramVariableProducts : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (policy : ℕ → RootBranch R S) (n : ℕ), 2 ≤ n →
  ((branchRootProgram model data policy n).variableProducts : ℤ) ≤
    twoRootProductSum data.kernel.beta n + 6 * ((2 : ℤ) ^ (n - 1) - 1)

/-- The `n-1` level budgets of the proof of Theorem `thm:arithmetic`
for the evaluation of `AltR_n` with any branch choices. -/
abbrev BranchRootProgramLinearBounds : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (policy : ℕ → RootBranch R S) (n : ℕ), 2 ≤ n →
  (branchRootProgram model data policy n).additions ≤
    (n - 1) * arithmeticKappaA model.dimension data.kernel.beta * 2 ^ (n - 1) ∧
  (branchRootProgram model data policy n).fixedScalarProducts ≤
    (n - 1) * arithmeticKappaE model.dimension data.kernel.beta * 2 ^ (n - 1)

/-- Proposition `prop:workspace` for the evaluation of `AltR_n`: its
complete storage is linear in `2^n`, with one constant for all
levels and all branch choices. -/
abbrev BranchRootProgramStorage : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (policy : ℕ → RootBranch R S) (n : ℕ),
  (branchRootProgram model data policy n).auxiliaryStorage ≤ branchRootStorageConstant model data * 2 ^ n

end Statements
end MachineProofs.CayleyDickson

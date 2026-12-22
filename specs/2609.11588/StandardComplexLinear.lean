module

public import specs.«2609.11588».StandardBFusion
public import specs.«2609.11588».SharpRecombination

/-!
# Literal real linear stages at a standard complex node

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 4.2,
the transformed-input, recursive sum/difference, vector-recombination
and halving rows. Multiplication by `i` is implemented directly
by reading the other component with the appropriate sign.

The operand rows use one real addition or subtraction each.
The reconstruction executes the recursive sums/differences,
their halvings, and the final vector additions. The scalar `λ`
is copied into its output without an addition. Every retained
real register and the stored coefficient `1/2` is explicit.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe v
variable {κ : Type v}

/-- Side, recursive sign (`0` plus, `1` minus), vector index,
and real/imaginary part of a prepared recursive operand. -/
abbrev StandardComplexOperandOutput (κ : Type v) := Bool × (Fin 2 × (κ × Bool))

/-- Source `u±is` and `v±it`, each represented by two real
rows. The row formulas use only original input coefficients. -/
def standardComplexOperandRows (o : StandardComplexOperandOutput κ) :
    InputOperation (StandardBComplexInput κ) (Fin 0) :=
  let u := (o.1, (.inl o.2.2.1, o.2.2.2))
  let s := (o.1, (.inr (.inr o.2.2.1), !o.2.2.2))
  if finTwoEquiv o.2.1 = o.2.2.2 then .subtract u s else .add u s

/-- Actual preparation of both signs on both operands, with
an empty fixed pool and no hidden fixed multiplications. -/
noncomputable def standardComplexOperandProgram [Fintype κ] :
    Program ℝ (StandardBComplexInput κ) (StandardComplexOperandOutput κ) :=
  tabulateProgram 0 Fin.elim0 standardComplexOperandRows

/-- One operand's fixed linear transformation to both signs. -/
def standardComplexOperandMap : (SharpBIndex κ × Bool → ℝ) →ₗ[ℝ] (Fin 2 × (κ × Bool) → ℝ) :=
  LinearMap.pi (fun o : Fin 2 × (κ × Bool) =>
    if finTwoEquiv o.1 = o.2.2 then
      (LinearMap.proj (.inl o.2.1, o.2.2) : (SharpBIndex κ × Bool → ℝ) →ₗ[ℝ] ℝ) -
        LinearMap.proj (.inr (.inr o.2.1), !o.2.2)
    else (LinearMap.proj (.inl o.2.1, o.2.2) : (SharpBIndex κ × Bool → ℝ) →ₗ[ℝ] ℝ) +
      LinearMap.proj (.inr (.inr o.2.1), !o.2.2))

/-- Real nonrecursive outputs and the two saved real child
arrays, in the exact output order used by program composition. -/
abbrev StandardComplexRecombinationInput (κ : Type v) :=
  (SharpBIndex κ × Bool) ⊕ (Fin 2 × (κ × Bool))

/-- Recursive sums/differences, their halves, and final outputs.
In the first two arrays, `false` is sum and `true` difference. -/
abbrev StandardComplexRecombinationRegisters (κ : Type v) :=
  (Bool × (κ × Bool)) ⊕ ((Bool × (κ × Bool)) ⊕ (SharpBIndex κ × Bool))

/-- Register equality is fixed combinatorial data, independent
of the variable real coefficients supplied to execution. -/
noncomputable instance : DecidableEq (StandardComplexRecombinationRegisters κ) := Classical.decEq _

/-- Dependency order for the three source reconstruction stages. -/
def standardComplexRecombinationLevel : StandardComplexRecombinationRegisters κ → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- The only stored fixed coefficient is the source real half. -/
noncomputable def standardComplexRecombinationConstants : Fin 1 → ℝ := fun _ => 1 / 2

/-- Literal source assignments. For the second vector,
`G-(2i)⁻¹(Z₊-Z₋)` has real part `G_re-diffHalf_im`
and imaginary part `G_im+diffHalf_re`. The scalar is copied. -/
def standardComplexRecombinationRows : StandardComplexRecombinationRegisters κ →
    InputOperation ((StandardComplexRecombinationInput κ) ⊕ StandardComplexRecombinationRegisters κ) (Fin 1)
  | .inl (difference, i) => if difference then
      .subtract (.inl (.inr (0, i))) (.inl (.inr (1, i)))
      else .add (.inl (.inr (0, i))) (.inl (.inr (1, i)))
  | .inr (.inl i) => .scale 0 (.inr (.inl i))
  | .inr (.inr (.inl i, part)) =>
      .add (.inl (.inl (.inl i, part))) (.inr (.inr (.inl (false, (i, part)))))
  | .inr (.inr (.inr (.inl _), part)) => .copy (.inl (.inl (.inr (.inl ()), part)))
  | .inr (.inr (.inr (.inr i), part)) => if part then
      .add (.inl (.inl (.inr (.inr i), true))) (.inr (.inr (.inl (true, (i, false)))))
      else .subtract (.inl (.inl (.inr (.inr i), false))) (.inr (.inr (.inl (true, (i, true)))))

/-- All actual reconstruction instructions, in dependency order. -/
noncomputable def standardComplexRecombinationCode [Fintype κ] :
    Schedule (StandardComplexRecombinationInput κ) (StandardComplexRecombinationRegisters κ) (Fin 1) :=
  stagedArray standardComplexRecombinationLevel standardComplexRecombinationRows 3

/-- The recursive sum or difference prescribed in the source. -/
def standardComplexPairValue (input : StandardComplexRecombinationInput κ → ℝ) (o : Bool × (κ × Bool)) : ℝ :=
  if o.1 then input (.inr (0, o.2)) - input (.inr (1, o.2))
  else input (.inr (0, o.2)) + input (.inr (1, o.2))

/-- Exact real output of the source vector recombination. -/
noncomputable def standardComplexRecombinationValue (input : StandardComplexRecombinationInput κ → ℝ) :
    SharpBIndex κ × Bool → ℝ
  | (.inl i, part) => input (.inl (.inl i, part)) + (1 / 2) * standardComplexPairValue input (false, (i, part))
  | (.inr (.inl _), part) => input (.inl (.inr (.inl ()), part))
  | (.inr (.inr i), part) => if part then
      input (.inl (.inr (.inr i), true)) + (1 / 2) * standardComplexPairValue input (true, (i, false))
      else input (.inl (.inr (.inr i), false)) - (1 / 2) * standardComplexPairValue input (true, (i, true))

/-- Expected values for every retained reconstruction register. -/
noncomputable def standardComplexRecombinationModel (input : StandardComplexRecombinationInput κ → ℝ) :
    StandardComplexRecombinationRegisters κ → ℝ
  | .inl o => standardComplexPairValue input o
  | .inr (.inl o) => (1 / 2) * standardComplexPairValue input o
  | .inr (.inr o) => standardComplexRecombinationValue input o

/-- Decode the saved real arrays into the source nonrecursive
and recursive complex coordinates for algebraic comparison. -/
def standardComplexRecombinationDecoded (input : StandardComplexRecombinationInput κ → ℝ) :
    SharpBIndex κ ⊕ (Bool × κ) → ℂ
  | .inl o => ⟨input (.inl (o, false)), input (.inl (o, true))⟩
  | .inr (sign, i) => ⟨input (.inr (finTwoEquiv.symm sign, (i, false))),
      input (.inr (finTwoEquiv.symm sign, (i, true)))⟩

/-- Complete actual compiled reconstruction, with all `12m+2`
retained registers and its stored half included in storage. -/
noncomputable def standardComplexRecombinationProgram [Fintype κ] :
    Program ℝ (StandardComplexRecombinationInput κ) (SharpBIndex κ × Bool) :=
  assembleProgram (Fintype.equivFin (StandardComplexRecombinationRegisters κ)) (Equiv.refl (Fin 1))
    standardComplexRecombinationConstants standardComplexRecombinationCode (fun o => .inr (.inr (.inr o)))

namespace Statements

/-- The actual operand program is a separate fixed linear map
on each original operand; this certifies recursive separation. -/
abbrev StandardComplexOperandCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  (standardComplexOperandProgram (κ := κ)).Computes (fun input => pairedInput
    (standardComplexOperandMap (fun i => input (false, i)))
    (standardComplexOperandMap (fun i => input (true, i))))

/-- Its actual two real output coefficients decode to `u±is`
and `v±it`, with exactly the source's sign labeling. -/
abbrev StandardComplexOperandDecode [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (input : StandardBComplexInput κ → ℝ) (side : Bool) (sign : Fin 2) i,
    (⟨standardComplexOperandProgram.run input (side, (sign, (i, false))),
      standardComplexOperandProgram.run input (side, (sign, (i, true)))⟩ : ℂ) =
      if finTwoEquiv sign then standardBComplexOperand input side (.inl i) -
        Complex.I * standardBComplexOperand input side (.inr (.inr i))
      else standardBComplexOperand input side (.inl i) +
        Complex.I * standardBComplexOperand input side (.inr (.inr i))

/-- The actual transformed inputs cost precisely `8m` real
additions, no products, and no auxiliary coefficients. -/
abbrev StandardComplexOperandCounts [Fintype κ] : Prop :=
  (standardComplexOperandProgram (κ := κ)).variableProducts = 0 ∧
  (standardComplexOperandProgram (κ := κ)).additions = 8 * Fintype.card κ ∧
  (standardComplexOperandProgram (κ := κ)).fineFixedScalarProducts = 0 ∧
  (standardComplexOperandProgram (κ := κ)).fineCost = 8 * Fintype.card κ ∧
  (standardComplexOperandProgram (κ := κ)).auxiliaryStorage = 0

/-- All reconstruction levels are executed. -/
abbrev StandardComplexRecombinationLevels : Prop :=
  ∀ r : StandardComplexRecombinationRegisters κ, standardComplexRecombinationLevel r < 3

/-- Every writable read is from a strictly earlier source stage. -/
abbrev StandardComplexRecombinationEarlierReads : Prop :=
  ArrayEarlierReads (ι := StandardComplexRecombinationInput κ)
    standardComplexRecombinationLevel standardComplexRecombinationRows

/-- The literal source assignments compute their declared values. -/
abbrev StandardComplexRecombinationRowModels : Prop :=
  ∀ (input : StandardComplexRecombinationInput κ → ℝ) r,
    (standardComplexRecombinationRows r).eval standardComplexRecombinationConstants
      (Sum.elim input (standardComplexRecombinationModel input)) = standardComplexRecombinationModel input r

/-- Actual schedule correctness from arbitrary old writable values. -/
abbrev StandardComplexRecombinationScheduleCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (input : StandardComplexRecombinationInput κ → ℝ)
    (state : StandardComplexRecombinationInput κ ⊕ StandardComplexRecombinationRegisters κ → ℝ),
    (∀ a, state (.inl a) = input a) → ∀ r,
      Schedule.execute standardComplexRecombinationConstants standardComplexRecombinationCode state (.inr r) =
        standardComplexRecombinationModel input r

/-- The actual compiled output is the specified real recombination. -/
abbrev StandardComplexRecombinationCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  (standardComplexRecombinationProgram (κ := κ)).Computes standardComplexRecombinationValue

/-- The emitted real rows decode to the source formula
`(F,λ,G)+(half(Z₊+Z₋),0,-(2i)⁻¹(Z₊-Z₋))`. -/
abbrev StandardComplexRecombinationDecode : Prop :=
  ∀ (input : StandardComplexRecombinationInput κ → ℝ) i,
    (⟨standardComplexRecombinationValue input (i, false),
      standardComplexRecombinationValue input (i, true)⟩ : ℂ) =
      sharpRecombinationValue (1 / 2) (-(Complex.I / 2)) (standardComplexRecombinationDecoded input) i

/-- The source inverse coefficient really is `-(i/2)`. -/
abbrev StandardComplexInverseTwoRoot : Prop := (2 * Complex.I) * (-(Complex.I / 2)) = 1

/-- Exact local counts `(0,8m,4m)` and complete linear storage.
In particular only the `4m` real halvings have charged fixed cost. -/
abbrev StandardComplexRecombinationCounts [Fintype κ] : Prop :=
  (standardComplexRecombinationProgram (κ := κ)).variableProducts = 0 ∧
  (standardComplexRecombinationProgram (κ := κ)).additions = 8 * Fintype.card κ ∧
  (standardComplexRecombinationProgram (κ := κ)).fineFixedScalarProducts = 4 * Fintype.card κ ∧
  (standardComplexRecombinationProgram (κ := κ)).fineCost = 12 * Fintype.card κ ∧
  (standardComplexRecombinationProgram (κ := κ)).auxiliaryStorage = 12 * Fintype.card κ + 3

end Statements
end MachineProofs.CayleyDickson

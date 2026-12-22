module

public import specs.«2609.11588».OctonionCross
public import specs.Arithmetic.StagedArrays

/-!
# The actual 32-addition, 15-halving octonion reconstruction

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 3.1,
equation (3.4) and the following optimized `h` reconstruction.
The six complex intermediates are `Θ,U,d₁,d₂,e₁,e₂`. The
coefficients of `Θ/2` are retained for `h`; `Γ₁,Γ₂` are read
through their three real cross-product values, without separately
reconstructing those complex coordinates.

Every named real register below has one actual assignment.
Its natural level is the source stage at which that assignment
runs. The proved dependency-order compiler emits all 47 rows.
The sole fixed coefficient in the shared pool is `1/2`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic

/-- Actual output coordinates `(x₁,x₂,x₃,h,y₁,y₂,y₃)`, each
stored as a real (`false`) and imaginary (`true`) coefficient. -/
abbrev OctonionRealOutput := Fin 7 × Bool

/-- Frames for the six complex intermediates (12), half of
`Θ,U` (4), four prehalved complex outputs (8), three half-products
for `h` (3), `e,f` (2), two partial sums in each part of `h` (4),
and all final real output coefficients (14): 47 registers. -/
abbrev OctonionReconstructionRegisters := (Fin 6 × Bool) ⊕ ((Fin 2 × Bool) ⊕
  ((Fin 4 × Bool) ⊕ (Fin 3 ⊕ (Bool ⊕ ((Bool × Fin 2) ⊕ OctonionRealOutput)))))

/-- Fixed equality decision for the actual named reconstruction frame. -/
noncomputable instance : DecidableEq OctonionReconstructionRegisters := Classical.decEq _

/-- Register for one coefficient of `Θ,U,d₁,d₂,e₁,e₂`. -/
def octonionMidRegister (j : Fin 6) (part : Bool) : OctonionReconstructionRegisters := .inl (j, part)

/-- Register for one retained coefficient of `Θ/2,U/2`. -/
def octonionHalfRegister (j : Fin 2) (part : Bool) : OctonionReconstructionRegisters := .inr (.inl (j, part))

/-- Register for one prehalved coefficient of `x₂,y₂,x₃,y₃`. -/
def octonionPrescaleRegister (j : Fin 4) (part : Bool) : OctonionReconstructionRegisters := .inr (.inr (.inl (j, part)))

/-- Registers `η₂/2,p₂/2,ω₂/2` in that order. -/
def octonionGammaHalfRegister (j : Fin 3) : OctonionReconstructionRegisters := .inr (.inr (.inr (.inl j)))

/-- Registers `e=p₁+η₂/2`, `f=η₁-p₂/2`, selected by `false,true`. -/
def octonionEFRegister (part : Bool) : OctonionReconstructionRegisters := .inr (.inr (.inr (.inr (.inl part))))

/-- Two successive partial sums for each real/imaginary part of `h`. -/
def octonionHTemporaryRegister (part : Bool) (step : Fin 2) : OctonionReconstructionRegisters :=
  .inr (.inr (.inr (.inr (.inr (.inl (part, step))))))

/-- Register for one final coefficient in the seven source coordinates. -/
def octonionOutputRegister (j : Fin 7) (part : Bool) : OctonionReconstructionRegisters :=
  .inr (.inr (.inr (.inr (.inr (.inr (j, part))))))

/-- Literal input address of a retained complex cross coordinate. -/
def octonionRetainedRead (j : Fin 10) (part : Bool) :
    OctonionCrossOutput ⊕ OctonionReconstructionRegisters := .inl (.inr (j, part))

/-- Literal input address of the raw `p_j,η_j,ω_j` values for
`Γ₁,Γ₂`. The mode indices `0,1,2` select `p,η,ω`. -/
def octonionGammaRead (j : Fin 2) (mode : Fin 3) :
    OctonionCrossOutput ⊕ OctonionReconstructionRegisters := .inl (.inl (j, mode))

/-- The sole shared reconstruction coefficient is a real half. -/
noncomputable def octonionReconstructionConstants : Fin 1 → ℝ := fun _ => 1 / 2

/-- Twelve real rows for the six complex intermediate quantities. -/
def octonionMidRows (key : Fin 6 × Bool) :
    InputOperation (OctonionCrossOutput ⊕ OctonionReconstructionRegisters) (Fin 1) :=
  let k := fun j => octonionRetainedRead j key.2
  ![.add (k 4) (k 7), .subtract (k 4) (k 7), .add (k 2) (k 5),
    .add (k 3) (k 8), .subtract (k 6) (k 3), .add (k 2) (k 9)] key.1

/-- Eight real additions for the four prehalved outputs.
Multiplication by `ι` is implemented by exchanging coefficients
and reversing the required subtraction. -/
def octonionPrescaleRows (key : Fin 4 × Bool) :
    InputOperation (OctonionCrossOutput ⊕ OctonionReconstructionRegisters) (Fin 1) :=
  let m := fun j part => (.inr (octonionMidRegister j part) : OctonionCrossOutput ⊕ OctonionReconstructionRegisters)
  if key.2 then
    ![.add (m 2 true) (m 3 true), .subtract (m 2 false) (m 3 false),
      .add (m 4 true) (m 5 true), .subtract (m 4 false) (m 5 false)] key.1
  else
    ![.add (m 2 false) (m 3 false), .subtract (m 3 true) (m 2 true),
      .add (m 4 false) (m 5 false), .subtract (m 5 true) (m 4 true)] key.1

/-- Actual output rows for (3.4). Their `h` rows use the
retained partial sums and coefficients of `Θ/2`. -/
def octonionOutputRows (key : OctonionRealOutput) :
    InputOperation (OctonionCrossOutput ⊕ OctonionReconstructionRegisters) (Fin 1) :=
  let k := octonionRetainedRead
  let h := fun j part => (.inr (octonionHalfRegister j part) : OctonionCrossOutput ⊕ OctonionReconstructionRegisters)
  let p := fun j part => (.inr (octonionPrescaleRegister j part) : OctonionCrossOutput ⊕ OctonionReconstructionRegisters)
  let t := fun part => (.inr (octonionHTemporaryRegister part 1) : OctonionCrossOutput ⊕ OctonionReconstructionRegisters)
  if key.2 then
    ![.subtract (h 0 true) (k 0 false), .scale 0 (p 0 true), .scale 0 (p 2 true),
      .subtract (t true) (h 0 false), .subtract (h 1 false) (k 1 false),
      .scale 0 (p 1 true), .scale 0 (p 3 true)] key.1
  else
    ![.add (h 0 false) (k 0 true), .scale 0 (p 0 false), .scale 0 (p 2 false),
      .add (t false) (h 0 true), .subtract (k 1 true) (h 1 true),
      .scale 0 (p 1 false), .scale 0 (p 3 false)] key.1

/-- The source stage at which each actual writable row runs.
The `h` output waits until level eight; the other outputs run
at level three. -/
def octonionReconstructionLevel : OctonionReconstructionRegisters → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 4
  | .inr (.inr (.inr (.inr (.inl _)))) => 5
  | .inr (.inr (.inr (.inr (.inr (.inl (_, step)))))) => if step = 0 then 6 else 7
  | .inr (.inr (.inr (.inr (.inr (.inr (j, _)))))) => if j = 3 then 8 else 3

/-- One literal assignment per named register. This includes
the three halvings and eight additions in the optimized `h`
formula, while reusing the earlier `Θ/2`. -/
def octonionReconstructionRows : OctonionReconstructionRegisters →
    InputOperation (OctonionCrossOutput ⊕ OctonionReconstructionRegisters) (Fin 1)
  | .inl k => octonionMidRows k
  | .inr (.inl (j, part)) => .scale 0 (.inr (octonionMidRegister (![0, 1] j) part))
  | .inr (.inr (.inl k)) => octonionPrescaleRows k
  | .inr (.inr (.inr (.inl j))) => .scale 0 (octonionGammaRead 1 (![1, 0, 2] j))
  | .inr (.inr (.inr (.inr (.inl part)))) =>
    if part then .subtract (octonionGammaRead 0 1) (.inr (octonionGammaHalfRegister 1))
    else .add (octonionGammaRead 0 0) (.inr (octonionGammaHalfRegister 0))
  | .inr (.inr (.inr (.inr (.inr (.inl (part, step)))))) =>
    if step = 0 then
      if part then .add (.inr (octonionEFRegister false)) (.inr (octonionEFRegister true))
      else .subtract (.inr (octonionEFRegister true)) (.inr (octonionEFRegister false))
    else
      if part then .subtract (.inr (octonionHTemporaryRegister true 0)) (octonionGammaRead 0 2)
      else .add (.inr (octonionHTemporaryRegister false 0)) (.inr (octonionGammaHalfRegister 2))
  | .inr (.inr (.inr (.inr (.inr (.inr k))))) => octonionOutputRows k

/-- The actual 47-row code, emitted in its dependency order. -/
noncomputable def octonionReconstructionCode :
    Schedule OctonionCrossOutput OctonionReconstructionRegisters (Fin 1) :=
  stagedArray octonionReconstructionLevel octonionReconstructionRows 9

/-- Read the designated final register without additional arithmetic. -/
def octonionReconstructionOutputs (o : OctonionRealOutput) :
    OctonionCrossOutput ⊕ OctonionReconstructionRegisters := .inr (octonionOutputRegister o.1 o.2)

/-- Complete actual real reconstruction program, including its
full frame and one shared real half. -/
noncomputable def octonionReconstructionProgram : Program ℝ OctonionCrossOutput OctonionRealOutput :=
  assembleProgram (Fintype.equivFin OctonionReconstructionRegisters) (Equiv.refl (Fin 1))
    octonionReconstructionConstants octonionReconstructionCode octonionReconstructionOutputs

/-- Source value of each of the six complex intermediate parts. -/
def octonionMidValue (input : OctonionCrossOutput → ℝ) (j : Fin 6) (part : Bool) : ℝ :=
  let k := fun i => input (.inr (i, part))
  ![k 4 + k 7, k 4 - k 7, k 2 + k 5, k 3 + k 8, k 6 - k 3, k 2 + k 9] j

/-- Source retained coefficient of `Θ/2,U/2`. -/
noncomputable def octonionHalfValue (input : OctonionCrossOutput → ℝ) (j : Fin 2) (part : Bool) : ℝ :=
  (1 / 2) * octonionMidValue input (![0, 1] j) part

/-- Source coefficients of the four prehalved complex outputs. -/
def octonionPrescaleValue (input : OctonionCrossOutput → ℝ) (j : Fin 4) (part : Bool) : ℝ :=
  let m := octonionMidValue input
  if part then
    ![m 2 true + m 3 true, m 2 false - m 3 false, m 4 true + m 5 true, m 4 false - m 5 false] j
  else
    ![m 2 false + m 3 false, m 3 true - m 2 true, m 4 false + m 5 false, m 5 true - m 4 true] j

/-- Source halves `η₂/2,p₂/2,ω₂/2`. -/
noncomputable def octonionGammaHalfValue (input : OctonionCrossOutput → ℝ) (j : Fin 3) : ℝ :=
  (1 / 2) * input (.inl (1, ![1, 0, 2] j))

/-- Source `e=p₁+η₂/2`, `f=η₁-p₂/2`. -/
noncomputable def octonionEFValue (input : OctonionCrossOutput → ℝ) (part : Bool) : ℝ :=
  if part then input (.inl (0, 1)) - octonionGammaHalfValue input 1
  else input (.inl (0, 0)) + octonionGammaHalfValue input 0

/-- Source partial sums in the two parts of `h`. -/
noncomputable def octonionHTemporaryValue (input : OctonionCrossOutput → ℝ) (part : Bool) (step : Fin 2) : ℝ :=
  let e := octonionEFValue input false
  let f := octonionEFValue input true
  if step = 0 then if part then e + f else f - e
  else if part then e + f - input (.inl (0, 2)) else f - e + octonionGammaHalfValue input 2

/-- Literal optimized output values from (3.4), including the
two three-addition `h` formulas and retained `Θ/2`. -/
noncomputable def octonionReconstructionValue (input : OctonionCrossOutput → ℝ) (o : OctonionRealOutput) : ℝ :=
  let k := fun i part => input (.inr (i, part))
  let h := octonionHalfValue input
  let p := octonionPrescaleValue input
  if o.2 then
    ![h 0 true - k 0 false, (1 / 2) * p 0 true, (1 / 2) * p 2 true,
      octonionHTemporaryValue input true 1 - h 0 false, h 1 false - k 1 false,
      (1 / 2) * p 1 true, (1 / 2) * p 3 true] o.1
  else
    ![h 0 false + k 0 true, (1 / 2) * p 0 false, (1 / 2) * p 2 false,
      octonionHTemporaryValue input false 1 + h 0 true, k 1 true - h 1 true,
      (1 / 2) * p 1 false, (1 / 2) * p 3 false] o.1

/-- Source model of every actual writable reconstruction register. -/
noncomputable def octonionReconstructionModel (input : OctonionCrossOutput → ℝ) : OctonionReconstructionRegisters → ℝ
  | .inl (j, part) => octonionMidValue input j part
  | .inr (.inl (j, part)) => octonionHalfValue input j part
  | .inr (.inr (.inl (j, part))) => octonionPrescaleValue input j part
  | .inr (.inr (.inr (.inl j))) => octonionGammaHalfValue input j
  | .inr (.inr (.inr (.inr (.inl part)))) => octonionEFValue input part
  | .inr (.inr (.inr (.inr (.inr (.inl (part, step)))))) => octonionHTemporaryValue input part step
  | .inr (.inr (.inr (.inr (.inr (.inr o))))) => octonionReconstructionValue input o

/-- Semantic decoding of one retained complex cross coordinate. -/
def octonionRetainedComplex (input : OctonionCrossOutput → ℝ) (i : Fin 10) : ℂ :=
  ⟨input (.inr (i, false)), input (.inr (i, true))⟩

/-- Semantic complex value of an omitted `Γ` from its retained
raw fusion triple. This is a target formula, not an uncharged
computation in the actual reconstruction program. -/
def octonionGammaComplex (input : OctonionCrossOutput → ℝ) (j : Fin 2) : ℂ :=
  ⟨input (.inl (j, 0)) - input (.inl (j, 1)),
    input (.inl (j, 2)) - input (.inl (j, 0)) - input (.inl (j, 1))⟩

/-- The four source complex cross outputs, reconstructed as
semantic values from the actual 26 real input coefficients. -/
def octonionDecodedCross (input : OctonionCrossOutput → ℝ) : Fin 4 → Fin 3 → ℂ :=
  let k := octonionRetainedComplex input
  ![![k 0, k 1, octonionGammaComplex input 0], ![k 2, k 3, octonionGammaComplex input 1],
    ![k 4, k 5, k 6], ![k 7, k 8, k 9]]

/-- The exact sparse transpose target from (3.2), expressed
using the semantic decoding of the supplied real cross data. -/
noncomputable def octonionReconstructionFormula (input : OctonionCrossOutput → ℝ) : Fin 7 → ℂ :=
  let z := octonionDecodedCross input
  (-Complex.I) • octonionLeafTranspose Complex.I 0 (z 0) +
    (1 / 2 : ℂ) • (octonionLeafTranspose Complex.I 1 (z 1) +
      octonionLeafTranspose Complex.I 2 (z 2) + octonionLeafTranspose Complex.I 3 (z 3))

namespace Statements

/-- All source register levels are among the nine executed stages. -/
abbrev OctonionReconstructionLevels : Prop := ∀ r, octonionReconstructionLevel r < 9

/-- Every actual row reads only original inputs or registers
assigned at strictly earlier source stages. -/
abbrev OctonionReconstructionEarlierReads : Prop :=
  ArrayEarlierReads octonionReconstructionLevel octonionReconstructionRows

/-- Each real row computes exactly its named source model value. -/
abbrev OctonionReconstructionRowModels : Prop := ∀ (input : OctonionCrossOutput → ℝ) r,
  (octonionReconstructionRows r).eval octonionReconstructionConstants
    (Sum.elim input (octonionReconstructionModel input)) = octonionReconstructionModel input r

/-- Actual arbitrary-old-state execution computes all 47
source registers, including the retained half of `Θ`. -/
abbrev OctonionReconstructionScheduleCorrect : Prop := ∀ (input : OctonionCrossOutput → ℝ)
    (state : OctonionCrossOutput ⊕ OctonionReconstructionRegisters → ℝ),
  (∀ a, state (.inl a) = input a) → ∀ r,
    Schedule.execute octonionReconstructionConstants octonionReconstructionCode state (.inr r) =
      octonionReconstructionModel input r

/-- The actual 47 instructions cost exactly `(M,A,E)=(0,32,15)`
under the source fine real convention. -/
abbrev OctonionReconstructionScheduleCounts : Prop :=
  octonionReconstructionCode.variableProducts = 0 ∧ octonionReconstructionCode.additions = 32 ∧
  octonionReconstructionCode.fineFixedScalarProducts octonionReconstructionConstants = 15 ∧
  octonionReconstructionCode.fineCost octonionReconstructionConstants = 47

/-- The complete compiled real reconstruction computes the
specified optimized output values for every supplied cross array. -/
abbrev OctonionReconstructionProgramCorrect : Prop :=
  octonionReconstructionProgram.Computes octonionReconstructionValue

/-- Compiled counts include all 47 named real registers and
the one shared real half, in addition to input/output arrays. -/
abbrev OctonionReconstructionProgramCounts : Prop :=
  octonionReconstructionProgram.variableProducts = 0 ∧ octonionReconstructionProgram.additions = 32 ∧
  octonionReconstructionProgram.fineFixedScalarProducts = 15 ∧ octonionReconstructionProgram.fineCost = 47 ∧
  octonionReconstructionProgram.auxiliaryStorage = 48

/-- The optimized real formulas equal the exact complex
sparse transpose expression on every supplied cross array. -/
abbrev OctonionReconstructionSourceFormula : Prop := ∀ (input : OctonionCrossOutput → ℝ)
    (o : OctonionRealOutput),
  octonionReconstructionValue input o = octonionComponent o.2 (octonionReconstructionFormula input o.1)

/-- Decoding the actual prepared cross outputs gives all four
source complex cross products, including the two omitted `Γ`s. -/
abbrev OctonionDecodedCrossCorrect : Prop := ∀ (input : OctonionRealInput → ℝ) (j : Fin 4),
  octonionDecodedCross (octonionCrossValue (octonionPreparedValue input)) j = cross3
    (octonionLeafMap Complex.I j (octonionOperand input false))
    (octonionLeafMap Complex.I j (octonionOperand input true))

/-- The reconstruction after preparation and cross evaluation
is exactly the original four-cross-product octonion leaf. -/
abbrev OctonionReconstructionLeafCorrect : Prop := ∀ (input : OctonionRealInput → ℝ)
    (o : OctonionRealOutput),
  octonionReconstructionValue (octonionCrossValue (octonionPreparedValue input)) o =
    octonionComponent o.2 (octonionLeaf Complex.I (1 / 2)
      (octonionOperand input false) (octonionOperand input true) o.1)

end Statements
end MachineProofs.CayleyDickson

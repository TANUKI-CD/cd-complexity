module

public import specs.«2609.11588».Octonion
public import specs.Arithmetic.ReadArrays
public import specs.Arithmetic.FineFrames
public import Mathlib.Analysis.Complex.Basic

/-!
# Actual real input preparation for the octonion leaf

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 3.1,
equation (3.1) and its arithmetic-count proof, pp. 6–8. The four
maps use nine complex additions per operand. The fusion sums
of real and imaginary parts share the common coordinate `p`
of `L₁,L₂`, using eleven real sums per operand.

The definitions below emit actual real register instructions.
The two original operands are packed separately. `false` selects
a real coefficient and `true` its imaginary coefficient. The
fixed `-1` pool entry implements the free sign change in `p`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic

/-- One original operand has seven complex coordinates, each
stored as its real and imaginary coefficient. -/
abbrev OctonionRealInput := Bool × (Fin 7 × Bool)

/-- The prepared outputs: the four three-coordinate complex
maps, and eleven shared fusion sums, for each original operand. -/
abbrev OctonionPrepared := Bool × ((Fin 4 × (Fin 3 × Bool)) ⊕ Fin 11)

/-- Writable frames for `p`, the five values `z,b,r,c,s`, the
four values `b+s,r-c,z+ιy₁,z-ιy₁`, and eleven fusion sums.
The four frame sizes are respectively 4,20,16,22 real registers. -/
abbrev OctonionInputRegisters := (Bool × Bool) ⊕
  ((Bool × (Fin 5 × Bool)) ⊕ ((Bool × (Fin 4 × Bool)) ⊕ (Bool × Fin 11)))

/-- One fixed equality decision for the named finite logical
frame, used consistently by its register interpreter. -/
noncomputable instance : DecidableEq OctonionInputRegisters := Classical.decEq _

/-- Original read-only register address. -/
def octonionInputRead (side : Bool) (k : Fin 7) (part : Bool) :
    OctonionRealInput ⊕ OctonionInputRegisters := .inl (side, (k, part))

/-- The actual fixed pool for this preparation, containing `-1`. -/
def octonionInputConstants : Fin 1 → ℝ := fun _ => -1

/-- Rows forming `p=-ιh`, by a copy and a free sign change. -/
def octonionPRows (key : Bool × Bool) : InputOperation (OctonionRealInput ⊕ OctonionInputRegisters) (Fin 1) :=
  if key.2 then .scale 0 (octonionInputRead key.1 3 false)
  else .copy (octonionInputRead key.1 3 true)

/-- The five complex input intermediates `z,b,r,c,s`, each
formed by its two real additions or subtractions. -/
def octonionBaseRows (key : Bool × (Fin 5 × Bool)) :
    InputOperation (OctonionRealInput ⊕ OctonionInputRegisters) (Fin 1) :=
  let a := octonionInputRead key.1
  let p := fun b => (.inr (.inl (key.1, b)) : OctonionRealInput ⊕ OctonionInputRegisters)
  if key.2.2 then
    ![.add (a 0 true) (p true), .add (a 1 true) (a 5 false), .subtract (a 1 true) (a 5 false),
      .add (a 2 true) (a 6 false), .subtract (a 2 true) (a 6 false)] key.2.1
  else
    ![.add (a 0 false) (p false), .subtract (a 1 false) (a 5 true), .add (a 1 false) (a 5 true),
      .subtract (a 2 false) (a 6 true), .add (a 2 false) (a 6 true)] key.2.1

/-- The four remaining complex forms `b+s,r-c,z+ιy₁,z-ιy₁`,
reading the previously computed five-value frame. -/
def octonionTailRows (key : Bool × (Fin 4 × Bool)) :
    InputOperation (OctonionRealInput ⊕ OctonionInputRegisters) (Fin 1) :=
  let a := octonionInputRead key.1
  let v := fun k b => (.inr (.inr (.inl (key.1, (k, b)))) : OctonionRealInput ⊕ OctonionInputRegisters)
  if key.2.2 then
    ![.add (v 1 true) (v 4 true), .subtract (v 2 true) (v 3 true),
      .add (v 0 true) (a 4 false), .subtract (v 0 true) (a 4 false)] key.2.1
  else
    ![.add (v 1 false) (v 4 false), .subtract (v 2 false) (v 3 false),
      .subtract (v 0 false) (a 4 true), .add (v 0 false) (a 4 true)] key.2.1

/-- Read each coefficient of the literal source maps `L₁`–`L₄`
from the computed registers and original operand ports. -/
def octonionLeafRead (side : Bool) (j : Fin 4) (k : Fin 3) (part : Bool) :
    OctonionRealInput ⊕ OctonionInputRegisters :=
  let a := octonionInputRead side
  let p := (.inr (.inl (side, part)) : OctonionRealInput ⊕ OctonionInputRegisters)
  let b := fun h => (.inr (.inr (.inl (side, (h, part)))) : OctonionRealInput ⊕ OctonionInputRegisters)
  let t := fun h => (.inr (.inr (.inr (.inl (side, (h, part))))) : OctonionRealInput ⊕ OctonionInputRegisters)
  ![![a 0 part, a 4 part, p], ![t 0, t 1, p], ![t 2, b 1, b 3], ![t 3, b 2, b 4]] j k

/-- Eleven distinct fusion-sum coordinates. The omitted twelfth
entry is `(L₂,third)`, which is the same `p` as `(L₁,third)`. -/
def octonionSumKey : Fin 11 → Fin 4 × Fin 3 :=
  ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)]

/-- Address of each required fusion sum, explicitly sharing
the common third coordinate of the first two maps. -/
def octonionSumAddress (j : Fin 4) (k : Fin 3) : Fin 11 :=
  ![![0, 1, 2], ![3, 4, 2], ![5, 6, 7], ![8, 9, 10]] j k

/-- One actual addition of real and imaginary input coefficients. -/
def octonionSumRows (key : Bool × Fin 11) :
    InputOperation (OctonionRealInput ⊕ OctonionInputRegisters) (Fin 1) :=
  let jk := octonionSumKey key.2
  .add (octonionLeafRead key.1 jk.1 jk.2 false) (octonionLeafRead key.1 jk.1 jk.2 true)

/-- Actual stage writing the four `p` coefficient registers. -/
noncomputable def octonionPCode : Schedule OctonionRealInput OctonionInputRegisters (Fin 1) :=
  readArray Finset.univ.toList Sum.inl octonionPRows

/-- Actual twenty-real-addition stage for `z,b,r,c,s`. -/
noncomputable def octonionBaseCode : Schedule OctonionRealInput OctonionInputRegisters (Fin 1) :=
  readArray Finset.univ.toList (fun k => .inr (.inl k)) octonionBaseRows

/-- Actual sixteen-real-addition stage for the remaining forms. -/
noncomputable def octonionTailCode : Schedule OctonionRealInput OctonionInputRegisters (Fin 1) :=
  readArray Finset.univ.toList (fun k => .inr (.inr (.inl k))) octonionTailRows

/-- Actual twenty-two-real-addition stage for shared fusion sums. -/
noncomputable def octonionSumCode : Schedule OctonionRealInput OctonionInputRegisters (Fin 1) :=
  readArray Finset.univ.toList (fun k => .inr (.inr (.inr k))) octonionSumRows

/-- The four actual stages in their dependency order. -/
noncomputable def octonionInputCode : Schedule OctonionRealInput OctonionInputRegisters (Fin 1) :=
  octonionPCode ++ octonionBaseCode ++ octonionTailCode ++ octonionSumCode

/-- Copy the requested prepared values from actual final registers. -/
def octonionInputOutputs (o : OctonionPrepared) : OctonionRealInput ⊕ OctonionInputRegisters :=
  match o.2 with
  | .inl (j, k, part) => octonionLeafRead o.1 j k part
  | .inr i => .inr (.inr (.inr (.inr (o.1, i))))

/-- Complete finite-register real program; frame and pool
enumerations merely relabel the explicitly listed instructions. -/
noncomputable def octonionInputProgram : Program ℝ OctonionRealInput OctonionPrepared :=
  assembleProgram (Fintype.equivFin OctonionInputRegisters) (Equiv.refl (Fin 1))
    octonionInputConstants octonionInputCode octonionInputOutputs

/-- Read a real/imaginary component of a source complex value. -/
def octonionComponent (part : Bool) (z : ℂ) : ℝ := if part then z.im else z.re

/-- The source complex operand represented by the original
real input coefficients on its separate operand side. -/
def octonionOperand (input : OctonionRealInput → ℝ) (side : Bool) : Fin 7 → ℂ :=
  fun k => ⟨input (side, (k, false)), input (side, (k, true))⟩

/-- The source values `z,b,r,c,s`, used to check the real rows. -/
def octonionBaseValue (input : OctonionRealInput → ℝ) (side : Bool) : Fin 5 → ℂ :=
  let x := octonionOperand input side
  ![x 0 - Complex.I * x 3, x 1 + Complex.I * x 5, x 1 - Complex.I * x 5,
    x 2 + Complex.I * x 6, x 2 - Complex.I * x 6]

/-- The source remaining four input forms in stage order. -/
def octonionTailValue (input : OctonionRealInput → ℝ) (side : Bool) : Fin 4 → ℂ :=
  let b := octonionBaseValue input side
  let x := octonionOperand input side
  ![b 1 + b 4, b 2 - b 3, b 0 + Complex.I * x 4, b 0 - Complex.I * x 4]

/-- Source value of every named writable preparation register. -/
def octonionInputModel (input : OctonionRealInput → ℝ) : OctonionInputRegisters → ℝ
  | .inl (side, part) => octonionComponent part (-Complex.I * octonionOperand input side 3)
  | .inr (.inl (side, j, part)) => octonionComponent part (octonionBaseValue input side j)
  | .inr (.inr (.inl (side, j, part))) => octonionComponent part (octonionTailValue input side j)
  | .inr (.inr (.inr (side, i))) =>
    let jk := octonionSumKey i
    let z := octonionLeafMap Complex.I jk.1 (octonionOperand input side) jk.2
    z.re + z.im

/-- The source prepared port values: all four linear maps and
their eleven shared real-plus-imaginary sums. -/
def octonionPreparedValue (input : OctonionRealInput → ℝ) (o : OctonionPrepared) : ℝ :=
  match o.2 with
  | .inl (j, k, part) => octonionComponent part (octonionLeafMap Complex.I j (octonionOperand input o.1) k)
  | .inr i =>
    let jk := octonionSumKey i
    let z := octonionLeafMap Complex.I jk.1 (octonionOperand input o.1) jk.2
    z.re + z.im

namespace Statements

/-- The sharing table only identifies the two source coordinates
that are both `p`, and every required map coordinate has a sum. -/
abbrev OctonionSharedSumAddresses : Prop :=
  (∀ (j : Fin 4) (k : Fin 3), octonionSumKey (octonionSumAddress j k) =
    if j = 1 ∧ k = 2 then (0, 2) else (j, k)) ∧
  ∀ x : Fin 7 → ℂ, octonionLeafMap Complex.I 1 x 2 = octonionLeafMap Complex.I 0 x 2

/-- Reads of the four maps from the source register model
give exactly the intended complex coefficient components. -/
abbrev OctonionInputReadModel : Prop := ∀ (input : OctonionRealInput → ℝ)
    (side : Bool) (j : Fin 4) (k : Fin 3) (part : Bool),
  (Sum.elim input (octonionInputModel input)) (octonionLeafRead side j k part) =
    octonionComponent part (octonionLeafMap Complex.I j (octonionOperand input side) k)

/-- All four actual stages read only earlier frames or original
input ports, so the source rows are valid sequential updates. -/
abbrev OctonionInputFrozen : Prop :=
  ArrayReadsFrozen Finset.univ.toList (Sum.inl : Bool × Bool → OctonionInputRegisters) octonionPRows ∧
  ArrayReadsFrozen Finset.univ.toList (fun k => (.inr (.inl k) : OctonionInputRegisters)) octonionBaseRows ∧
  ArrayReadsFrozen Finset.univ.toList (fun k => (.inr (.inr (.inl k)) : OctonionInputRegisters)) octonionTailRows ∧
  ArrayReadsFrozen Finset.univ.toList (fun k => (.inr (.inr (.inr k)) : OctonionInputRegisters)) octonionSumRows

/-- Every emitted row realizes its named source register value
when read from the source register model. -/
abbrev OctonionInputRowModels : Prop := ∀ input : OctonionRealInput → ℝ,
  let model := Sum.elim input (octonionInputModel input)
  (∀ k, (octonionPRows k).eval octonionInputConstants model = model (.inr (.inl k))) ∧
  (∀ k, (octonionBaseRows k).eval octonionInputConstants model = model (.inr (.inr (.inl k)))) ∧
  (∀ k, (octonionTailRows k).eval octonionInputConstants model = model (.inr (.inr (.inr (.inl k))))) ∧
  ∀ k, (octonionSumRows k).eval octonionInputConstants model = model (.inr (.inr (.inr (.inr k))))

/-- Arbitrary-old-state correctness of the whole real preparation:
every named writable register receives its intended source value. -/
abbrev OctonionInputScheduleCorrect : Prop := ∀ (input : OctonionRealInput → ℝ)
    (state : OctonionRealInput ⊕ OctonionInputRegisters → ℝ),
  (∀ a, state (.inl a) = input a) → ∀ r : OctonionInputRegisters,
    Schedule.execute octonionInputConstants octonionInputCode state (.inr r) = octonionInputModel input r

/-- Source input-map cost 36 additions plus 22 shared fusion
sums. The preparation has no variable products or charged fixed
products; its `p` sign changes are free. -/
abbrev OctonionInputScheduleCounts : Prop :=
  octonionBaseCode.additions = 20 ∧ octonionTailCode.additions = 16 ∧ octonionSumCode.additions = 22 ∧
  octonionInputCode.variableProducts = 0 ∧ octonionInputCode.additions = 58 ∧
  octonionInputCode.fineFixedScalarProducts octonionInputConstants = 0 ∧
  octonionInputCode.fineCost octonionInputConstants = 58

/-- The actual compiled preparation computes all the requested
map coefficients and shared sums on every real input. -/
abbrev OctonionInputProgramCorrect : Prop := octonionInputProgram.Computes octonionPreparedValue

/-- Exact actual-program counters and complete auxiliary
storage: all 62 named registers and the one shared `-1`. -/
abbrev OctonionInputProgramCounts : Prop :=
  octonionInputProgram.variableProducts = 0 ∧ octonionInputProgram.additions = 58 ∧
  octonionInputProgram.fineFixedScalarProducts = 0 ∧ octonionInputProgram.fineCost = 58 ∧
  octonionInputProgram.auxiliaryStorage = 63

end Statements
end MachineProofs.CayleyDickson

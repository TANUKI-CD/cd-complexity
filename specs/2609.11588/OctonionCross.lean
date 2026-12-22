module

public import specs.«2609.11588».OctonionInput
public import specs.«2609.11588».OctonionRank

/-!
# Actual real cross-product stage of the octonion leaf

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 3.1,
the four complex cross products evaluated as twelve real cross
products. There are 72 separate real products and 36 cross-product
subtractions. Only ten complex output coordinates are reconstructed,
using 30 more subtractions. The two omitted third coordinates
remain available as their six real fusion values for the final
`h` reconstruction. The 22 shared input sums are charged to the
already executed preparation in `OctonionInput.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic

/-- Output ports retain the three real fusion values of each
omitted `Γ₁,Γ₂`, plus the ten reconstructed complex coordinates. -/
abbrev OctonionCrossOutput := (Fin 2 × Fin 3) ⊕ (Fin 10 × Bool)

/-- Frames: 72 elementary products, 36 real cross coordinates,
20 reconstructed real/imaginary coordinates, and ten temporary
differences `W-Δ`. Every register is an actual real coefficient. -/
abbrev OctonionCrossRegisters := (Fin 4 × (Fin 3 × Fin 6)) ⊕
  ((Fin 4 × (Fin 3 × Fin 3)) ⊕ ((Fin 10 × Bool) ⊕ Fin 10))

/-- Fixed equality decision for the named cross-stage frame. -/
noncomputable instance : DecidableEq OctonionCrossRegisters := Classical.decEq _

/-- Fusion modes are `Δ`, `Ω`, `W`. The last reads the shared
real-plus-imaginary sum prepared at its actual address. -/
def octonionCrossSource (side : Bool) (j : Fin 4) (mode : Fin 3) (k : Fin 3) : OctonionPrepared :=
  (side, ![Sum.inl (j, (k, false)), Sum.inl (j, (k, true)), Sum.inr (octonionSumAddress j k)] mode)

/-- The positive product of each ordinary cross coordinate. -/
def cross3PositiveProduct : Fin 3 → Fin 6 := ![0, 2, 4]

/-- The corresponding subtracted product. -/
def cross3NegativeProduct : Fin 3 → Fin 6 := ![1, 3, 5]

/-- The ten retained complex coordinates `(Ξ₁,Ψ₁,Ξ₂,Ψ₂,
Ξ₃,Ψ₃,Γ₃,Ξ₄,Ψ₄,Γ₄)`, in exactly this order. -/
def octonionKeptKey : Fin 10 → Fin 4 × Fin 3 :=
  ![(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)]

/-- Each elementary product reads one factor from each
original operand's prepared coordinates. -/
def octonionCrossProductRows (key : Fin 4 × (Fin 3 × Fin 6)) :
    InputOperation (OctonionPrepared ⊕ OctonionCrossRegisters) (Fin 0) :=
  .multiply (.inl (octonionCrossSource false key.1 key.2.1 (cross3LeftCoordinate key.2.2)))
    (.inl (octonionCrossSource true key.1 key.2.1 (cross3RightCoordinate key.2.2)))

/-- A real cross coordinate is the difference of its two
computed elementary products. -/
def octonionCrossDifferenceRows (key : Fin 4 × (Fin 3 × Fin 3)) :
    InputOperation (OctonionPrepared ⊕ OctonionCrossRegisters) (Fin 0) :=
  .subtract (.inr (.inl (key.1, (key.2.1, cross3PositiveProduct key.2.2))))
    (.inr (.inl (key.1, (key.2.1, cross3NegativeProduct key.2.2))))

/-- Address of one computed real cross coordinate. -/
def octonionRealCrossRead (j : Fin 4) (mode : Fin 3) (k : Fin 3) :
    OctonionPrepared ⊕ OctonionCrossRegisters := .inr (.inr (.inl (j, (mode, k))))

/-- Reconstruct a retained real part as `Δ-Ω`. -/
def octonionCrossRealRows (i : Fin 10) :
    InputOperation (OctonionPrepared ⊕ OctonionCrossRegisters) (Fin 0) :=
  let jk := octonionKeptKey i
  .subtract (octonionRealCrossRead jk.1 0 jk.2) (octonionRealCrossRead jk.1 1 jk.2)

/-- Retain `W-Δ` before the second imaginary-part subtraction. -/
def octonionCrossTemporaryRows (i : Fin 10) :
    InputOperation (OctonionPrepared ⊕ OctonionCrossRegisters) (Fin 0) :=
  let jk := octonionKeptKey i
  .subtract (octonionRealCrossRead jk.1 2 jk.2) (octonionRealCrossRead jk.1 0 jk.2)

/-- Finish each retained imaginary part as `(W-Δ)-Ω`. -/
def octonionCrossImaginaryRows (i : Fin 10) :
    InputOperation (OctonionPrepared ⊕ OctonionCrossRegisters) (Fin 0) :=
  let jk := octonionKeptKey i
  .subtract (.inr (.inr (.inr (.inr i)))) (octonionRealCrossRead jk.1 1 jk.2)

/-- Actual 72-product instruction stage. -/
noncomputable def octonionCrossProductCode : Schedule OctonionPrepared OctonionCrossRegisters (Fin 0) :=
  readArray Finset.univ.toList Sum.inl octonionCrossProductRows

/-- Actual 36-subtraction real-cross stage. -/
noncomputable def octonionCrossDifferenceCode : Schedule OctonionPrepared OctonionCrossRegisters (Fin 0) :=
  readArray Finset.univ.toList (fun k => .inr (.inl k)) octonionCrossDifferenceRows

/-- Actual ten retained real-part subtractions. -/
noncomputable def octonionCrossRealCode : Schedule OctonionPrepared OctonionCrossRegisters (Fin 0) :=
  readArray Finset.univ.toList (fun k => .inr (.inr (.inl (k, false)))) octonionCrossRealRows

/-- Actual ten temporary imaginary-part subtractions. -/
noncomputable def octonionCrossTemporaryCode : Schedule OctonionPrepared OctonionCrossRegisters (Fin 0) :=
  readArray Finset.univ.toList (fun k => .inr (.inr (.inr k))) octonionCrossTemporaryRows

/-- Actual ten final imaginary-part subtractions. -/
noncomputable def octonionCrossImaginaryCode : Schedule OctonionPrepared OctonionCrossRegisters (Fin 0) :=
  readArray Finset.univ.toList (fun k => .inr (.inr (.inl (k, true)))) octonionCrossImaginaryRows

/-- The complete cross stage in its actual dependency order. -/
noncomputable def octonionCrossCode : Schedule OctonionPrepared OctonionCrossRegisters (Fin 0) :=
  octonionCrossProductCode ++ octonionCrossDifferenceCode ++ octonionCrossRealCode ++
    octonionCrossTemporaryCode ++ octonionCrossImaginaryCode

/-- Selected actual frame outputs; the raw `Γ` values are
copied without reconstructing the two omitted complex coordinates. -/
def octonionCrossOutputs : OctonionCrossOutput → OctonionPrepared ⊕ OctonionCrossRegisters
  | .inl (j, mode) => octonionRealCrossRead (![0, 1] j) mode 2
  | .inr (i, part) => .inr (.inr (.inr (.inl (i, part))))

/-- Complete actual real cross-stage program, with no fixed
coefficients in its pool. -/
noncomputable def octonionCrossProgram : Program ℝ OctonionPrepared OctonionCrossOutput :=
  assembleProgram (Fintype.equivFin OctonionCrossRegisters) (Equiv.refl (Fin 0))
    Fin.elim0 octonionCrossCode octonionCrossOutputs

/-- Real vector actually read for a chosen operand, map and
fusion mode, defined even for arbitrary prepared-port contents. -/
def octonionCrossVector (input : OctonionPrepared → ℝ) (side : Bool) (j : Fin 4) (mode : Fin 3) : Fin 3 → ℝ :=
  fun k => input (octonionCrossSource side j mode k)

/-- The twelve source real cross products `Δ_j,Ω_j,W_j`. -/
def octonionRealCrossValue (input : OctonionPrepared → ℝ) (j : Fin 4) (mode : Fin 3) : Fin 3 → ℝ :=
  cross3 (octonionCrossVector input false j mode) (octonionCrossVector input true j mode)

/-- Source reconstructed retained real or imaginary coefficient. -/
def octonionKeptValue (input : OctonionPrepared → ℝ) (i : Fin 10) (part : Bool) : ℝ :=
  let jk := octonionKeptKey i
  let d := octonionRealCrossValue input jk.1 0 jk.2
  let e := octonionRealCrossValue input jk.1 1 jk.2
  let w := octonionRealCrossValue input jk.1 2 jk.2
  if part then w - d - e else d - e

/-- Source value of every actual cross-stage writable register. -/
def octonionCrossModel (input : OctonionPrepared → ℝ) : OctonionCrossRegisters → ℝ
  | .inl (j, mode, e) =>
    octonionCrossVector input false j mode (cross3LeftCoordinate e) *
      octonionCrossVector input true j mode (cross3RightCoordinate e)
  | .inr (.inl (j, mode, k)) => octonionRealCrossValue input j mode k
  | .inr (.inr (.inl (i, part))) => octonionKeptValue input i part
  | .inr (.inr (.inr i)) =>
    let jk := octonionKeptKey i
    octonionRealCrossValue input jk.1 2 jk.2 - octonionRealCrossValue input jk.1 0 jk.2

/-- Exact requested source outputs, including the retained
raw three-real-cross values for the last reconstruction. -/
def octonionCrossValue (input : OctonionPrepared → ℝ) : OctonionCrossOutput → ℝ
  | .inl (j, mode) => octonionRealCrossValue input (![0, 1] j) mode 2
  | .inr (i, part) => octonionKeptValue input i part

namespace Statements

/-- The three-real-cross complex fusion identity used for all
four maps, stated in literal real and imaginary coefficients. -/
abbrev OctonionCrossFusion : Prop := ∀ (x y : Fin 3 → ℂ) (k : Fin 3),
  (cross3 x y k).re = cross3 (fun i => (x i).re) (fun i => (y i).re) k -
    cross3 (fun i => (x i).im) (fun i => (y i).im) k ∧
  (cross3 x y k).im =
    cross3 (fun i => (x i).re + (x i).im) (fun i => (y i).re + (y i).im) k -
      cross3 (fun i => (x i).re) (fun i => (y i).re) k -
      cross3 (fun i => (x i).im) (fun i => (y i).im) k

/-- Each actual prepared fusion read is the intended real,
imaginary or sum coefficient of its source map coordinate. -/
abbrev OctonionCrossPreparedReads : Prop := ∀ (input : OctonionRealInput → ℝ)
    (side : Bool) (j : Fin 4) (mode k : Fin 3),
  octonionCrossVector (octonionPreparedValue input) side j mode k =
    let z := octonionLeafMap Complex.I j (octonionOperand input side) k
    ![z.re, z.im, z.re + z.im] mode

/-- Every row has its intended source value in the modeled
frame, including all six raw fusion values retained at the output. -/
abbrev OctonionCrossRowModels : Prop := ∀ input : OctonionPrepared → ℝ,
  let m := Sum.elim input (octonionCrossModel input)
  (∀ k, (octonionCrossProductRows k).eval Fin.elim0 m = m (.inr (.inl k))) ∧
  (∀ k, (octonionCrossDifferenceRows k).eval Fin.elim0 m = m (.inr (.inr (.inl k)))) ∧
  (∀ k, (octonionCrossRealRows k).eval Fin.elim0 m = m (.inr (.inr (.inr (.inl (k, false)))))) ∧
  (∀ k, (octonionCrossTemporaryRows k).eval Fin.elim0 m = m (.inr (.inr (.inr (.inr k))))) ∧
  ∀ k, (octonionCrossImaginaryRows k).eval Fin.elim0 m = m (.inr (.inr (.inr (.inl (k, true)))))

/-- Actual-stage read/write disjointness, including the final
imaginary writes in the same frame as the retained real parts. -/
abbrev OctonionCrossFrozen : Prop :=
  ArrayReadsFrozen Finset.univ.toList (Sum.inl : Fin 4 × (Fin 3 × Fin 6) → OctonionCrossRegisters) octonionCrossProductRows ∧
  ArrayReadsFrozen Finset.univ.toList (fun k => (.inr (.inl k) : OctonionCrossRegisters)) octonionCrossDifferenceRows ∧
  ArrayReadsFrozen Finset.univ.toList (fun k => (.inr (.inr (.inl (k, false))) : OctonionCrossRegisters)) octonionCrossRealRows ∧
  ArrayReadsFrozen Finset.univ.toList (fun k => (.inr (.inr (.inr k)) : OctonionCrossRegisters)) octonionCrossTemporaryRows ∧
  ArrayReadsFrozen Finset.univ.toList (fun k => (.inr (.inr (.inl (k, true))) : OctonionCrossRegisters)) octonionCrossImaginaryRows

/-- Actual arbitrary-old-state correctness of the five cross
stages on every named writable real register. -/
abbrev OctonionCrossScheduleCorrect : Prop := ∀ (input : OctonionPrepared → ℝ)
    (state : OctonionPrepared ⊕ OctonionCrossRegisters → ℝ),
  (∀ a, state (.inl a) = input a) → ∀ r : OctonionCrossRegisters,
    Schedule.execute Fin.elim0 octonionCrossCode state (.inr r) = octonionCrossModel input r

/-- Exact executed cross-stage arithmetic. Combined with the
previous 22 sums, its addition count is the source's 88. -/
abbrev OctonionCrossScheduleCounts : Prop :=
  octonionCrossCode.variableProducts = 72 ∧ octonionCrossCode.additions = 66 ∧
  octonionCrossCode.fineFixedScalarProducts (Fin.elim0 : Fin 0 → ℝ) = 0 ∧
  octonionCrossCode.fineCost (Fin.elim0 : Fin 0 → ℝ) = 138

/-- Compiled execution produces the stated raw and reconstructed
values for arbitrary contents of its prepared input ports. -/
abbrev OctonionCrossProgramCorrect : Prop := octonionCrossProgram.Computes octonionCrossValue

/-- The retained complex coefficients equal the four actual
source complex cross products when the preparation is used. -/
abbrev OctonionCrossSourceCorrect : Prop := ∀ (input : OctonionRealInput → ℝ) (i : Fin 10) (part : Bool),
  octonionCrossProgram.run (octonionPreparedValue input) (.inr (i, part)) =
    let jk := octonionKeptKey i
    octonionComponent part (cross3
      (octonionLeafMap Complex.I jk.1 (octonionOperand input false))
      (octonionLeafMap Complex.I jk.1 (octonionOperand input true)) jk.2)

/-- Exact compiled-program arithmetic and all 138 temporary
real coefficients, with an empty shared constant pool. -/
abbrev OctonionCrossProgramCounts : Prop :=
  octonionCrossProgram.variableProducts = 72 ∧ octonionCrossProgram.additions = 66 ∧
  octonionCrossProgram.fineFixedScalarProducts = 0 ∧ octonionCrossProgram.fineCost = 138 ∧
  octonionCrossProgram.auxiliaryStorage = 138

end Statements
end MachineProofs.CayleyDickson

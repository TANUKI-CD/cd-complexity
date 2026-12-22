module

public import specs.Arithmetic.FinePools
public import specs.Arithmetic.StagedArrays

/-!
# Actual linear stages of three-real-product complex fusion

Source: `sources/literature/FastCD2026/paper.pdf`, equation (2.2)
and Proposition 4.1. For each operand, the real and imaginary
arrays are copied directly; only their sum is added. After the
three actual real calls, each complex output uses `Δ-Ω` and
`(W-Δ)-Ω`, for exactly three real subtractions per coordinate.

These stages work over any commutative real-coefficient ring.
The complex interpretation is supplied by the source applications.
There are no dense zero-coefficient additions in either program.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v

/-- Raw real/imaginary parts or their sum for a source fusion
mode `0,1,2`, with each original operand side kept separate. -/
def complexFusionPreparationRows {ι : Type v} (o : Bool × (Fin 3 × ι)) :
    InputOperation (Bool × (ι × Bool)) (Fin 0) :=
  ![.copy (o.1, (o.2.2, false)), .copy (o.1, (o.2.2, true)),
    .add (o.1, (o.2.2, false)) (o.1, (o.2.2, true))] o.2.1

/-- The actual preparation executes only the required sums;
all remaining outputs are free copies of original coefficients. -/
noncomputable def complexFusionPreparationProgram (R : Type u) (ι : Type v) [Fintype ι] :
    Program R (Bool × (ι × Bool)) (Bool × (Fin 3 × ι)) :=
  tabulateProgram 0 Fin.elim0 complexFusionPreparationRows

variable {R : Type u} [CommRing R] {ι : Type v}

/-- Exact prepared source mode values, before the real calls. -/
def complexFusionPreparationValue (input : Bool × (ι × Bool) → R) (o : Bool × (Fin 3 × ι)) : R :=
  ![input (o.1, (o.2.2, false)), input (o.1, (o.2.2, true)),
    input (o.1, (o.2.2, false)) + input (o.1, (o.2.2, true))] o.2.1

/-- The fixed linear forms on one operand used by the actual
preparation, with no variable dependence on the other operand. -/
def complexFusionPreparationMap : ((ι × Bool) → R) →ₗ[R] ((Fin 3 × ι) → R) :=
  LinearMap.pi (fun o : Fin 3 × ι =>
    ![(LinearMap.proj (o.2, false) : ((ι × Bool) → R) →ₗ[R] R),
      (LinearMap.proj (o.2, true) : ((ι × Bool) → R) →ₗ[R] R),
      (LinearMap.proj (o.2, false) : ((ι × Bool) → R) →ₗ[R] R) +
        (LinearMap.proj (o.2, true) : ((ι × Bool) → R) →ₗ[R] R)] o.1)

/-- Output-part registers and the temporary array `W-Δ`. -/
abbrev ComplexFusionReconstructionRegisters (ι : Type v) := (ι × Bool) ⊕ ι

/-- Real outputs and temporary differences run first; the
imaginary outputs then read those completed differences. -/
def complexFusionReconstructionLevel : ComplexFusionReconstructionRegisters ι → ℕ
  | .inl (_, part) => if part then 1 else 0
  | .inr _ => 0

/-- Each reconstruction register has one literal subtraction. -/
def complexFusionReconstructionRows : ComplexFusionReconstructionRegisters ι →
    InputOperation ((Fin 3 × ι) ⊕ ComplexFusionReconstructionRegisters ι) (Fin 0)
  | .inl (i, part) => if part then .subtract (.inr (.inr i)) (.inl (1, i))
      else .subtract (.inl (0, i)) (.inl (1, i))
  | .inr i => .subtract (.inl (2, i)) (.inl (0, i))

/-- Actual code for all three subtractions per output coordinate. -/
noncomputable def complexFusionReconstructionCode [Fintype ι] :
    Schedule (Fin 3 × ι) (ComplexFusionReconstructionRegisters ι) (Fin 0) :=
  stagedArray complexFusionReconstructionLevel complexFusionReconstructionRows 2

/-- The source reconstructed real and imaginary coefficients. -/
def complexFusionReconstructionValue (input : Fin 3 × ι → R) (o : ι × Bool) : R :=
  if o.2 then input (2, o.1) - input (0, o.1) - input (1, o.1)
  else input (0, o.1) - input (1, o.1)

/-- Source values for all output and temporary registers. -/
def complexFusionReconstructionModel (input : Fin 3 × ι → R) : ComplexFusionReconstructionRegisters ι → R
  | .inl o => complexFusionReconstructionValue input o
  | .inr i => input (2, i) - input (0, i)

/-- Actual compiled reconstruction, including all `3q` real
registers and its empty fixed-coefficient pool. -/
noncomputable def complexFusionReconstructionProgram (R : Type u) (ι : Type v) [Fintype ι] :
    Program R (Fin 3 × ι) (ι × Bool) :=
  assembleProgram (Fintype.equivFin (ComplexFusionReconstructionRegisters ι)) (Equiv.refl (Fin 0))
    Fin.elim0 complexFusionReconstructionCode (fun o => .inr (.inl o))

namespace Statements

/-- The actual raw/sum preparation returns its prescribed modes. -/
abbrev ComplexFusionPreparationCorrect [Fintype ι] [DecidableEq ι] : Prop :=
  (complexFusionPreparationProgram R ι).Computes complexFusionPreparationValue

/-- Preparation acts by fixed linear maps separately on the
two original operands, as required by source bilinear fusion. -/
abbrev ComplexFusionPreparationLinear [Fintype ι] [DecidableEq ι] : Prop :=
  (complexFusionPreparationProgram R ι).Computes (fun input => pairedInput
    (complexFusionPreparationMap (fun i => input (false, i)))
    (complexFusionPreparationMap (fun i => input (true, i))))

/-- Exact preparation `(M,A,E)=(0,2q,0)` with no auxiliary
registers or fixed coefficients beyond its designated outputs. -/
abbrev ComplexFusionPreparationCounts [Fintype ι] : Prop :=
  (complexFusionPreparationProgram R ι).variableProducts = 0 ∧
  (complexFusionPreparationProgram R ι).additions = 2 * Fintype.card ι ∧
  (complexFusionPreparationProgram R ι).fineFixedScalarProducts = 0 ∧
  (complexFusionPreparationProgram R ι).fineCost = 2 * Fintype.card ι ∧
  (complexFusionPreparationProgram R ι).auxiliaryStorage = 0

/-- Both reconstruction levels are executed. -/
abbrev ComplexFusionReconstructionLevels : Prop := ∀ r : ComplexFusionReconstructionRegisters ι,
  complexFusionReconstructionLevel r < 2

/-- Its only writable reads are previously computed `W-Δ` values. -/
abbrev ComplexFusionReconstructionEarlierReads : Prop :=
  ArrayEarlierReads (ι := Fin 3 × ι) complexFusionReconstructionLevel complexFusionReconstructionRows

/-- Each of the three actual subtraction rows has the prescribed value. -/
abbrev ComplexFusionReconstructionRowModels : Prop := ∀ (input : Fin 3 × ι → R) r,
  (complexFusionReconstructionRows r).eval (Fin.elim0 : Fin 0 → R)
    (Sum.elim input (complexFusionReconstructionModel input)) = complexFusionReconstructionModel input r

/-- Arbitrary-old-state execution computes both output parts
and every retained temporary difference. -/
abbrev ComplexFusionReconstructionScheduleCorrect [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (input : Fin 3 × ι → R) (state : (Fin 3 × ι) ⊕ ComplexFusionReconstructionRegisters ι → R),
    (∀ a, state (.inl a) = input a) → ∀ r,
    Schedule.execute (Fin.elim0 : Fin 0 → R) complexFusionReconstructionCode state (.inr r) =
      complexFusionReconstructionModel input r

/-- Actual reconstruction outputs equal the source fusion formulas. -/
abbrev ComplexFusionReconstructionCorrect [Fintype ι] [DecidableEq ι] : Prop :=
  (complexFusionReconstructionProgram R ι).Computes complexFusionReconstructionValue

/-- Every output requires exactly three actual subtractions,
with no variable or fixed products and all `3q` registers included. -/
abbrev ComplexFusionReconstructionCounts [Fintype ι] : Prop :=
  (complexFusionReconstructionProgram R ι).variableProducts = 0 ∧
  (complexFusionReconstructionProgram R ι).additions = 3 * Fintype.card ι ∧
  (complexFusionReconstructionProgram R ι).fineFixedScalarProducts = 0 ∧
  (complexFusionReconstructionProgram R ι).fineCost = 3 * Fintype.card ι ∧
  (complexFusionReconstructionProgram R ι).auxiliaryStorage = 3 * Fintype.card ι

end Statements
end MachineProofs.Arithmetic

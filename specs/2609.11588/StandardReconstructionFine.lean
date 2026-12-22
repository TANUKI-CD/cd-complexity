module

public import specs.«2609.11588».SharpMultiplication
public import specs.Arithmetic.FinePools

/-!
# Fine standard scalar-imaginary reconstruction

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 4.2,
the reconstruction paragraph following the real-root count. All
standard pairing weights are one. Thus the actual stored pool of
the existing contraction and reconstruction programs has only free
coefficients. No charged fixed products are added to the actual
alternating child, even when that child contains charged halvings.

The existing programs' exact variable-product and addition counters
give reconstruction overhead `(3m+1,3m,0)` for `m=N-1`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

/-- The actual standard scalar/mixed child's stored pool
contains only zero and unit contraction coefficients. -/
abbrev StandardResidualPoolFree [Fintype κ] [DecidableEq κ] : Prop := ∀ pivot : κ,
  ∀ c, fineScalarCost ((sharpResidualProgram (R := R) pivot (fun _ => 1)).constants c) = 0

/-- The actual scalar/mixed evaluation has no charged fixed
products and fine total `5m+1`, including its contraction call. -/
abbrev StandardResidualFine [Fintype κ] [DecidableEq κ] : Prop := ∀ pivot : κ,
  (sharpResidualProgram (R := R) pivot (fun _ => 1)).fineFixedScalarProducts = 0 ∧
  (sharpResidualProgram (R := R) pivot (fun _ => 1)).fineCost = 5 * Fintype.card κ + 1

/-- The complete standard reconstruction has no charged fixed
products and fine total `6m+1`, including the final `m` additions. -/
abbrev StandardReconstructionFine [Fintype κ] [DecidableEq κ] : Prop := ∀ pivot : κ,
  (sharpScalarImaginaryProgram (R := R) pivot (fun _ => 1)).fineFixedScalarProducts = 0 ∧
  (sharpScalarImaginaryProgram (R := R) pivot (fun _ => 1)).fineCost = 6 * Fintype.card κ + 1

/-- The actual full root-plus-reconstruction program adds
exactly `6m+1` fine operations, and its only charged fixed
products are those actually executed by the supplied root. -/
abbrev StandardMultiplicationFine [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (child : Program R (Bool × κ) κ),
    (sharpMultiplicationProgram pivot (fun _ => 1) child).fineFixedScalarProducts = child.fineFixedScalarProducts ∧
    (sharpMultiplicationProgram pivot (fun _ => 1) child).fineCost = child.fineCost + 6 * Fintype.card κ + 1

end MachineProofs.CayleyDickson.Statements

module

public import specs.Arithmetic.Products
public import specs.Arithmetic.FineFrames
public import specs.Arithmetic.LinearCounts

/-!
# Exact linear and fine counts for selected products

Source: `sources/literature/FastCD2026/paper.pdf`, pp. 15–17,
direct basis multiplication and the Cariow–Cariowa correction
products. Selected original-coordinate products are computed
once and passed to an actual reconstruction program. These
compiler statements preserve its additions and value-aware
fixed-scalar charges, including its initialization and pool.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe u v w z
variable {R : Type u} {ι : Type v} {ο : Type w} {κ : Type z}

/-- The selected-product phase performs no linear arithmetic. -/
abbrev ProductTermsLinearCounts [Fintype κ] : Prop :=
  ∀ (p : Program R κ ο) (left right : κ → ι),
    (productTerms p left right).additions = 0 ∧
    (productTerms p left right).fixedScalarProducts = 0

/-- Placement and reset of the reconstruction retain its
actual separate addition and conservative fixed-product counts. -/
abbrev ProductReconstructionLinearCounts [Fintype ο] : Prop := ∀ p : Program R κ ο,
  (productReconstruction (ι := ι) p).additions = p.additions ∧
  (productReconstruction (ι := ι) p).fixedScalarProducts = p.fixedScalarProducts

/-- The complete compiled selected-product evaluator has
exactly the reconstruction's two linear arithmetic counts. -/
abbrev ProductProgramLinearCounts [CommRing R] [Fintype κ] [Fintype ο] : Prop :=
  ∀ (p : Program R κ ο) (left right : κ → ι),
    (productProgram p left right).additions = p.additions ∧
    (productProgram p left right).fixedScalarProducts = p.fixedScalarProducts

/-- Fine fixed-product charges are exactly the actual child's;
its fine total increases by one per selected original product. -/
abbrev ProductProgramFineCounts [CommRing R] [Fintype κ] [Fintype ο] : Prop :=
  ∀ (p : Program R κ ο) (left right : κ → ι),
    (productProgram p left right).fineFixedScalarProducts = p.fineFixedScalarProducts ∧
    (productProgram p left right).fineCost = Fintype.card κ + p.fineCost

end MachineProofs.Arithmetic.Statements

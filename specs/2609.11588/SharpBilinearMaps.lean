module

public import specs.«2609.11588».SharpNonrecursive
public import specs.«2609.11588».SharpResidual
public import specs.Arithmetic.Bilinear

/-!
# The separate-product rank of the two real local maps

Source: `sources/literature/FastCD2026/paper.pdf`, proof of
Corollary 4.3, the `6m` real products of the nonrecursive map
and the `3N-2=3m+1` scalar/mixed reconstruction products.
The coefficients and pairing weights are arbitrary fixed values.
Both maps are bilinear, and their actual previously specified
programs already certify every separate product prefix. Extraction
therefore supplies literal bilinear decompositions with these counts.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

/-- The source split polynomial `(F,λ,G)` is bilinear for
arbitrary fixed doubling parameter and pairing weights. -/
abbrev SharpBBilinearMap [Fintype κ] : Prop := ∀ (μ : R) (weights : κ → R),
  ∃ f : (SharpBIndex κ → R) →ₗ[R] (SharpBIndex κ → R) →ₗ[R] (SharpBIndex κ → R),
    ∀ x y, f x y = sharpBValue μ weights x y

/-- The source scalar/mixed reconstruction polynomial is
bilinear before the alternating vector is added. -/
abbrev SharpResidualBilinearMap [Fintype κ] : Prop := ∀ weights : κ → R,
  ∃ f : (SharpResidualIndex κ → R) →ₗ[R] (SharpResidualIndex κ → R) →ₗ[R] (SharpResidualIndex κ → R),
    ∀ x y, f x y = sharpResidualValue weights x y

/-- The actual sharp real nonrecursive program gives a
`6m`-term bilinear decomposition over its coefficient ring. -/
abbrev SharpBProductRank [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (_pivot : κ) (μ : R) (weights : κ → R),
    HasBilinearRankAtMost (R := R) (sharpBValue μ weights) (6 * Fintype.card κ)

/-- The actual sharp scalar/mixed program gives exactly the
source's `3m+1`-term bilinear reconstruction contribution. -/
abbrev SharpResidualProductRank [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (_pivot : κ) (weights : κ → R),
    HasBilinearRankAtMost (R := R) (sharpResidualValue weights) (3 * Fintype.card κ + 1)

end MachineProofs.CayleyDickson.Statements

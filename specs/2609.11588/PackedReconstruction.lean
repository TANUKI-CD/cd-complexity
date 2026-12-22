module

public import specs.«2609.11588».SharpScalarImaginary
public import specs.«2609.11588».PackedNonrecursive

/-!
# Sharp reconstruction in the original tower coordinates

Source: `sources/2609.11588/main.tex`, Proposition
`prop:scalar--imaginary`, equation `eq:scalar--imaginary`, and
the reconstruction row of the arithmetic-count proof. The scalar
coordinate is the all-false word, and the other coordinates form
`NonunitIndex n`, of size `2^n-1`.

The correctness theorem supplies the already evaluated alternating
vector through explicit input ports. It proves that the counted
reconstruction program gives actual tower multiplication; it does
not count that supplied vector as free in a full multiplication
algorithm. Its computation remains the optimized root's separate
obligation. The level-one omission of the zero alternating vector
is a separate optimization.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u
variable {R : Type u} [CommRing R]

/-- Source full-coordinate address for the scalar or a nonunit
coordinate of the scalar-imaginary reconstruction. -/
def scalarVectorFullIndex (n : ℕ) : SharpResidualIndex (NonunitIndex n) → (Fin n → Bool) :=
  Sum.elim (fun _ => fun _ => false) (fun i => i.val)

/-- Read the scalar and all nonunit coefficients directly from
the original input. No arithmetic or representation choice is used. -/
def packScalarVector (n : ℕ) : Coordinates R n →ₗ[R] (SharpResidualIndex (NonunitIndex n) → R) :=
  LinearMap.pi (fun o => LinearMap.proj (scalarVectorFullIndex n o))

/-- Restore every full-coordinate address, including the scalar.
Unlike imaginary zero insertion, this is inverse address selection. -/
def unpackScalarVector (n : ℕ) : (SharpResidualIndex (NonunitIndex n) → R) →ₗ[R] Coordinates R n :=
  LinearMap.pi (fun i => if hi : i = (fun _ => false) then LinearMap.proj (.inl ()) else LinearMap.proj (.inr ⟨i, hi⟩))

/-- The actual reconstruction with precisely the source's
nonunit pairing weights, so the scalar term is its true pairing. -/
noncomputable def packedReconstructionProgram (μ : ℕ → R) (n : ℕ) (pivot : NonunitIndex n) :
    Program R (SharpScalarImaginaryInput (NonunitIndex n)) (SharpResidualIndex (NonunitIndex n)) :=
  sharpScalarImaginaryProgram pivot (fun i => pairingWeights μ n i.val)

/-- Inputs supplied by the original operands and by the other
root stage's alternating evaluation. The latter reads only its
nonunit output coordinates, its scalar coordinate being zero. -/
def packedReconstructionInput (μ : ℕ → R) (half : R) (n : ℕ) (x y : Coordinates R n) :
    SharpScalarImaginaryInput (NonunitIndex n) → R :=
  Sum.elim (fun j => (if j.1 then packScalarVector n y else packScalarVector n x) j.2)
    (fun i => alternating μ half n (imaginaryPart x) (imaginaryPart y) i.val)

namespace Statements

/-- Both address maps are inverse on every coordinate array,
including level zero. -/
abbrev ScalarVectorPackingInverse : Prop := ∀ n : ℕ,
  (∀ x : Coordinates R n, unpackScalarVector n (packScalarVector n x) = x) ∧
  (∀ x : SharpResidualIndex (NonunitIndex n) → R, packScalarVector n (unpackScalarVector n x) = x)

/-- The pairing of the imaginary parts is exactly the source's
nonunit weighted contraction; the omitted whole-unit term is zero. -/
abbrev ReconstructionNonunitPairing : Prop := ∀ (μ : ℕ → R) (n : ℕ) (x y : Coordinates R n),
  pairing μ n (imaginaryPart x) (imaginaryPart y) =
    ∑ i : NonunitIndex n, pairingWeights μ n i.val * (x i.val * y i.val)

/-- The split scalar-imaginary value is exactly the source's
full-coordinate reconstruction whenever `z` has scalar coordinate zero. -/
abbrev SharpReconstructionBridge : Prop := ∀ (μ : ℕ → R) (n : ℕ) (x y z : Coordinates R n), realPart z = 0 →
  unpackScalarVector n (sharpScalarImaginaryValue (fun i : NonunitIndex n => pairingWeights μ n i.val)
    (packScalarVector n x) (packScalarVector n y) (fun i => z i.val)) =
    scalar n (realPart x * realPart y - pairing μ n (imaginaryPart x) (imaginaryPart y)) +
      realPart x • imaginaryPart y + realPart y • imaginaryPart x + z

/-- Actual reconstruction program correctness, with the other
root stage's alternating value explicitly supplied. -/
abbrev PackedReconstructionProgramCorrect : Prop := ∀ (μ : ℕ → R) (half : R), half * 2 = 1 →
  ∀ (n : ℕ) (pivot : NonunitIndex n) (x y : Coordinates R n),
    unpackScalarVector n ((packedReconstructionProgram μ n pivot).run (packedReconstructionInput μ half n x y)) =
      multiply μ n x y

/-- The source's reconstruction counts in terms of `N=2^n`,
with the complete initialized child and fixed pool counted in storage. -/
abbrev PackedReconstructionProgramResources : Prop := ∀ (μ : ℕ → R) (n : ℕ) (pivot : NonunitIndex n),
  (packedReconstructionProgram μ n pivot).variableProducts = 3 * 2 ^ n - 2 ∧
  (packedReconstructionProgram μ n pivot).additions = 3 * 2 ^ n - 3 ∧
  (packedReconstructionProgram μ n pivot).fixedScalarProducts = 2 ^ n - 1 ∧
  (packedReconstructionProgram μ n pivot).cost = 7 * (2 ^ n - 1) + 1 ∧
  (packedReconstructionProgram μ n pivot).auxiliaryStorage = 8 * (2 ^ n - 1) + 9

end Statements
end MachineProofs.CayleyDickson

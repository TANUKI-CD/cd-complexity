module

public import specs.LoopAlgebras.Decomposition
public import specs.LoopAlgebras.SignedLoop
public import specs.«2609.11588».Imaginary
public import specs.«2609.11588».PairingSchedule

/-!
# Standard basis signs used in the Cariow correction

Source: `sources/literature/FastCD2026/paper.pdf`, p. 16,
the standard signed-XOR basis rule, its negative nonunit
diagonal, and opposite signs for distinct imaginary factors.
The sign statements concern the integer basis, so they retain
their meaning independently of the characteristic of a later
coefficient ring. The pairing and imaginary-coordinate statements
also hold after extension to any commutative coefficient ring.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

universe u
variable {R : Type u} [CommRing R]

/-- A nonunit standard basis word has negative conjugation sign. -/
abbrev NonunitConjugationSign : Prop := ∀ (n : ℕ) (p : LoopAlgebras.Index n),
  p ≠ LoopAlgebras.indexZero n → LoopAlgebras.conjugationSign p = true

/-- Every nonunit standard basis vector belongs to the source's
imaginary submodule after changing the coefficient ring. -/
abbrev StandardBasisImaginary : Prop := ∀ (n : ℕ) (p : LoopAlgebras.Index n),
  p ≠ LoopAlgebras.indexZero n → IsImaginary (LoopAlgebras.coefficientBasis R n p)

/-- The standard pairing on basis vectors is the Kronecker
delta. This identifies the pairing used in the source's
imaginary-square and anticommutator arguments. -/
abbrev StandardBasisPairing : Prop := ∀ (n : ℕ) (p q : LoopAlgebras.Index n),
  pairing (fun _ => (-1 : R)) n (LoopAlgebras.coefficientBasis R n p)
    (LoopAlgebras.coefficientBasis R n q) = if p = q then 1 else 0

/-- The source identity `σ_n(i,i)=-1` for a nonunit word,
with the negative sign encoded by the Boolean value `true`. -/
abbrev StandardBasisDiagonalSign : Prop := ∀ (n : ℕ) (p : LoopAlgebras.Index n),
  p ≠ LoopAlgebras.indexZero n → LoopAlgebras.twist n p p = true

/-- Distinct nonunit basis elements anticommute: their two
signed-XOR products have opposite integer signs. -/
abbrev StandardBasisOppositeSigns : Prop := ∀ (n : ℕ) (p q : LoopAlgebras.Index n),
  p ≠ LoopAlgebras.indexZero n → q ≠ LoopAlgebras.indexZero n → p ≠ q →
    LoopAlgebras.twist n q p = !(LoopAlgebras.twist n p q)

end MachineProofs.CayleyDickson.Statements

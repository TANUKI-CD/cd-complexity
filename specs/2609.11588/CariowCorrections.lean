module

public import specs.«2609.11588».StandardBasisGeometry
public import specs.«2609.11588».DirectBenchmark

/-!
# Cariow–Cariowa sparse correction identities and sizes

Source: `sources/literature/FastCD2026/paper.pdf`, pp. 16–17,
the sets `I_k`, the corrected convolution, and their cardinalities.
The output sign is `ε_0=-1` and `ε_k=1` otherwise. Thus `I_0`
is the singleton unit word; for nonzero `k`, `I_k` consists of
the negative signed-XOR factors. Translation by `k` exchanges
the two signs outside the exceptional pair `{0,k}`. This is the
source's exact finite pairing argument, including the empty
nonzero correction set in dimension two.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open LoopAlgebras
universe u
variable {R : Type u} [CommRing R]

/-- The source's final freely applied output sign `ε_k`. -/
def cariowOutputSign (n : ℕ) (k : Index n) : R :=
  if k = indexZero n then -1 else 1

/-- The source's negative correction set. At zero output,
the negative final sign reverses precisely the unit term. -/
def cariowCorrectionSet (n : ℕ) (k : Index n) : Finset (Index n) :=
  if k = indexZero n then {indexZero n} else
    Finset.univ.filter (fun i => twist n i (xorIndex i k) = true)

/-- Each actual correction product is indexed by its output
word and a member of that output's correction set. -/
abbrev CariowCorrectionTerm (n : ℕ) :=
  Σ k : Index n, {i : Index n // i ∈ cariowCorrectionSet n k}

namespace Statements

/-- A corrected unsigned coefficient is exactly its original
signed basis coefficient, over any commutative coefficient ring. -/
abbrev CariowCorrectionCoefficient : Prop := ∀ (n : ℕ) (k i : Index n),
  signCoefficient R (twist n i (xorIndex i k)) =
    cariowOutputSign n k * (if i ∈ cariowCorrectionSet n k then -1 else 1)

/-- The source coordinate identity for recovering the full
standard product from XOR convolution and sparse corrections. -/
abbrev CariowCorrectedConvolution : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  multiply (fun _ => (-1 : R)) n x y = fun k =>
    cariowOutputSign n k * (xorProduct n x y k -
      2 * ∑ i ∈ cariowCorrectionSet n k, x i * y (xorIndex i k))

/-- For nonzero output, neither member of the exceptional
pair `{0,k}` contributes a correction. -/
abbrev CariowCorrectionExcludesUnits : Prop := ∀ (n : ℕ) (k : Index n), k ≠ indexZero n →
  indexZero n ∉ cariowCorrectionSet n k ∧ k ∉ cariowCorrectionSet n k

/-- Outside `{0,k}`, XOR translation by nonzero `k` exchanges
membership and nonmembership in its correction set. -/
abbrev CariowCorrectionFlip : Prop := ∀ (n : ℕ) (k : Index n), k ≠ indexZero n →
  ∀ i : Index n, i ≠ indexZero n → i ≠ k →
    (xorIndex i k ∈ cariowCorrectionSet n k ↔ i ∉ cariowCorrectionSet n k)

/-- The source exact counts `|I_0|=1` and `|I_k|=N/2-1`
for every nonzero output at any positive tower level. -/
abbrev CariowCorrectionCardinality : Prop := ∀ n : ℕ, 1 ≤ n →
  (cariowCorrectionSet n (indexZero n)).card = 1 ∧
  ∀ k : Index n, k ≠ indexZero n → (cariowCorrectionSet n k).card = 2 ^ (n - 1) - 1

/-- Count all listed correction products without division or
signed truncation: `1+(N-1)(N/2-1)`. -/
abbrev CariowCorrectionTotal : Prop := ∀ n : ℕ, 1 ≤ n →
  Fintype.card (CariowCorrectionTerm n) = 1 + (2 ^ n - 1) * (2 ^ (n - 1) - 1)

/-- The same count equals the source's polynomial
`(N(N-3)+4)/2`, with subtraction interpreted in the integers. -/
abbrev CariowCorrectionTotalClosed : Prop := ∀ n : ℕ, 1 ≤ n →
  2 * (Fintype.card (CariowCorrectionTerm n) : ℤ) =
    (2 : ℤ) ^ n * (2 ^ n - 3) + 4

/-- In dimension at least four, every correction output
is active, so the source charges one doubling per output. -/
abbrev CariowCorrectionsNonempty : Prop := ∀ n : ℕ, 2 ≤ n →
  ∀ k : Index n, (cariowCorrectionSet n k).Nonempty

/-- In dimension two there is one correction product and
only the scalar output has a nonempty correction set. -/
abbrev CariowCorrectionsSmall : Prop :=
  Fintype.card (CariowCorrectionTerm 1) = 1 ∧
  ∀ k : Index 1, (cariowCorrectionSet 1 k).Nonempty ↔ k = indexZero 1

end Statements
end MachineProofs.CayleyDickson

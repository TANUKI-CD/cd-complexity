module

public import specs.«2609.11588».SharpNonrecursive
public import Mathlib.Data.Fintype.Card

/-!
# Nonunit tower coordinates for the sharp nonrecursive evaluator

Source: `sources/2609.11588/main.tex`, `eq:imaginary-splitting`,
`eq:nonrecursive-map`, and the arithmetic-count proof. The source's
top level `j` is `n+1` here. Removing the lower unit coordinate gives
`m=2^n-1` indices, and `(u,γ,s)` has `2m+1=2^(n+1)-1` coordinates.

Packing and unpacking are fixed linear coordinate maps. Unpacking
sets the whole unit coordinate to zero. Under invertibility of two
this is exactly the imaginary subspace, by the earlier `ImaginaryIff`.
The decoder identity below proves that the actual sharp program is
the source's nonrecursive map, rather than an unrelated split formula.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u
variable {R : Type u} [CommRing R]

/-- The source's nonunit lower coordinates, indexing each of
the vectors `u,s,v,t` of length `m=2^n-1`. -/
abbrev NonunitIndex (n : ℕ) := {i : Fin n → Bool // i ≠ (fun _ => false)}

/-- The full coordinate selected by each packed `u`, `γ`, or `s`
coordinate. The whole unit coordinate is deliberately absent. -/
def sharpBFullIndex (n : ℕ) : SharpBIndex (NonunitIndex n) → (Fin (n + 1) → Bool) :=
  Sum.elim (fun i => Fin.cons false i.val)
    (Sum.elim (fun _ => Fin.cons true (fun _ => false)) (fun i => Fin.cons true i.val))

/-- The inverse coordinate selector. `none` denotes the whole
unit coordinate, which unpacking sets to zero. -/
def sharpBReadIndex (n : ℕ) (i : Fin (n + 1) → Bool) : Option (SharpBIndex (NonunitIndex n)) :=
  if hz : Fin.tail i = (fun _ => false) then
    if i 0 then some (.inr (.inl ())) else none
  else if i 0 then some (.inr (.inr ⟨Fin.tail i, hz⟩)) else some (.inl ⟨Fin.tail i, hz⟩)

/-- Read the source's `q=2m+1` nonunit operand coordinates.
This fixed linear map introduces no arithmetic. -/
def packSharp (n : ℕ) : Coordinates R (n + 1) →ₗ[R] (SharpBIndex (NonunitIndex n) → R) :=
  LinearMap.pi (fun j => LinearMap.proj (sharpBFullIndex n j))

/-- Insert the packed coordinates into the full doubled array,
with a zero whole-unit coordinate. Every coordinate is a projection
or zero, so the map is linear without choosing representations. -/
def unpackSharp (n : ℕ) : (SharpBIndex (NonunitIndex n) → R) →ₗ[R] Coordinates R (n + 1) :=
  LinearMap.pi (fun i => (sharpBReadIndex n i).elim
    (0 : (SharpBIndex (NonunitIndex n) → R) →ₗ[R] R) (fun j => LinearMap.proj j))

/-- The actual evaluator at source level `j=n+1`, using precisely
the `m` nonunit lower pairing weights. The pivot supplies `m≥1`. -/
noncomputable def packedNonrecursiveProgram (μ : ℕ → R) (n : ℕ) (pivot : NonunitIndex n) :
    Program R (Bool × SharpBIndex (NonunitIndex n)) (SharpBIndex (NonunitIndex n)) :=
  sharpBProgram pivot (μ (n + 1)) (fun i => pairingWeights μ n i.val)

namespace Statements

/-- The exact source vector length after removing the unit index. -/
abbrev NonunitIndexCard : Prop := ∀ n : ℕ, Fintype.card (NonunitIndex n) = 2 ^ n - 1

/-- Source levels `j≥2` have `n≥1` and a nonempty vector index,
so a first-term accumulation pivot exists. -/
abbrev NonunitIndexNonempty : Prop := ∀ n : ℕ, 1 ≤ n → Nonempty (NonunitIndex n)

/-- The source's `q=2m+1` is the full imaginary dimension. -/
abbrev PackedSharpIndexCard : Prop := ∀ n : ℕ,
  Fintype.card (SharpBIndex (NonunitIndex n)) = 2 ^ (n + 1) - 1

/-- Reading a selected packed coordinate returns its original index. -/
abbrev SharpBReadFullIndex : Prop := ∀ (n : ℕ) (j : SharpBIndex (NonunitIndex n)),
  sharpBReadIndex n (sharpBFullIndex n j) = some j

/-- Unpacking preserves every packed coordinate exactly. -/
abbrev PackUnpackSharp : Prop := ∀ (n : ℕ) (x : SharpBIndex (NonunitIndex n) → R),
  packSharp n (unpackSharp n x) = x

/-- The source's first half `u` has zero unit coordinate; the
second half consists of `γ` at its unit and `s` elsewhere. -/
abbrev UnpackSharpCoordinates : Prop := ∀ (n : ℕ) (x : SharpBIndex (NonunitIndex n) → R),
  (∀ i : Fin n → Bool, unpackSharp n x (Fin.cons false i) =
    if hi : i = (fun _ => false) then 0 else x (.inl ⟨i, hi⟩)) ∧
  (∀ i : Fin n → Bool, unpackSharp n x (Fin.cons true i) =
    if hi : i = (fun _ => false) then x (.inr (.inl ())) else x (.inr (.inr ⟨i, hi⟩)))

/-- Packing then unpacking masks precisely the whole unit
coordinate, giving the already specified imaginary-part operation. -/
abbrev UnpackPackSharp : Prop := ∀ (n : ℕ) (x : Coordinates R (n + 1)),
  unpackSharp n (packSharp n x) = imaginaryPart x

/-- Under the source's inverse-of-two hypothesis, every imaginary
operand is recovered exactly by packing and unpacking. -/
abbrev ImaginaryUnpackPackSharp : Prop := ∀ half : R, half * 2 = 1 →
  ∀ (n : ℕ) (x : Coordinates R (n + 1)), IsImaginary x → unpackSharp n (packSharp n x) = x

/-- A sum whose unit-coordinate term is zero can be indexed by
the `m` nonunit coordinates without changing its value. -/
abbrev NonunitSum : Prop := ∀ (n : ℕ) (f : (Fin n → Bool) → R), f (fun _ => false) = 0 →
  (∑ i : Fin n → Bool, f i) = ∑ i : NonunitIndex n, f i.val

/-- The weighted pairing can omit its unit term when its first
argument has zero unit coordinate, as in both source contractions. -/
abbrev NonunitPairing : Prop := ∀ (μ : ℕ → R) (n : ℕ) (x y : Coordinates R n), realPart x = 0 →
  pairing μ n x y = ∑ i : NonunitIndex n, pairingWeights μ n i.val * (x i.val * y i.val)

/-- The source's first contraction on the unpacked split operands
is exactly the weighted contraction of their `s` and `v` coordinates.
Swapping the operands gives the second contraction. -/
abbrev PackedContraction : Prop := ∀ (μ : ℕ → R) (n : ℕ) (x y : SharpBIndex (NonunitIndex n) → R),
  pairing μ n (imaginaryPart (right (unpackSharp n x))) (left (unpackSharp n y)) =
    ∑ i : NonunitIndex n, pairingWeights μ n i.val * (x (.inr (.inr i)) * y (.inl i))

/-- The split evaluator is exactly equation `eq:nonrecursive-map`
after the fixed coordinate insertion, including both weighted pairings. -/
abbrev PackedNonrecursiveBridge : Prop := ∀ (μ : ℕ → R) (n : ℕ)
  (x y : SharpBIndex (NonunitIndex n) → R),
  unpackSharp n (sharpBValue (μ (n + 1)) (fun i => pairingWeights μ n i.val) x y) =
    nonrecursive μ n (unpackSharp n x) (unpackSharp n y)

/-- Actual program execution decodes to the source's map on
every packed operand, not merely on a formal arithmetic certificate. -/
abbrev PackedNonrecursiveProgramCorrect : Prop := ∀ (μ : ℕ → R) (n : ℕ) (pivot : NonunitIndex n)
  (input : Bool × SharpBIndex (NonunitIndex n) → R),
    unpackSharp n ((packedNonrecursiveProgram μ n pivot).run input) =
      nonrecursive μ n (unpackSharp n (fun i => input (false, i))) (unpackSharp n (fun i => input (true, i)))

/-- The exact source counts with `m=2^n-1`, including all fixed
weights and initialized child storage, and separated actual products. -/
abbrev PackedNonrecursiveProgramCounts : Prop := ∀ (μ : ℕ → R) (n : ℕ) (pivot : NonunitIndex n),
  (packedNonrecursiveProgram μ n pivot).variableProducts = 6 * (2 ^ n - 1) ∧
  (packedNonrecursiveProgram μ n pivot).additions = 4 * (2 ^ n - 1) - 1 ∧
  (packedNonrecursiveProgram μ n pivot).fixedScalarProducts = 3 * (2 ^ n - 1) ∧
  (packedNonrecursiveProgram μ n pivot).cost = 13 * (2 ^ n - 1) - 1 ∧
  (packedNonrecursiveProgram μ n pivot).auxiliaryStorage = 12 * (2 ^ n - 1) + 8 ∧
  (packedNonrecursiveProgram μ n pivot).SeparatedProducts

/-- The source's complete nonrecursive arithmetic claim at each
`j=n+1≥2`: a base-ring program on the actual `q` packed coordinates,
correct after fixed linear insertion, with exact `(6m,4m-1,3m)`
counts and all auxiliary coefficient storage counted. -/
abbrev NonrecursiveSourceEvaluation : Prop := ∀ (μ : ℕ → R) (n : ℕ), 1 ≤ n →
  ∃ p : Program R (Bool × SharpBIndex (NonunitIndex n)) (SharpBIndex (NonunitIndex n)),
    (∀ input, unpackSharp n (p.run input) = nonrecursive μ n
      (unpackSharp n (fun i => input (false, i))) (unpackSharp n (fun i => input (true, i)))) ∧
    p.SeparatedProducts ∧ p.variableProducts = 6 * (2 ^ n - 1) ∧
    p.additions = 4 * (2 ^ n - 1) - 1 ∧ p.fixedScalarProducts = 3 * (2 ^ n - 1) ∧
    p.auxiliaryStorage = 12 * (2 ^ n - 1) + 8

end Statements
end MachineProofs.CayleyDickson

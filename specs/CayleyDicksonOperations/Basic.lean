module

public import specs.«2609.11588».PackedCoordinates
public import specs.«2609.11588».StandardBasisGeometry

/-!
# Operations on the standard Cayley–Dickson algebra

Sources: `sources/2609.11588/main.tex` (arXiv 2609.11588 v5), Section 2:
Lemma 2.1 (`lem:involution`), Definition 2.2 (`def:alternating-product`),
Lemma 2.3 (`lem:pure-product`) and Proposition 2.4
(`prop:scalar--imaginary`); and `sources/quasilinear-loop-algebras/main.tex`
(v1), equation `eq:CD-product`, which fixes the standard tower.

The standard tower has every doubling parameter equal to `-1`, so
`(a,b)(c,d) = (ac - d̄b, da + bc̄)`. This is the product of `A_n` in the
catalogue, and the octonions, sedenions and trigintaduonions are its
levels three, four and five. The maps below are the catalogue's
multiplication, commutator, associator, squaring, conjugation and norm.
The norm `N(x) := x x̄` is a scalar element; `cdNorm` reads its unit
coordinate, and `NormProductScalar` proves that `x x̄` is exactly this
scalar. The identities in this file express each operation through the
pieces that the arithmetic programs of this section evaluate.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDicksonOperations

open CayleyDickson
universe u
variable {R : Type u} [CommRing R]

/-- The catalogue's commutator `[x,y] := xy - yx` in the standard `A_n`. -/
def cdCommutator (n : ℕ) (x y : Coordinates R n) : Coordinates R n :=
  multiply (fun _ => (-1 : R)) n x y - multiply (fun _ => (-1 : R)) n y x

/-- The catalogue's associator `(x,y,z) := (xy)z - x(yz)` in the standard `A_n`. -/
def cdAssociator (n : ℕ) (x y z : Coordinates R n) : Coordinates R n :=
  multiply (fun _ => (-1 : R)) n (multiply (fun _ => (-1 : R)) n x y) z -
    multiply (fun _ => (-1 : R)) n x (multiply (fun _ => (-1 : R)) n y z)

/-- The catalogue's squaring `x² := xx` in the standard `A_n`. -/
def cdSquare (n : ℕ) (x : Coordinates R n) : Coordinates R n :=
  multiply (fun _ => (-1 : R)) n x x

/-- The catalogue's norm `N(x) := x x̄`, read in the unit coordinate. -/
def cdNorm (n : ℕ) (x : Coordinates R n) : R :=
  realPart (multiply (fun _ => (-1 : R)) n x (conjugate n x))

namespace Statements

/-- For the standard tower the weighted pairing of Section 2 is the
coordinate dot product. -/
abbrev StandardPairingSum : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  pairing (fun _ => (-1 : R)) n x y = ∑ i, x i * y i

/-- Lemma 2.1 (`lem:involution`): `x x̄` is the scalar `N(x)`. -/
abbrev NormProductScalar : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  multiply (fun _ => (-1 : R)) n x (conjugate n x) = scalar n (cdNorm n x)

/-- The norm of the standard tower is the sum of the squares of the
coordinates, as in the catalogue's definition. -/
abbrev NormSumSquares : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  cdNorm n x = ∑ i, x i * x i

/-- The recursive conjugation `(a,b) ↦ (ā,-b)` fixes the unit
coordinate and negates every other coordinate. -/
abbrev ConjugateCoordinates : Prop := ∀ (n : ℕ) (x : Coordinates R n) (i : Fin n → Bool),
  conjugate n x i = if i = (fun _ => false) then x i else -x i

/-- Lemma 2.1 (`lem:involution`) and the splitting `x = Re(x) + Im(x)`:
`x² = 2x₀x - N(x)`, with `x₀` the unit coordinate. -/
abbrev SquareFormula : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  cdSquare n x = (2 * realPart x) • x - scalar n (cdNorm n x)

/-- The scalar parts are central, so only the imaginary parts enter
the commutator: `[x,y] = Im(x)Im(y) - Im(y)Im(x)`. -/
abbrev CommutatorImaginaryParts : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  cdCommutator n x y =
    multiply (fun _ => (-1 : R)) n (imaginaryPart x) (imaginaryPart y) -
      multiply (fun _ => (-1 : R)) n (imaginaryPart y) (imaginaryPart x)

/-- Lemma 2.1 (`lem:involution`) gives `Im(y)Im(x) = conj(Im(x)Im(y))`, so
over every commutative ring `[x,y] = 2 Im(Im(x)Im(y))`. -/
abbrev CommutatorImaginaryProduct : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  cdCommutator n x y =
    (2 : R) • imaginaryPart (multiply (fun _ => (-1 : R)) n (imaginaryPart x) (imaginaryPart y))

/-- Definition 2.2 (`def:alternating-product`) on the imaginary parts:
when two is invertible, `[x,y] = 2(x_v × y_v)` with `x_v := Im(x)`. The
imaginary parts are written through the stored nonunit coordinates that
the alternating-product programs read. -/
abbrev CommutatorAlternating (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (x y : Coordinates R n),
    cdCommutator n x y = (2 : R) • alternating (fun _ => (-1 : R)) half n
      (insertNonunit n (restrictNonunit n x)) (insertNonunit n (restrictNonunit n y))

/-- The commutator is bilinear. -/
abbrev CommutatorBilinear : Prop := ∀ n : ℕ,
  ∃ f : Coordinates R n →ₗ[R] Coordinates R n →ₗ[R] Coordinates R n,
    ∀ x y, f x y = cdCommutator n x y

end Statements
end MachineProofs.CayleyDicksonOperations

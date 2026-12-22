module

public import specs.LoopAlgebras.Structure
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The central product and its signed standard coordinates

Source: `sources/quasilinear-loop-algebras/main.tex`, Definition
`def:central-product`, the paragraph after it, which identifies
`Q_n * Q_m` with the quotient of `Q_n × Q_m` by the diagonal signs, and
equation `eq:central-tensor-product`. The quotient identifies simultaneous
changes of sign in the two factors. Its canonical signed coordinates have
one sign and `n+m` bits; the index equivalence concatenates the two bit
words.
-/

set_option autoImplicit false

@[expose] public section
namespace MachineProofs.LoopAlgebras

/-- Section 3's row-major index map `h(p,q)=p·2^m+q`, written in the
paper's most-significant-bit-first coordinate convention. -/
def centralIndex (n m : ℕ) : Index n × Index m ≃ Index (n+m) := Fin.appendEquiv n m

/-- Canonical representative of a direct-product element modulo the
diagonal central involution: multiply the signs and concatenate indices. -/
def centralNormalize (n m : ℕ) (a : SignedIndex n × SignedIndex m) : SignedIndex (n+m) :=
  (Bool.xor a.1.1 a.2.1, centralIndex n m (a.1.2,a.2.2))

/-- The equivalence relation of cosets of `H={(1,1),(-1,-1)}`.
The coset characterization is proved in `CentralCosets`. -/
def centralSetoid (n m : ℕ) : Setoid (SignedIndex n × SignedIndex m) where
  r a b := centralNormalize n m a = centralNormalize n m b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Definition `def:central-product`: the literal quotient of the direct
product of signed-basis loops by their diagonal central involution. -/
def CentralLoop (n m : ℕ) := Quotient (centralSetoid n m)

/-- The canonical signed coordinates of a quotient class. -/
def centralCoordinates (n m : ℕ) : CentralLoop n m → SignedIndex (n+m) :=
  Quotient.lift (centralNormalize n m) (fun _ _ h => h)

/-- Choose the representative whose second factor has positive sign. -/
def centralRepresentative (n m : ℕ) (a : SignedIndex (n+m)) : SignedIndex n × SignedIndex m :=
  ((a.1, ((centralIndex n m).symm a.2).1),
    (false, ((centralIndex n m).symm a.2).2))

/-- Combined twist in equation `eq:central-tensor-product`:
`σ_n(p,r)σ_m(q,s)`, encoded as XOR of the two sign bits. -/
def centralTwist (n m : ℕ) (a b : Index (n+m)) : Bool :=
  Bool.xor (twist n ((centralIndex n m).symm a).1 ((centralIndex n m).symm b).1)
    (twist m ((centralIndex n m).symm a).2 ((centralIndex n m).symm b).2)

/-- Signed multiplication for an arbitrary twist on the XOR index group.
This is shared by the central-product coordinate decomposition. -/
def signedMultiplyWith {l : ℕ} (σ : Index l → Index l → Bool)
    (a b : SignedIndex l) : SignedIndex l :=
  (Bool.xor (Bool.xor a.1 b.1) (σ a.2 b.2), xorIndex a.2 b.2)

/-- Multiplication in canonical central-product coordinates. -/
def centralMultiply (n m : ℕ) := signedMultiplyWith (centralTwist n m)

/-- The induced product on the actual quotient. The representative rule
is verified against componentwise multiplication in `CentralQuotientProduct`. -/
def centralQuotientMultiply (n m : ℕ) (a b : CentralLoop n m) : CentralLoop n m :=
  Quotient.mk _ (centralRepresentative n m
    (centralMultiply n m (centralCoordinates n m a) (centralCoordinates n m b)))

universe u
variable {R : Type u} [CommRing R]

/-- The free loop algebra, in its `2D` signed standard coordinates.
`CentralCoordinateEquivalence` identifies these indices with the quotient. -/
abbrev CentralLoopCoordinates (R : Type u) (n m : ℕ) := LoopCoordinates R (n+m)

/-- Bilinear extension of the signed-basis rule for any twist. -/
def loopProductWith {l : ℕ} (σ : Index l → Index l → Bool)
    (x y : LoopCoordinates R l) : LoopCoordinates R l :=
  fun k => ∑ a : SignedIndex l, ∑ b : SignedIndex l,
    if signedMultiplyWith σ a b = k then x a * y b else 0

/-- The signed component's structure-constant product. For the central
twist this is equation `eq:central-tensor-product`. -/
def coordinateProductWith {l : ℕ} (σ : Index l → Index l → Bool)
    (x y : CayleyDickson.Coordinates R l) : CayleyDickson.Coordinates R l :=
  fun k => ∑ p : Index l, ∑ q : Index l,
    if xorIndex p q = k then x p * y q * signCoefficient R (σ p q) else 0

/-- Definition `def:central-product`: the actual bilinear loop product. -/
def centralLoopProduct (n m : ℕ) := loopProductWith (R := R) (centralTwist n m)

/-- Equation `eq:central-tensor-product` on flattened standard coordinates. -/
def centralSignedProduct (n m : ℕ) := coordinateProductWith (R := R) (centralTwist n m)

namespace Statements

/-- Concatenating bit words respects XOR; this is the group isomorphism
`h` used to apply the length-`D` Walsh–Hadamard transform. -/
abbrev CentralIndexXor : Prop := ∀ n m (p r : Index n) (q s : Index m),
  centralIndex n m (xorIndex p r,xorIndex q s) =
    xorIndex (centralIndex n m (p,q)) (centralIndex n m (r,s))

/-- Two representatives differ precisely by multiplication by one
element of the diagonal sign subloop `H`. -/
abbrev CentralCosets : Prop := ∀ n m (a b : SignedIndex n × SignedIndex m),
  (centralSetoid n m).r a b ↔ ∃ s : Bool,
    b = ((Bool.xor s a.1.1,a.1.2),(Bool.xor s a.2.1,a.2.2))

/-- The paragraph after Definition `def:central-product`: every element
of the quotient of `Q_n × Q_m` by the diagonal signs has a unique signed
coordinate `(s, h(p,q))`, with the displayed canonical representative. -/
abbrev CentralCoordinateEquivalence : Prop := ∀ n m,
  ∃ E : CentralLoop n m ≃ SignedIndex (n+m),
    (∀ a, E (Quotient.mk _ a) = centralNormalize n m a) ∧
    ∀ a, E.symm a = Quotient.mk _ (centralRepresentative n m a)

/-- The paragraph after Definition `def:central-product`: representative
products descend to the quotient and have exactly the product of the two
Cayley–Dickson signs. -/
abbrev CentralQuotientProduct : Prop := ∀ n m (a b : SignedIndex n × SignedIndex m),
  centralQuotientMultiply n m (Quotient.mk _ a) (Quotient.mk _ b) =
    Quotient.mk _ (signedMultiply n a.1 b.1,signedMultiply m a.2 b.2)

/-- The central product has `2D` elements. This counts the actual
quotient, not an assumed coordinate presentation. -/
abbrev CentralOrder : Prop := ∀ n m, Nat.card (CentralLoop n m) = 2 * (2^n * 2^m)

/-- Theorem `thm:central-decomposition`, the key multiplicativity
calculation for `(κ,ε)`, valid for every signed twist. -/
abbrev TwistedDecompositionMultiplicative : Prop := ∀ (l : ℕ)
  (σ : Index l → Index l → Bool) (x y : LoopCoordinates R l),
  quotientCoordinates (loopProductWith σ x y) =
      xorProduct l (quotientCoordinates x) (quotientCoordinates y) ∧
  evaluationCoordinates (loopProductWith σ x y) =
      coordinateProductWith σ (evaluationCoordinates x) (evaluationCoordinates y)

/-- The explicit source decomposition with the displayed inverse.
Tensor correspondence for the signed factor is proved separately. -/
abbrev CentralDecomposition : Prop := ∀ half : R, half * 2 = 1 → ∀ n m,
  ∃ E : CentralLoopCoordinates R n m ≃ₗ[R]
      (CayleyDickson.Coordinates R (n+m) × CayleyDickson.Coordinates R (n+m)),
    (∀ x, E x = (quotientCoordinates x,evaluationCoordinates x)) ∧
    (∀ z, E.symm z = joinCoordinates half z.1 z.2) ∧
    ∀ x y, E (centralLoopProduct n m x y) =
      (xorProduct (n+m) (E x).1 (E y).1, centralSignedProduct n m (E x).2 (E y).2)

end Statements
end MachineProofs.LoopAlgebras

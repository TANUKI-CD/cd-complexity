module

public import specs.«2609.11588».Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Signed Cayley–Dickson basis loops and their loop algebras

Source: `sources/quasilinear-loop-algebras/main.tex`, Section 2,
equations `eq:CD-product` and `eq:signed-xor`, Definition `def:CD-loop`,
and Theorem `thm:decomposition`.

Signed basis elements are indexed abstractly and identified with their
values in the standard Cayley–Dickson algebra over `ℤ`, as in the source.
This preserves distinct formal loop basis elements even when the
coefficient ring has characteristic two.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras
universe u

/-- Equation `eq:signed-xor`: the index group `C₂^n`, represented as
`n`-bit words in the same order as the Cayley–Dickson coordinates. -/
abbrev Index (n : ℕ) := Fin n → Bool

/-- Equation `eq:signed-xor`: bitwise exclusive or, the group law on indices. -/
def xorIndex {n : ℕ} (p q : Index n) : Index n := fun i => Bool.xor (p i) (q i)

/-- The conjugation sign of a basis vector: the unit index has sign
`false` (`+1`); every other index has sign `true` (`-1`). -/
def conjugationSign {n : ℕ} (p : Index n) : Bool :=
  !decide (∀ i : Fin n, p i = false)

/-- Equation `eq:signed-xor`: the sign `σ_n(p,q)`, encoded as a Boolean
(`false` means `+1`). These four cases are obtained directly from the
standard doubling product, with every parameter equal to `-1`. -/
def twist : (n : ℕ) → Index n → Index n → Bool
  | 0, _, _ => false
  | n + 1, p, q =>
      match p 0, q 0 with
      | false, false => twist n (Fin.tail p) (Fin.tail q)
      | false, true => twist n (Fin.tail q) (Fin.tail p)
      | true, false => Bool.xor (conjugationSign (Fin.tail q))
          (twist n (Fin.tail p) (Fin.tail q))
      | true, true => Bool.xor true (Bool.xor (conjugationSign (Fin.tail q))
          (twist n (Fin.tail q) (Fin.tail p)))

/-- Definition `def:CD-loop`: the formal signed basis element
`(-1)^s e_p`. The sign bit is independent of the coefficient ring. -/
abbrev SignedIndex (n : ℕ) := Bool × Index n

/-- Definition `def:CD-loop`: multiplication of signed basis elements
according to the signed-XOR rule. -/
def signedMultiply (n : ℕ) (a b : SignedIndex n) : SignedIndex n :=
  (Bool.xor (Bool.xor a.1 b.1) (twist n a.2 b.2), xorIndex a.2 b.2)

/-- Section 2: the standard basis vector `e_p` over `ℤ`. -/
def integerBasis (n : ℕ) (p : Index n) : CayleyDickson.Coordinates ℤ n :=
  fun i => if i = p then 1 else 0

/-- Definition `def:CD-loop`: the value of the signed basis index in
`A_n(ℤ)`. Injectivity and compatibility with multiplication are stated
below; these identify the formal indices with the source's subset `Q_n`. -/
def integerSignedBasis (n : ℕ) (a : SignedIndex n) : CayleyDickson.Coordinates ℤ n :=
  if a.1 then -integerBasis n a.2 else integerBasis n a.2

/-- Definition `def:CD-loop`: the free `R`-module with one coordinate
for each signed basis element `[x]`, `x ∈ Q_n`. -/
abbrev LoopCoordinates (R : Type u) (n : ℕ) := SignedIndex n → R

variable {R : Type u} [CommRing R]

/-- Definition `def:CD-loop`: extend `[a][b] = [ab]` bilinearly.
The finite sum counts every ordered pair of basis indices that
multiplies to the requested output index. -/
def loopProduct (n : ℕ) (x y : LoopCoordinates R n) : LoopCoordinates R n :=
  fun k => ∑ a : SignedIndex n, ∑ b : SignedIndex n,
    if signedMultiply n a b = k then x a * y b else 0

/-- Section 2: multiplication in `R[C₂^n]`, the XOR convolution. -/
def xorProduct (n : ℕ) (x y : CayleyDickson.Coordinates R n) :
    CayleyDickson.Coordinates R n :=
  fun k => ∑ p : Index n, ∑ q : Index n,
    if xorIndex p q = k then x p * y q else 0

/-- Theorem `thm:decomposition` and Algorithm `alg:loop`:
the quotient map `κ`, with coordinates `c_p = a_p+b_p`. -/
def quotientCoordinates {n : ℕ} (x : LoopCoordinates R n) :
    CayleyDickson.Coordinates R n := fun p => x (false, p) + x (true, p)

/-- Theorem `thm:decomposition` and Algorithm `alg:loop`:
the evaluation map `ε`, with coordinates `d_p = a_p-b_p`. -/
def evaluationCoordinates {n : ℕ} (x : LoopCoordinates R n) :
    CayleyDickson.Coordinates R n := fun p => x (false, p) - x (true, p)

/-- The inverse decomposition map in Algorithm `alg:loop`:
`(c,d) ↦ ((c+d)/2, (c-d)/2)`. `half` denotes `1/2`. -/
def joinCoordinates (half : R) {n : ℕ}
    (c d : CayleyDickson.Coordinates R n) : LoopCoordinates R n :=
  fun a => if a.1 then half * (c a.2 - d a.2) else half * (c a.2 + d a.2)

namespace Statements

/-- Internal coordinate form of `p⊕q=k` in the elementary abelian
index group: it is equivalent to `q=p⊕k`. -/
abbrev XorSolve : Prop := ∀ (n : ℕ) (p q k : Index n),
  xorIndex p q = k ↔ q = xorIndex p k

/-- Bitwise XOR respects the first-bit/tail splitting of standard coordinates. -/
abbrev XorCons : Prop := ∀ (n : ℕ) (a b : Bool) (p q : Index n),
  xorIndex (Fin.cons a p) (Fin.cons b q) = Fin.cons (Bool.xor a b) (xorIndex p q)

/-- Section 2: the elementary abelian index group is commutative. -/
abbrev XorCommutative : Prop := ∀ (n : ℕ) (p q : Index n), xorIndex p q = xorIndex q p

/-- The conjugation sign is negative exactly when the first bit is
nonzero or the tail index is nonzero. -/
abbrev ConjugationSignCons : Prop := ∀ (n : ℕ) (b : Bool) (p : Index n),
  conjugationSign (Fin.cons b p) = (b || conjugationSign p)

/-- Standard recursively concatenated basis: `e_(0,p) = (e_p,0)`. -/
abbrev IntegerBasisFalse : Prop := ∀ (n : ℕ) (p : Index n),
  integerBasis (n + 1) (Fin.cons false p) = CayleyDickson.pair (integerBasis n p) 0

/-- Standard recursively concatenated basis: `e_(1,p) = (0,e_p)`. -/
abbrev IntegerBasisTrue : Prop := ∀ (n : ℕ) (p : Index n),
  integerBasis (n + 1) (Fin.cons true p) = CayleyDickson.pair 0 (integerBasis n p)

/-- The standard involution fixes `e_0` and negates every other basis vector. -/
abbrev ConjugateIntegerBasis : Prop := ∀ (n : ℕ) (p : Index n),
  CayleyDickson.conjugate n (integerBasis n p) =
    if conjugationSign p then -integerBasis n p else integerBasis n p

/-- Equation `eq:signed-xor` for unsigned factors: `e_p e_q` is the
signed basis vector with XOR index and the recursively defined twist. -/
abbrev UnsignedBasisRule : Prop := ∀ (n : ℕ) (p q : Index n),
  CayleyDickson.multiply (fun _ => (-1 : ℤ)) n (integerBasis n p) (integerBasis n q) =
    if twist n p q then -integerBasis n (xorIndex p q) else integerBasis n (xorIndex p q)

/-- Internal finite-sum bookkeeping for the standard recursively
concatenated coordinates: split a sum by the first bit. -/
abbrev BitSum : Prop := ∀ (n : ℕ) (f : Index (n + 1) → R),
  ∑ p : Index (n + 1), f p =
    (∑ p : Index n, f (Fin.cons false p)) + (∑ p : Index n, f (Fin.cons true p))

/-- Section 2's group-algebra convolution, with one index eliminated
using `p⊕q=k`. -/
abbrev XorProductSingle : Prop := ∀ (n : ℕ) (x y : CayleyDickson.Coordinates R n),
  xorProduct n x y = fun k => ∑ p : Index n, x p * y (xorIndex p k)

/-- Section 2's group-algebra convolution in doubled coordinates.
This is used to verify its diagonalization by the Hadamard transform. -/
abbrev XorProductDoubling : Prop := ∀ (n : ℕ) (x y : CayleyDickson.Coordinates R (n + 1)),
  xorProduct (n + 1) x y = CayleyDickson.pair
    (xorProduct n (CayleyDickson.left x) (CayleyDickson.left y) +
      xorProduct n (CayleyDickson.right x) (CayleyDickson.right y))
    (xorProduct n (CayleyDickson.left x) (CayleyDickson.right y) +
      xorProduct n (CayleyDickson.right x) (CayleyDickson.left y))

/-- Equation `eq:signed-xor`, with signed factors, over `ℤ` as required
by Definition `def:CD-loop`. The doubling parameter is `-1` at every level. -/
abbrev SignedBasisRule : Prop := ∀ (n : ℕ) (a b : SignedIndex n),
  CayleyDickson.multiply (fun _ => (-1 : ℤ)) n
    (integerSignedBasis n a) (integerSignedBasis n b) =
      integerSignedBasis n (signedMultiply n a b)

/-- Definition `def:CD-loop`: its `2·2^n` signed basis elements in
`A_n(ℤ)` are distinct. -/
abbrev SignedBasisInjective : Prop := ∀ n : ℕ, Function.Injective (integerSignedBasis n)

/-- Theorem `thm:decomposition`: the two coordinate projections and
the displayed inverse are mutually inverse when two is invertible. -/
abbrev DecompositionInverse (half : R) : Prop := half * 2 = 1 → ∀ n : ℕ,
  (∀ x : LoopCoordinates R n,
    joinCoordinates half (quotientCoordinates x) (evaluationCoordinates x) = x) ∧
  (∀ c d : CayleyDickson.Coordinates R n,
    quotientCoordinates (joinCoordinates half c d) = c ∧
    evaluationCoordinates (joinCoordinates half c d) = d)

/-- Theorem `thm:decomposition`: `κ` and `ε` are `R`-linear. -/
abbrev DecompositionLinear : Prop := ∀ n : ℕ,
  (∀ x y : LoopCoordinates R n,
    quotientCoordinates (x + y) = quotientCoordinates x + quotientCoordinates y ∧
    evaluationCoordinates (x + y) = evaluationCoordinates x + evaluationCoordinates y) ∧
  (∀ (r : R) (x : LoopCoordinates R n),
    quotientCoordinates (r • x) = r • quotientCoordinates x ∧
    evaluationCoordinates (r • x) = r • evaluationCoordinates x)

/-- Theorem `thm:decomposition`: both projections preserve products.
Together with `DecompositionInverse` and `DecompositionLinear`, this
states the algebra isomorphism `R[Q_n] ≅ R[C₂^n] ⊕ A_n(R)` explicitly,
without imposing associativity on the Cayley–Dickson algebra. -/
abbrev DecompositionMultiplicative : Prop := ∀ (n : ℕ) (x y : LoopCoordinates R n),
  quotientCoordinates (loopProduct n x y) =
    xorProduct n (quotientCoordinates x) (quotientCoordinates y) ∧
  evaluationCoordinates (loopProduct n x y) =
    CayleyDickson.multiply (fun _ => (-1 : R)) n
      (evaluationCoordinates x) (evaluationCoordinates y)

end Statements
end MachineProofs.LoopAlgebras

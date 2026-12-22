module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi

/-!
# Cayley–Dickson coordinates and elementary identities

Source: `sources/2609.11588/main.tex`, Section 2, from the definition of
`A₀` through Lemma `lem:involution`. The standard tower in
`sources/quasilinear-loop-algebras/main.tex`, equation `eq:CD-product`,
is the specialization `μ k = -1`.

The cited scalar-ring construction is McCrimmon (1985),
`sources/literature/McCrimmon1985/paper.pdf`, Section 6,
printed p. 103/PDF p. 20, equations (6.2)–(6.4). The three
pair statements below expose those formulas directly. The
source's preceding inline product prints `μ b* d`; equation
(6.2) prints `μ d* b`, which is the convention used here and
in the main paper's `eq:CD-product`.

An index is an `n`-bit word. Its first bit chooses the first or second
half of the recursively concatenated basis. Thus the all-false word is
the unit coordinate. Multiplication below is the Cayley–Dickson product;
the pointwise multiplication inherited by the coordinate function type
is never used to denote the algebra product.

Statements are proposition-valued definitions. Their proof declarations
in `proofs/2609.11588/Basic.lean` refer to these exact propositions.
There are no unproved theorem declarations or axioms in this file.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u

/-- Section 2: `Aₙ` in standard coordinates, indexed by `n` bits; its
number of coordinates is `2^n`. Coordinate addition and scalar action
are pointwise. -/
abbrev Coordinates (R : Type u) (n : ℕ) := (Fin n → Bool) → R

variable {R : Type u} [CommRing R]

/-- Section 2, `(a,b) ∈ Aₙ ⊕ Aₙ`: read the first half `a`. -/
def left {n : ℕ} (x : Coordinates R (n + 1)) : Coordinates R n :=
  fun i => x (Fin.cons false i)

/-- Section 2, `(a,b) ∈ Aₙ ⊕ Aₙ`: read the second half `b`. -/
def right {n : ℕ} (x : Coordinates R (n + 1)) : Coordinates R n :=
  fun i => x (Fin.cons true i)

/-- Section 2, the ordered pair `(a,b)` in the doubling construction. -/
def pair {n : ℕ} (a b : Coordinates R n) : Coordinates R (n + 1) :=
  fun i => if i 0 then b (Fin.tail i) else a (Fin.tail i)

/-- Equation `eq:CD-product`: the standard involution, fixing every
coefficient in the base commutative ring. -/
def conjugate : (n : ℕ) → Coordinates R n → Coordinates R n
  | 0, x => x
  | n + 1, x => pair (conjugate n (left x)) (-right x)

/-- Section 2: the scalar `r` denotes `r` times the algebra unit. -/
def scalar : (n : ℕ) → R → Coordinates R n
  | 0, r => fun _ => r
  | n + 1, r => pair (scalar n r) 0

/-- Section 2: the multiplicative unit, the first standard basis vector. -/
def unitVector (n : ℕ) : Coordinates R n := scalar n 1

/-- Equation `eq:CD-product`: `(a,b)(c,d) =
`(ac + μₙ (conjugate d)b, da + b(conjugate c))`.
`μ 0` is unused; `μ k` is the paper's parameter `μ_k` for `k ≥ 1`.
The definition makes sense without unit hypotheses; results requiring
invertibility state those hypotheses explicitly. -/
def multiply (μ : ℕ → R) : (n : ℕ) →
    Coordinates R n → Coordinates R n → Coordinates R n
  | 0, x, y => fun i => x i * y i
  | n + 1, x, y =>
      pair
        (multiply μ n (left x) (left y) +
          μ (n + 1) • multiply μ n (conjugate n (right y)) (right x))
        (multiply μ n (right y) (left x) +
          multiply μ n (right x) (conjugate n (left y)))

/-- Section 2, equation `eq:pairing` and the preceding recursion for
`qₙ`: the weighted bilinear pairing, given recursively. -/
def pairing (μ : ℕ → R) : (n : ℕ) →
    Coordinates R n → Coordinates R n → R
  | 0, x, y => x Fin.elim0 * y Fin.elim0
  | n + 1, x, y =>
      pairing μ n (left x) (left y) -
        μ (n + 1) * pairing μ n (right x) (right y)

/-- Section 2: the quadratic form `qₙ(x)`. -/
def quadratic (μ : ℕ → R) (n : ℕ) (x : Coordinates R n) : R :=
  pairing μ n x x

namespace Statements

/-- The all-false unit coordinate splits into a false head and the
all-false lower index in the standard doubled basis. -/
abbrev ZeroIndexCons : Prop := ∀ n : ℕ,
  (fun _ : Fin (n + 1) => false) = Fin.cons false (fun _ : Fin n => false)

/-- Scalar elements have their scalar in the unit coordinate and
zero in every other coordinate. This supports sparse linear evaluation
of scalar insertions in Algorithm `alg:multiplication`. -/
abbrev ScalarCoordinateFormula : Prop := ∀ (n : ℕ) (r : R) (i : Fin n → Bool),
  scalar n r i = if i = (fun _ => false) then r else 0

/-- Coordinate bookkeeping for Section 2: the first half of `(a,b)` is `a`. -/
abbrev LeftPair : Prop := ∀ (n : ℕ) (a b : Coordinates R n), left (pair a b) = a

/-- Coordinate bookkeeping for Section 2: the second half of `(a,b)` is `b`. -/
abbrev RightPair : Prop := ∀ (n : ℕ) (a b : Coordinates R n), right (pair a b) = b

/-- Section 2, `Aₙ₊₁ = Aₙ ⊕ Aₙ`: reading and reassembling the halves
recovers the original element. -/
abbrev PairHalves : Prop := ∀ (n : ℕ) (x : Coordinates R (n + 1)),
  pair (left x) (right x) = x

/-- Internal coordinate form of equality in `Aₙ ⊕ Aₙ`. -/
abbrev HalvesExt : Prop := ∀ (n : ℕ) (x y : Coordinates R (n + 1)),
  left x = left y → right x = right y → x = y

/-- McCrimmon (6.2) and `eq:CD-product`, on four arbitrary
lower-level elements. The order of `conjugate d` and b is
literal; the multiplication need not be commutative or associative.
The identity itself does not require any parameter to be a unit. -/
abbrev CayleyDicksonPairProduct (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (a b c d : Coordinates R n),
    multiply μ (n + 1) (pair a b) (pair c d) =
      pair (multiply μ n a c + μ (n + 1) • multiply μ n (conjugate n d) b)
        (multiply μ n d a + multiply μ n b (conjugate n c))

/-- McCrimmon (6.3) and `eq:CD-product`: the doubled
involution conjugates the lower half and negates the upper half. -/
abbrev CayleyDicksonPairConjugate : Prop :=
  ∀ (n : ℕ) (a b : Coordinates R n),
    conjugate (n + 1) (pair a b) = pair (conjugate n a) (-b)

/-- The norm recursion in McCrimmon (6.4) and the main
paper's definition of qₙ. Here the norm is the actual quadratic
form; QuadraticIdentity identifies it with x conjugate(x). -/
abbrev CayleyDicksonPairNorm (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (a b : Coordinates R n),
    quadratic μ (n + 1) (pair a b) =
      quadratic μ n a - μ (n + 1) * quadratic μ n b

/-- Coordinate bookkeeping: the first-half projection preserves addition. -/
abbrev LeftAdd : Prop := ∀ (n : ℕ) (x y : Coordinates R (n + 1)),
  left (x + y) = left x + left y

/-- Coordinate bookkeeping: the second-half projection preserves addition. -/
abbrev RightAdd : Prop := ∀ (n : ℕ) (x y : Coordinates R (n + 1)),
  right (x + y) = right x + right y

/-- Coordinate bookkeeping: the first-half projection preserves zero. -/
abbrev LeftZero : Prop := ∀ n : ℕ, left (0 : Coordinates R (n + 1)) = 0

/-- Coordinate bookkeeping: the second-half projection preserves zero. -/
abbrev RightZero : Prop := ∀ n : ℕ, right (0 : Coordinates R (n + 1)) = 0

/-- Coordinate bookkeeping: the first-half projection preserves negation. -/
abbrev LeftNeg : Prop := ∀ (n : ℕ) (x : Coordinates R (n + 1)),
  left (-x) = -left x

/-- Coordinate bookkeeping: the second-half projection preserves negation. -/
abbrev RightNeg : Prop := ∀ (n : ℕ) (x : Coordinates R (n + 1)),
  right (-x) = -right x

/-- Coordinate bookkeeping: the first-half projection preserves scalar action. -/
abbrev LeftSMul : Prop := ∀ (n : ℕ) (r : R) (x : Coordinates R (n + 1)),
  left (r • x) = r • left x

/-- Coordinate bookkeeping: the second-half projection preserves scalar action. -/
abbrev RightSMul : Prop := ∀ (n : ℕ) (r : R) (x : Coordinates R (n + 1)),
  right (r • x) = r • right x

/-- Section 2: the standard involution is additive. -/
abbrev ConjugateAdd : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  conjugate n (x + y) = conjugate n x + conjugate n y

/-- Section 2: the standard involution fixes zero. -/
abbrev ConjugateZero : Prop := ∀ n : ℕ, conjugate n (0 : Coordinates R n) = 0

/-- Section 2: the standard involution commutes with negation. -/
abbrev ConjugateNeg : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  conjugate n (-x) = -conjugate n x

/-- Section 2 and Section 3, scalar extension: conjugation is linear in
the coefficient ring, rather than conjugating its coefficients. -/
abbrev ConjugateSMul : Prop := ∀ (n : ℕ) (r : R) (x : Coordinates R n),
  conjugate n (r • x) = r • conjugate n x

/-- Section 2: applying the standard involution twice gives the identity. -/
abbrev ConjugateConjugate : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  conjugate n (conjugate n x) = x

/-- Section 2: Cayley–Dickson multiplication is additive in its first input. -/
abbrev AddMultiply (μ : ℕ → R) : Prop := ∀ (n : ℕ) (x y z : Coordinates R n),
  multiply μ n (x + y) z = multiply μ n x z + multiply μ n y z

/-- Section 2: Cayley–Dickson multiplication is additive in its second input. -/
abbrev MultiplyAdd (μ : ℕ → R) : Prop := ∀ (n : ℕ) (x y z : Coordinates R n),
  multiply μ n x (y + z) = multiply μ n x y + multiply μ n x z

/-- Internal simultaneous-induction form of the two additivity statements
above. Doubling interchanges the roles of the two input positions. -/
abbrev MultiplicationAdditive (μ : ℕ → R) : Prop := ∀ n : ℕ,
  (∀ x y z : Coordinates R n,
    multiply μ n (x + y) z = multiply μ n x z + multiply μ n y z) ∧
  (∀ x y z : Coordinates R n,
    multiply μ n x (y + z) = multiply μ n x y + multiply μ n x z)

/-- Section 2: coefficient scalars can be taken outside the first input. -/
abbrev SMulMultiply (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (r : R) (x y : Coordinates R n),
    multiply μ n (r • x) y = r • multiply μ n x y

/-- Section 2: coefficient scalars can be taken outside the second input. -/
abbrev MultiplySMul (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (r : R) (x y : Coordinates R n),
    multiply μ n x (r • y) = r • multiply μ n x y

/-- Internal simultaneous-induction form of coefficient homogeneity in
both input positions, used to prove bilinearity from `eq:CD-product`. -/
abbrev MultiplicationHomogeneous (μ : ℕ → R) : Prop := ∀ n : ℕ,
  (∀ (r : R) (x y : Coordinates R n),
    multiply μ n (r • x) y = r • multiply μ n x y) ∧
  (∀ (r : R) (x y : Coordinates R n),
    multiply μ n x (r • y) = r • multiply μ n x y)

/-- Section 2, bilinearity: zero in the first input gives zero. -/
abbrev ZeroMultiply (μ : ℕ → R) : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  multiply μ n 0 x = 0

/-- Section 2, bilinearity: zero in the second input gives zero. -/
abbrev MultiplyZero (μ : ℕ → R) : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  multiply μ n x 0 = 0

/-- Section 2, bilinearity: negation in the first input gives negation. -/
abbrev NegMultiply (μ : ℕ → R) : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  multiply μ n (-x) y = -multiply μ n x y

/-- Section 2, bilinearity: negation in the second input gives negation. -/
abbrev MultiplyNeg (μ : ℕ → R) : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  multiply μ n x (-y) = -multiply μ n x y

/-- Section 2: the scalar embedding is additive. -/
abbrev ScalarAdd : Prop := ∀ (n : ℕ) (r s : R),
  scalar n (r + s) = scalar n r + scalar n s

/-- Section 2: the scalar embedding is linear over the coefficient ring. -/
abbrev ScalarSMul : Prop := ∀ (n : ℕ) (r s : R),
  scalar n (r * s) = r • scalar n s

/-- Section 2: the scalar zero is the zero vector. -/
abbrev ScalarZero : Prop := ∀ n : ℕ, scalar n (0 : R) = 0

/-- Section 2: the scalar embedding commutes with negation. -/
abbrev ScalarNeg : Prop := ∀ (n : ℕ) (r : R), scalar n (-r) = -scalar n r

/-- Section 2's convention that a scalar is a multiple of the unit. -/
abbrev ScalarAsSMul : Prop := ∀ (n : ℕ) (r : R), scalar n r = r • unitVector n

/-- Section 2: conjugation fixes scalar multiples of the unit. -/
abbrev ConjugateScalar : Prop := ∀ (n : ℕ) (r : R),
  conjugate n (scalar n r) = scalar n r

/-- Section 2: left and right multiplication by scalar elements agree
with the coefficient scalar action. This also states centrality of scalars. -/
abbrev ScalarMultiplication (μ : ℕ → R) : Prop := ∀ n : ℕ,
  (∀ (r : R) (x : Coordinates R n), multiply μ n (scalar n r) x = r • x) ∧
  (∀ (r : R) (x : Coordinates R n), multiply μ n x (scalar n r) = r • x)

/-- Section 2: the scalar embedding preserves products. -/
abbrev ScalarMultiplyScalar (μ : ℕ → R) : Prop := ∀ (n : ℕ) (r s : R),
  multiply μ n (scalar n r) (scalar n s) = scalar n (r * s)

/-- Section 2, equation `eq:pairing`: the weighted pairing is symmetric. -/
abbrev PairingSymmetric (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (x y : Coordinates R n), pairing μ n x y = pairing μ n y x

/-- Section 2, equation `eq:pairing`: additivity of the weighted pairing
in both inputs. -/
abbrev PairingAdditive (μ : ℕ → R) : Prop := ∀ n : ℕ,
  (∀ x y z : Coordinates R n,
    pairing μ n (x + y) z = pairing μ n x z + pairing μ n y z) ∧
  (∀ x y z : Coordinates R n,
    pairing μ n x (y + z) = pairing μ n x y + pairing μ n x z)

/-- Section 2, equation `eq:pairing`: homogeneity of the weighted pairing
in both inputs. -/
abbrev PairingHomogeneous (μ : ℕ → R) : Prop := ∀ n : ℕ,
  (∀ (r : R) (x y : Coordinates R n),
    pairing μ n (r • x) y = r * pairing μ n x y) ∧
  (∀ (r : R) (x y : Coordinates R n),
    pairing μ n x (r • y) = r * pairing μ n x y)

/-- Section 2, equation `eq:pairing`, rearranged without division:
the polarization formula for `qₙ`. -/
abbrev QuadraticAdd (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (x y : Coordinates R n),
    quadratic μ n (x + y) = quadratic μ n x +
      2 * pairing μ n x y + quadratic μ n y

/-- Lemma `lem:involution`, first assertion: conjugation reverses products. -/
abbrev ConjugateMultiply (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (x y : Coordinates R n),
    conjugate n (multiply μ n x y) =
      multiply μ n (conjugate n y) (conjugate n x)

/-- Lemma `lem:involution`, second assertion, in both orders:
`x conjugate(x) = conjugate(x) x = qₙ(x)`. -/
abbrev QuadraticIdentity (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (x : Coordinates R n),
    multiply μ n x (conjugate n x) = scalar n (quadratic μ n x) ∧
    multiply μ n (conjugate n x) x = scalar n (quadratic μ n x)

end Statements
end MachineProofs.CayleyDickson

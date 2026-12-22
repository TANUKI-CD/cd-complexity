module

public import specs.LoopAlgebras.CentralProduct
public import specs.LoopAlgebras.BasisAlgebra
public import specs.LoopAlgebras.SignedLoop
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# The absence of a splitting in characteristic two

Source: `sources/quasilinear-loop-algebras/main.tex`, Section 5.1
(`The absence of a splitting`) and Proposition
`prop:char2-no-splitting`.

The two loops of the section are `Q_n` and `Q_n * Q_m`. In signed
coordinates both are a loop of signed indices `(s, p)`, with `p` in
the elementary abelian group of `l`-bit words and product
`(s,p)(s',p') = (s ⊕ s' ⊕ σ(p,p'), p ⊕ p')` for a sign table `σ` with
`σ(0,p) = σ(p,0) = 0`: `σ` is `twist n` for `Q_n` (`l = n`) and
`centralTwist n m` for `Q_n * Q_m` (`l = n + m`). The statement for an
arbitrary such `σ` contains both cases, which are stated separately
afterwards.

An element of an algebra is central if it commutes with every element
and associates with every pair of elements in each position. Powers of
`x` are compared over all bracketings, the binary trees with `j`
leaves. A direct sum of two nonzero ideals is a pair of nonzero
complementary submodules that are both two-sided ideals.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

universe u

/-- A bracketing of a product of `j ≥ 1` equal factors: a binary tree
whose leaves are the factors. -/
inductive Bracketing : Type where
  /-- A single factor. -/
  | leaf : Bracketing
  /-- The product of two bracketed subproducts. -/
  | node : Bracketing → Bracketing → Bracketing

/-- The number `j` of factors of a bracketing. -/
def Bracketing.leaves : Bracketing → ℕ
  | .leaf => 1
  | .node a b => a.leaves + b.leaves

/-- The value of a bracketing when every factor is `x`. -/
def Bracketing.eval {A : Type u} (mul : A → A → A) (x : A) : Bracketing → A
  | .leaf => x
  | .node a b => mul (a.eval mul x) (b.eval mul x)

/-- Section 5.1: an element `c` is central if it commutes with every
element and associates with every pair of elements in each position. -/
def IsAlgebraCentral {A : Type u} (mul : A → A → A) (c : A) : Prop :=
  ∀ a b : A, mul c a = mul a c ∧ mul (mul c a) b = mul c (mul a b) ∧
    mul (mul a c) b = mul a (mul c b) ∧ mul (mul a b) c = mul a (mul b c)

/-- A two-sided ideal of an algebra with product `mul`: a submodule
closed under multiplication by every element on either side. -/
def IsTwoSidedIdeal {K : Type u} [CommRing K] {A : Type u} [AddCommGroup A] [Module K A]
    (mul : A → A → A) (I : Submodule K A) : Prop :=
  ∀ a b : A, a ∈ I → mul a b ∈ I ∧ mul b a ∈ I

variable {K : Type u} [CommRing K]

/-- Section 5.1: the augmentation `aug(x) = Σ_(g∈L) x_g`, a
homomorphism `K[L] → K`. -/
def augmentation {l : ℕ} (x : LoopCoordinates K l) : K := ∑ a : SignedIndex l, x a

/-- The element `ζ·Σ_p c_p[e_p] = Σ_p c_p([e_p] + [-e_p])`, where
`ζ := [1] + [-1]`, as in the proof of `prop:char2-no-splitting`: both
signed basis elements over the index `p` carry the coefficient `c_p`. -/
def signLift {l : ℕ} (c : Index l → K) : LoopCoordinates K l := fun a => c a.2

/-- The indicator of the identity index, the unit of `K[C₂^l]`. -/
def indexUnit (l : ℕ) : Index l → K := fun p => if p = indexZero l then 1 else 0

namespace Statements

/-- The signed product is bilinear. -/
abbrev SignedProductBilinear : Prop := ∀ (l : ℕ) (σ : Index l → Index l → Bool)
  (x y z : LoopCoordinates K l) (r : K),
  loopProductWith σ (x + y) z = loopProductWith σ x z + loopProductWith σ y z ∧
  loopProductWith σ x (y + z) = loopProductWith σ x y + loopProductWith σ x z ∧
  loopProductWith σ (r • x) y = r • loopProductWith σ x y ∧
  loopProductWith σ x (r • y) = r • loopProductWith σ x y

/-- `[1]` is a two-sided unit when the sign table vanishes at the
identity index. -/
abbrev SignedProductUnit : Prop := ∀ (l : ℕ) (σ : Index l → Index l → Bool),
  (∀ p : Index l, σ (indexZero l) p = false ∧ σ p (indexZero l) = false) →
  ∀ x : LoopCoordinates K l, loopProductWith σ (loopUnit l) x = x ∧
    loopProductWith σ x (loopUnit l) = x

/-- In the proof of `prop:char2-no-splitting`: multiplying `ζw` by
any element on either side only sees the quotient `κ`, the source's
`ζ[g] = ζ[-g]`. -/
abbrev SignLiftProducts : Prop := ∀ (l : ℕ) (σ : Index l → Index l → Bool)
  (c : Index l → K) (y : LoopCoordinates K l),
  loopProductWith σ (signLift c) y = signLift (xorProduct l c (quotientCoordinates y)) ∧
  loopProductWith σ y (signLift c) = signLift (xorProduct l (quotientCoordinates y) c)

/-- The group algebra `K[C₂^l]` is commutative and associative, and
`indexUnit` is its unit. -/
abbrev XorProductCommAssoc : Prop := ∀ (l : ℕ) (a b c : Index l → K),
  xorProduct l a b = xorProduct l b a ∧
  xorProduct l (xorProduct l a b) c = xorProduct l a (xorProduct l b c) ∧
  xorProduct l (indexUnit l) a = a

/-- In characteristic two, squaring in `K[C₂^l]` is the Frobenius map
onto multiples of the unit: `c² = (Σ_p c_p)² · 1`. -/
abbrev XorProductFrobenius (K : Type u) [Field K] : Prop := ringChar K = 2 → ∀ (l : ℕ) (c : Index l → K),
  xorProduct l c c = (∑ p : Index l, c p) ^ 2 • indexUnit l

/-- Proposition `prop:char2-no-splitting` for every signed loop whose
sign table vanishes at the identity index: over a field `K` of
characteristic two, for `x ∈ K[L]`, `x²` is central, the powers of `x`
do not depend on bracketing, `x⁴ = aug(x)⁴`, the only idempotents are
`0` and `1`, and `K[L]` is not a direct sum of two nonzero ideals. -/
abbrev CharTwoSignedNoSplitting (K : Type u) [Field K] : Prop :=
  ringChar K = 2 → ∀ (l : ℕ) (σ : Index l → Index l → Bool),
    (∀ p : Index l, σ (indexZero l) p = false ∧ σ p (indexZero l) = false) →
    (∀ x : LoopCoordinates K l,
      IsAlgebraCentral (loopProductWith σ) (loopProductWith σ x x) ∧
      (∀ a b : Bracketing, a.leaves = b.leaves →
        a.eval (loopProductWith σ) x = b.eval (loopProductWith σ) x) ∧
      loopProductWith σ (loopProductWith σ x x) (loopProductWith σ x x) =
        augmentation x ^ 4 • loopUnit l) ∧
    (∀ e : LoopCoordinates K l, loopProductWith σ e e = e → e = 0 ∨ e = loopUnit l) ∧
    ¬ ∃ I J : Submodule K (LoopCoordinates K l), I ≠ ⊥ ∧ J ≠ ⊥ ∧ IsCompl I J ∧
      IsTwoSidedIdeal (loopProductWith σ) I ∧ IsTwoSidedIdeal (loopProductWith σ) J

/-- Proposition `prop:char2-no-splitting` for `L = Q_n` and for
`L = Q_n * Q_m` (`n, m ≥ 1`), over every field `K` of characteristic two. -/
abbrev CharTwoNoSplitting (K : Type u) [Field K] : Prop :=
  ringChar K = 2 →
    (∀ n : ℕ, 1 ≤ n →
      (∀ x : LoopCoordinates K n,
        IsAlgebraCentral (loopProduct n) (loopProduct n x x) ∧
        (∀ a b : Bracketing, a.leaves = b.leaves →
          a.eval (loopProduct n) x = b.eval (loopProduct n) x) ∧
        loopProduct n (loopProduct n x x) (loopProduct n x x) = augmentation x ^ 4 • loopUnit n) ∧
      (∀ e : LoopCoordinates K n, loopProduct n e e = e → e = 0 ∨ e = loopUnit n) ∧
      ¬ ∃ I J : Submodule K (LoopCoordinates K n), I ≠ ⊥ ∧ J ≠ ⊥ ∧ IsCompl I J ∧
        IsTwoSidedIdeal (loopProduct n) I ∧ IsTwoSidedIdeal (loopProduct n) J) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (∀ x : CentralLoopCoordinates K n m,
        IsAlgebraCentral (centralLoopProduct n m) (centralLoopProduct n m x x) ∧
        (∀ a b : Bracketing, a.leaves = b.leaves →
          a.eval (centralLoopProduct n m) x = b.eval (centralLoopProduct n m) x) ∧
        centralLoopProduct n m (centralLoopProduct n m x x) (centralLoopProduct n m x x) =
          augmentation x ^ 4 • loopUnit (n + m)) ∧
      (∀ e : CentralLoopCoordinates K n m, centralLoopProduct n m e e = e →
        e = 0 ∨ e = loopUnit (n + m)) ∧
      ¬ ∃ I J : Submodule K (CentralLoopCoordinates K n m), I ≠ ⊥ ∧ J ≠ ⊥ ∧ IsCompl I J ∧
        IsTwoSidedIdeal (centralLoopProduct n m) I ∧ IsTwoSidedIdeal (centralLoopProduct n m) J)

end Statements
end MachineProofs.LoopAlgebras

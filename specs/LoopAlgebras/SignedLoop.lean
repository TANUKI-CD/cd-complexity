module

public import specs.LoopAlgebras.Basic
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The signed loop, its central sign subloop and the XOR quotient

Source: `sources/quasilinear-loop-algebras/main.tex`, Definition
`def:CD-loop` and the first paragraph of the proof of Theorem
`thm:decomposition`: `H={±1}` is a central normal subloop and
`Q_n/H≅C₂^n`. SignedIndex is already identified injectively with
the actual signed integer Cayley–Dickson basis in Basic.

Here the loop laws are explicit: a two-sided identity and unique
solutions of left and right multiplication equations. Associativity
is not assumed. Centrality includes commutation and all three
nucleus identities. Normality is witnessed by a congruence for
multiplication and both divisions whose identity class is `H`.
The quotient is constructed as that actual setoid quotient, and
its product is proved to be the product induced by signedMultiply.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

/-- The all-zero word, the identity of the XOR index group. -/
def indexZero (n : ℕ) : Index n := fun _ => false

/-- The sign element `(-1)^s` of the actual signed basis loop. -/
def signedSign (n : ℕ) (s : Bool) : SignedIndex n := (s, indexZero n)

/-- The multiplicative identity `1=e_0`. -/
def signedOne (n : ℕ) : SignedIndex n := signedSign n false

/-- The source's subloop `H={1,-1}`, as a subset of the signed
integer basis. The sign bit remains distinct in every coefficient ring. -/
def signSubloop (n : ℕ) : Set (SignedIndex n) := {a | a.2 = indexZero n}

/-- The explicit solution `b=a\c` of `a*b=c`. The XOR index
is forced first, and then the sign bit is forced by the twist. -/
def signedLeftDivide (n : ℕ) (a c : SignedIndex n) : SignedIndex n :=
  let q := xorIndex a.2 c.2
  (Bool.xor (Bool.xor a.1 c.1) (twist n a.2 q), q)

/-- The explicit solution `a=c/b` of `a*b=c`. -/
def signedRightDivide (n : ℕ) (c b : SignedIndex n) : SignedIndex n :=
  let p := xorIndex c.2 b.2
  (Bool.xor (Bool.xor c.1 b.1) (twist n p b.2), p)

/-- Congruence identifying exactly the two signed elements
with the same unsigned index. Its classes will be the `H` cosets. -/
def signCongruence (n : ℕ) : Setoid (SignedIndex n) where
  r a b := a.2 = b.2
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

/-- The actual quotient set `Q_n/H`. -/
abbrev SignQuotient (n : ℕ) := Quotient (signCongruence n)

/-- The unsigned index of a quotient class, well-defined by
the definition of the congruence. -/
def signQuotientIndex (n : ℕ) : SignQuotient n → Index n :=
  Quotient.lift (fun a => a.2) (fun _ _ h => h)

/-- The class represented by the positive signed basis element. -/
def signQuotientClass (n : ℕ) (p : Index n) : SignQuotient n := Quotient.mk (signCongruence n) (false, p)

/-- The quotient product in canonical unsigned coordinates.
Its agreement with the product of arbitrary representatives
is a statement below, not an assumed quotient multiplication law. -/
def signQuotientProduct (n : ℕ) (x y : SignQuotient n) : SignQuotient n :=
  signQuotientClass n (xorIndex (signQuotientIndex n x) (signQuotientIndex n y))

namespace Statements

/-- Associativity of the elementary abelian index group. -/
abbrev XorIndexAssociative : Prop := ∀ (n : ℕ) (p q r : Index n),
  xorIndex (xorIndex p q) r = xorIndex p (xorIndex q r)

/-- Its identity is the zero word on both sides. -/
abbrev XorIndexZero : Prop := ∀ (n : ℕ) (p : Index n),
  xorIndex (indexZero n) p = p ∧ xorIndex p (indexZero n) = p

/-- Every index has order at most two. -/
abbrev XorIndexSelf : Prop := ∀ (n : ℕ) (p : Index n), xorIndex p p = indexZero n

/-- The two coordinate cancellations used to solve division. -/
abbrev XorIndexCancel : Prop := ∀ (n : ℕ) (p q : Index n),
  xorIndex p (xorIndex p q) = q ∧ xorIndex (xorIndex p q) q = p

/-- The whole-unit index has positive conjugation sign. -/
abbrev ConjugationSignZero : Prop := ∀ n : ℕ, conjugationSign (indexZero n) = false

/-- Multiplication by the whole-unit basis has no twist sign. -/
abbrev TwistIndexZero : Prop := ∀ (n : ℕ) (p : Index n),
  twist n (indexZero n) p = false ∧ twist n p (indexZero n) = false

/-- Left and right multiplication by `(-1)^s` change only
the sign bit of the other signed basis element. -/
abbrev SignedSignProducts : Prop := ∀ (n : ℕ) (s : Bool) (a : SignedIndex n),
  signedMultiply n (signedSign n s) a = (Bool.xor s a.1, a.2) ∧
  signedMultiply n a (signedSign n s) = (Bool.xor a.1 s, a.2)

/-- The signed whole-unit basis element is a two-sided identity. -/
abbrev SignedOneIdentity : Prop := ∀ (n : ℕ) (a : SignedIndex n),
  signedMultiply n (signedOne n) a = a ∧ signedMultiply n a (signedOne n) = a

/-- The two explicit divisions solve their multiplication equations. -/
abbrev SignedDivisionProducts : Prop := ∀ (n : ℕ) (a b c : SignedIndex n),
  signedMultiply n a (signedLeftDivide n a c) = c ∧
  signedMultiply n (signedRightDivide n c b) b = c

/-- Dividing a product by either fixed factor recovers the other.
These identities also prove uniqueness of division solutions. -/
abbrev SignedDivisionCancel : Prop := ∀ (n : ℕ) (a b : SignedIndex n),
  signedLeftDivide n a (signedMultiply n a b) = b ∧
  signedRightDivide n (signedMultiply n a b) b = a

/-- Definition `def:CD-loop`: the signed basis multiplication
really is a loop, with both identity laws and unique solutions
of all left and right multiplication equations. -/
abbrev SignedLoopLaws : Prop := ∀ n : ℕ,
  (∀ a : SignedIndex n, signedMultiply n (signedOne n) a = a ∧ signedMultiply n a (signedOne n) = a) ∧
  (∀ a c : SignedIndex n, ∃! b, signedMultiply n a b = c) ∧
  (∀ b c : SignedIndex n, ∃! a, signedMultiply n a b = c)

/-- The source's two sign elements multiply by the two-element
sign group law; each is its own inverse. -/
abbrev SignedSignMultiplication : Prop := ∀ (n : ℕ) (s t : Bool),
  signedMultiply n (signedSign n s) (signedSign n t) = signedSign n (Bool.xor s t)

/-- Both signs form a subloop, including closure under both
loop division operations, not just under multiplication. -/
abbrev SignSubloopClosed : Prop := ∀ n : ℕ,
  signedOne n ∈ signSubloop n ∧ ∀ h k : SignedIndex n, h ∈ signSubloop n → k ∈ signSubloop n →
    signedMultiply n h k ∈ signSubloop n ∧ signedLeftDivide n h k ∈ signSubloop n ∧ signedRightDivide n h k ∈ signSubloop n

/-- The subgroup `H` has exactly two elements as a subset
of the formal signed integer basis, independently of `R`. -/
abbrev SignSubloopCard : Prop := ∀ n : ℕ, Nat.card {a : SignedIndex n // a ∈ signSubloop n} = 2

/-- Centrality includes commutation and the left, middle and
right nucleus laws required for a nonassociative loop. -/
abbrev SignSubloopCentral : Prop := ∀ (n : ℕ) (h : SignedIndex n), h ∈ signSubloop n →
  ∀ a b : SignedIndex n,
    signedMultiply n h a = signedMultiply n a h ∧
    signedMultiply n (signedMultiply n h a) b = signedMultiply n h (signedMultiply n a b) ∧
    signedMultiply n (signedMultiply n a h) b = signedMultiply n a (signedMultiply n h b) ∧
    signedMultiply n (signedMultiply n a b) h = signedMultiply n a (signedMultiply n b h)

/-- The quotient relation respects the actual loop product. -/
abbrev SignCongruenceMultiplication : Prop := ∀ (n : ℕ) (a a' b b' : SignedIndex n),
  (signCongruence n).r a a' → (signCongruence n).r b b' →
    (signCongruence n).r (signedMultiply n a b) (signedMultiply n a' b')

/-- The same congruence respects both actual division operations. -/
abbrev SignCongruenceDivisions : Prop := ∀ (n : ℕ) (a a' b b' : SignedIndex n),
  (signCongruence n).r a a' → (signCongruence n).r b b' →
    (signCongruence n).r (signedLeftDivide n a b) (signedLeftDivide n a' b') ∧
    (signCongruence n).r (signedRightDivide n a b) (signedRightDivide n a' b')

/-- Its classes are exactly the two-element `H` cosets. -/
abbrev SignCosetDescription : Prop := ∀ (n : ℕ) (a b : SignedIndex n),
  (signCongruence n).r a b ↔ ∃ s : Bool, b = signedMultiply n (signedSign n s) a

/-- Normality in the loop sense: `H` is the identity class of
a congruence for product and both divisions. Together with the
coset description above this is the source's quotient by `H`. -/
abbrev SignSubloopNormal : Prop := ∀ n : ℕ, ∃ c : Setoid (SignedIndex n),
  (∀ a : SignedIndex n, a ∈ signSubloop n ↔ c.r a (signedOne n)) ∧
  (∀ a a' b b', c.r a a' → c.r b b' → c.r (signedMultiply n a b) (signedMultiply n a' b')) ∧
  (∀ a a' b b', c.r a a' → c.r b b' →
    c.r (signedLeftDivide n a b) (signedLeftDivide n a' b') ∧
    c.r (signedRightDivide n a b) (signedRightDivide n a' b'))

/-- Actual quotient equality is exactly equality of unsigned indices. -/
abbrev SignQuotientEquality : Prop := ∀ (n : ℕ) (a b : SignedIndex n),
  Quotient.mk (signCongruence n) a = Quotient.mk (signCongruence n) b ↔ a.2 = b.2

/-- Canonical index and class maps are mutually inverse. -/
abbrev SignQuotientIndexInverse : Prop := ∀ n : ℕ,
  (∀ x : SignQuotient n, signQuotientClass n (signQuotientIndex n x) = x) ∧
  (∀ p : Index n, signQuotientIndex n (signQuotientClass n p) = p)

/-- The quotient product is the product of arbitrary original
signed-loop representatives; it does not depend on their signs. -/
abbrev SignQuotientMultiply : Prop := ∀ (n : ℕ) (a b : SignedIndex n),
  signQuotientProduct n (Quotient.mk (signCongruence n) a) (Quotient.mk (signCongruence n) b) =
    Quotient.mk (signCongruence n) (signedMultiply n a b)

/-- The literal source isomorphism `Q_n/H≅C₂^n`, preserving
the induced quotient product and the identity class. -/
abbrev SignQuotientEquivalence : Prop := ∀ n : ℕ, ∃ e : SignQuotient n ≃ Index n,
  (∀ a : SignedIndex n, e (Quotient.mk (signCongruence n) a) = a.2) ∧
  e (Quotient.mk (signCongruence n) (signedOne n)) = indexZero n ∧
  ∀ x y : SignQuotient n, e (signQuotientProduct n x y) = xorIndex (e x) (e y)

/-- The two abstract sign elements are exactly `±1` in the
integer Cayley–Dickson algebra used to define the loop. -/
abbrev SignedSignInterpretation : Prop := ∀ (n : ℕ) (s : Bool),
  integerSignedBasis n (signedSign n s) =
    if s then -CayleyDickson.scalar n (1 : ℤ) else CayleyDickson.scalar n (1 : ℤ)

end Statements
end MachineProofs.LoopAlgebras

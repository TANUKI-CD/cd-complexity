module

public import specs.LoopAlgebras.SignedLoop
public import specs.LoopAlgebras.Structure
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# The loop presentations in the n=4 historical comparison

Source: `sources/quasilinear-loop-algebras/main.tex`, the final sentence
of the proof of `thm:decomposition`. Here Q₄ means that paper's Qₙ with
n=4; it has 32 signed basis elements in the 16-dimensional algebra A₄.

De Barros–Juriaans (1996), printed p. 198/PDF p. 10, defines M(L,*,s)
by three doubling rules, and Proposition 6.6(i), printed p. 204/PDF p. 16,
uses L=M₁₆(Q). De Barros–Milies, *Loop Algebras of Code Loops*,
RT-MAT 21-94, printed p. 2/PDF p. 3, gives the latter presentation
explicitly: double the quaternion group of order eight, use inversion
as *, and set the new generator's square to s=a².
The preserved primary sources are
`sources/literature/DeBarrosMilies1994/paper.pdf` and
`sources/literature/DeBarrosJuriaans1996/paper.pdf`.

The definitions below retain those presentations before identifying
them with signed integer Cayley–Dickson basis loops. No identification
with Q₃ or Q₄ is assumed in their multiplication definitions.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

universe u

/-- Both cited doubling constructions: `(false,g)` denotes g and
`(true,g)` denotes gu. The last rule is s(h*)g; `negative` is left
multiplication by s, supplied explicitly for each source loop below. -/
def literatureDoublingProduct {A : Type} (mul : A → A → A)
    (star negative : A → A) (x y : Bool × A) : Bool × A :=
  match x.1, y.1 with
  | false, false => (false, mul x.2 y.2)
  | false, true => (true, mul y.2 x.2)
  | true, false => (true, mul x.2 (star y.2))
  | true, true => (false, negative (mul (star y.2) x.2))

/-- Negating a signed integer basis element changes only its sign. -/
def signedNegative (n : ℕ) (a : SignedIndex n) : SignedIndex n := (!a.1, a.2)

/-- The conjugate of a signed basis element: fix ±1 and negate
every signed basis element whose unsigned index is nonzero. -/
def signedConjugate (n : ℕ) (a : SignedIndex n) : SignedIndex n :=
  (Bool.xor a.1 (conjugationSign a.2), a.2)

/-- Identify g and gu with the lower and upper signed basis halves.
The added bit is an unsigned basis bit; it is separate from the sign. -/
def signedDoublingMap (n : ℕ) (a : Bool × SignedIndex n) : SignedIndex (n + 1) :=
  (a.2.1, Fin.cons a.1 a.2.2)

/-- The explicit inverse reads the new unsigned bit and retains
the sign and the remaining unsigned bits. -/
def signedDoublingInverse (n : ℕ) (a : SignedIndex (n + 1)) : Bool × SignedIndex n :=
  (a.2 0, (a.1, Fin.tail a.2))

/-- The source's s=a² is the nonidentity central involution in Q. -/
def literatureQuaternionSign : QuaternionGroup 2 := QuaternionGroup.a 2

/-- Q's eight elements mapped to ±1,±i,±j,±k. Mathlib writes
`xa r` for j i^r, so its odd exponents have the opposite k sign. -/
def literatureQuaternionMap : QuaternionGroup 2 → SignedIndex 2
  | QuaternionGroup.a r =>
      (decide (2 ≤ r.val), ![false, decide (r.val % 2 = 1)])
  | QuaternionGroup.xa r =>
      (Bool.xor (decide (2 ≤ r.val)) (decide (r.val % 2 = 1)),
        ![true, decide (r.val % 2 = 1)])

/-- M₁₆(Q)=Q∪Qu, before any coordinate identification. -/
abbrev LiteratureOctonionLoop := Bool × QuaternionGroup 2

/-- The three printed rules for M₁₆(Q), with u²=s and h*=h⁻¹. -/
def literatureOctonionProduct : LiteratureOctonionLoop → LiteratureOctonionLoop → LiteratureOctonionLoop :=
  literatureDoublingProduct (· * ·) (·⁻¹) (literatureQuaternionSign * ·)

/-- The old element s in the lower half of M₁₆(Q). -/
def literatureOctonionSign : LiteratureOctonionLoop := (false, literatureQuaternionSign)

/-- The natural involution used in the 1996 construction: fix the
central elements 1,s and multiply every other element by s. The
center description is proved below, rather than assumed. -/
def literatureOctonionStar (a : LiteratureOctonionLoop) : LiteratureOctonionLoop :=
  if a = (false, 1) ∨ a = literatureOctonionSign then a
  else literatureOctonionProduct literatureOctonionSign a

/-- The concrete map from the source's M₁₆(Q) to Q₃. -/
def literatureOctonionMap (a : LiteratureOctonionLoop) : SignedIndex 3 :=
  signedDoublingMap 2 (a.1, literatureQuaternionMap a.2)

/-- Proposition 6.6(i)'s M₁=M(M₁₆(Q),*,s), before identifying
it with the signed basis of A₄. It is the disjoint union L∪Lv. -/
abbrev LiteratureFlexibleLoop := Bool × LiteratureOctonionLoop

/-- The 1996 multiplication rules, with v²=s. The central s
acts by the original M₁₆(Q) multiplication in the last rule. -/
def literatureFlexibleProduct : LiteratureFlexibleLoop → LiteratureFlexibleLoop → LiteratureFlexibleLoop :=
  literatureDoublingProduct literatureOctonionProduct literatureOctonionStar
    (literatureOctonionProduct literatureOctonionSign)

/-- The explicit basis map from the 1996 paper's M₁ to Q₄. -/
def literatureFlexibleMap (a : LiteratureFlexibleLoop) : SignedIndex 4 :=
  signedDoublingMap 3 (a.1, literatureOctonionMap a.2)

/-- Proposition 6.6(i)'s actual loop algebra R[M₁]: the free
coefficient module on M₁ with its multiplication extended bilinearly. -/
def literatureFlexibleAlgebraProduct {R : Type u} [CommRing R]
    (x y : LiteratureFlexibleLoop → R) : LiteratureFlexibleLoop → R :=
  fun k => ∑ a : LiteratureFlexibleLoop, ∑ b : LiteratureFlexibleLoop,
    if literatureFlexibleProduct a b = k then x a * y b else 0

namespace Statements

/-- Reading and adjoining a doubled basis bit are inverse maps. -/
abbrev SignedDoublingInverse : Prop := ∀ n : ℕ,
  Function.LeftInverse (signedDoublingInverse n) (signedDoublingMap n) ∧
  Function.RightInverse (signedDoublingInverse n) (signedDoublingMap n)

/-- The printed doubling rules agree with the actual signed-XOR
product in every dimension, including both sign bits. -/
abbrev SignedDoublingMultiplication : Prop := ∀ (n : ℕ) (a b : Bool × SignedIndex n),
  signedDoublingMap n
    (literatureDoublingProduct (signedMultiply n) (signedConjugate n) (signedNegative n) a b) =
    signedMultiply (n + 1) (signedDoublingMap n a) (signedDoublingMap n b)

/-- The source quaternion group is exactly the signed basis Q₂;
its unit, central involution, multiplication and inversion all match. -/
abbrev LiteratureQuaternionPresentation : Prop :=
  Function.Bijective literatureQuaternionMap ∧
  literatureQuaternionMap 1 = signedOne 2 ∧
  literatureQuaternionMap literatureQuaternionSign = signedSign 2 true ∧
  (∀ a b, literatureQuaternionMap (a * b) =
    signedMultiply 2 (literatureQuaternionMap a) (literatureQuaternionMap b)) ∧
  (∀ a, literatureQuaternionMap a⁻¹ = signedConjugate 2 (literatureQuaternionMap a))

/-- The first doubling is Q₃, with the actual source involution
and distinguished elements carried to conjugation and ±1. -/
abbrev LiteratureOctonionPresentation : Prop :=
  Function.Bijective literatureOctonionMap ∧
  literatureOctonionMap (false, 1) = signedOne 3 ∧
  literatureOctonionMap literatureOctonionSign = signedSign 3 true ∧
  (∀ a b, literatureOctonionMap (literatureOctonionProduct a b) =
    signedMultiply 3 (literatureOctonionMap a) (literatureOctonionMap b)) ∧
  (∀ a, literatureOctonionMap (literatureOctonionStar a) =
    signedConjugate 3 (literatureOctonionMap a))

/-- The commutant of M₁₆(Q) consists exactly of 1 and s. -/
abbrev LiteratureOctonionCommutant : Prop := ∀ a : LiteratureOctonionLoop,
  (∀ b, literatureOctonionProduct a b = literatureOctonionProduct b a) ↔
    a = (false, 1) ∨ a = literatureOctonionSign

/-- Its associative center is the same set. This includes all
three nuclear associativity conditions from the cited definition. -/
abbrev LiteratureOctonionCenter : Prop := ∀ a : LiteratureOctonionLoop,
  ((∀ b, literatureOctonionProduct a b = literatureOctonionProduct b a) ∧
    ∀ b c,
      literatureOctonionProduct (literatureOctonionProduct a b) c =
        literatureOctonionProduct a (literatureOctonionProduct b c) ∧
      literatureOctonionProduct (literatureOctonionProduct b a) c =
        literatureOctonionProduct b (literatureOctonionProduct a c) ∧
      literatureOctonionProduct (literatureOctonionProduct b c) a =
        literatureOctonionProduct b (literatureOctonionProduct c a)) ↔
    a = (false, 1) ∨ a = literatureOctonionSign

/-- The exact loop-presentation identification required by the
historical n=4 comparison: M₁ is isomorphic to Q₄. Bijectivity
and preservation of every actual product are both conclusions. -/
abbrev LiteratureFlexiblePresentation : Prop :=
  Function.Bijective literatureFlexibleMap ∧
  literatureFlexibleMap (false, (false, 1)) = signedOne 4 ∧
  ∀ a b, literatureFlexibleMap (literatureFlexibleProduct a b) =
    signedMultiply 4 (literatureFlexibleMap a) (literatureFlexibleMap b)

variable {R : Type u} [CommRing R]

/-- Linear extension of the proved basis identification, carrying
the actual R[M₁] product to the actual R[Q₄] product. The evaluation
formula specifies where every original source coefficient goes. -/
abbrev LiteratureFlexibleAlgebraEquivalence : Prop :=
  ∃ e : (LiteratureFlexibleLoop → R) ≃ₗ[R] LoopCoordinates R 4,
    (∀ x a, e x (literatureFlexibleMap a) = x a) ∧
    ∀ x y, e (literatureFlexibleAlgebraProduct x y) = loopProduct 4 (e x) (e y)

/-- Proposition 6.6(i): R[M₁] ≅ R¹⁶ ⊕ A₄(R). The source's
field/characteristic hypothesis is generalized to a commutative ring
with an explicit inverse of two. The first component has pointwise
multiplication; the second is the standard four-step Cayley–Dickson
product, D(R,−1,−1,−1,−1) in the source's notation and its printed
doubling formula on p. 193/PDF p. 5. No assertion about part (ii)
or any other R.F. loop is included here. -/
abbrev DeBarrosJuriaansProposition66i : Prop := ∀ half : R,
  half * 2 = 1 →
    ∃ e : (LiteratureFlexibleLoop → R) ≃ₗ[R]
        (CayleyDickson.Coordinates R 4 × CayleyDickson.Coordinates R 4),
      ∀ x y, e (literatureFlexibleAlgebraProduct x y) =
        (coordinateProduct 4 (e x).1 (e y).1,
          CayleyDickson.multiply (fun _ => (-1 : R)) 4 (e x).2 (e y).2)

/-- The literal field hypothesis in Proposition 6.6(i). In a field,
`(2 : K) ≠ 0` expresses characteristic different from two. The
inverse of two is supplied by the proof, without an extra premise. -/
abbrev DeBarrosJuriaansProposition66iField (K : Type u) [Field K] : Prop :=
  (2 : K) ≠ 0 →
    ∃ e : (LiteratureFlexibleLoop → K) ≃ₗ[K]
        (CayleyDickson.Coordinates K 4 × CayleyDickson.Coordinates K 4),
      ∀ x y, e (literatureFlexibleAlgebraProduct x y) =
        (coordinateProduct 4 (e x).1 (e y).1,
          CayleyDickson.multiply (fun _ => (-1 : K)) 4 (e x).2 (e y).2)

end Statements
end MachineProofs.LoopAlgebras

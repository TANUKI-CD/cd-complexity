module

public import specs.LoopAlgebras.Structure

/-!
# Basis, bilinearity and units of the source loop algebra

Source: `sources/quasilinear-loop-algebras/main.tex`, the Definition
of Cayley–Dickson loops and loop algebras in Section 3 (`[a][b]=[ab]`,
extended bilinearly), Theorem
`thm:decomposition` as an isomorphism of unital `R`-algebras,
and the Hadamard isomorphism used in Algorithm `alg:loop`.
The products here remain the actual coordinate products, without
an associativity hypothesis on `R[Q_n]` or `A_n(R)`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

universe u
variable {R : Type u} [CommRing R]

/-- The formal loop-algebra basis vector `[a]`. -/
def loopBasis (n : ℕ) (a : SignedIndex n) : LoopCoordinates R n := Pi.single a 1

/-- The source's multiplicative identity `[1]`. -/
def loopUnit (n : ℕ) : LoopCoordinates R n := loopBasis n (signedOne n)

namespace Statements

/-- Every loop-algebra vector is its finite basis expansion. -/
abbrev LoopBasisExpansion : Prop := ∀ (n : ℕ) (x : LoopCoordinates R n),
  (∑ a : SignedIndex n, x a • loopBasis n a) = x

/-- The literal defining basis rule `[a][b]=[ab]`. -/
abbrev LoopBasisProduct : Prop := ∀ (n : ℕ) (a b : SignedIndex n),
  loopProduct (R := R) n (loopBasis n a) (loopBasis n b) = loopBasis n (signedMultiply n a b)

/-- Bilinearity in both additive arguments, as required by the
Definition of Cayley–Dickson loop algebras and the source algebra
identifications. -/
abbrev LoopProductAdd : Prop := ∀ (n : ℕ) (x y z : LoopCoordinates R n),
  loopProduct n (x + y) z = loopProduct n x z + loopProduct n y z ∧
  loopProduct n x (y + z) = loopProduct n x y + loopProduct n x z

/-- The two scalar-linearity laws over the original ring `R`. -/
abbrev LoopProductSMul : Prop := ∀ (n : ℕ) (r : R) (x y : LoopCoordinates R n),
  loopProduct n (r • x) y = r • loopProduct n x y ∧ loopProduct n x (r • y) = r • loopProduct n x y

/-- The identity of the signed loop gives a two-sided identity
of its actual loop-algebra product. -/
abbrev LoopProductUnit : Prop := ∀ (n : ℕ) (x : LoopCoordinates R n),
  loopProduct n (loopUnit n) x = x ∧ loopProduct n x (loopUnit n) = x

/-- The quotient map forgets the sign of a formal basis element;
evaluation retains that sign in the Cayley–Dickson basis. -/
abbrev LoopBasisProjections : Prop := ∀ (n : ℕ) (a : SignedIndex n),
  quotientCoordinates (loopBasis n a) = coefficientBasis R n a.2 ∧
  evaluationCoordinates (loopBasis n a) = signCoefficient R a.1 • coefficientBasis R n a.2

/-- The whole-unit standard basis vector is the scalar one. -/
abbrev CoefficientBasisZero : Prop := ∀ n : ℕ,
  coefficientBasis R n (indexZero n) = CayleyDickson.scalar n 1

/-- The Hadamard image of the group-algebra identity is the
pointwise identity vector, as required for its unital isomorphism. -/
abbrev HadamardUnit : Prop := ∀ n : ℕ, hadamard n (coefficientBasis R n (indexZero n)) = fun _ => 1

/-- Both source decomposition maps preserve units: `(κ,ε)`
sends `[1]` to the two scalar units, and the diagonalized first
component sends it to the pointwise unit in `R^N`. -/
abbrev LoopDecompositionUnits : Prop := ∀ n : ℕ,
  quotientCoordinates (loopUnit (R := R) n) = CayleyDickson.scalar n 1 ∧
  evaluationCoordinates (loopUnit (R := R) n) = CayleyDickson.scalar n 1 ∧
  hadamard n (quotientCoordinates (loopUnit (R := R) n)) = fun _ => 1

end Statements
end MachineProofs.LoopAlgebras

module

public import specs.«2609.11588».Coefficients
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Module.BigOperators

/-!
# Finite coordinate representations for the coefficient algebra

Source: `sources/2609.11588/main.tex`, Section 3.1, equation
`eq:coefficient-decomposition`, and the paragraph "Arithmetic in S"
in the proof of Theorem `thm:arithmetic`.

The chosen generators need not be a basis. Representations may be
nonunique, and the section choosing representations is not asserted
to be linear. Only fixed constants and generator products are passed
through that section. Variable coordinate vectors are processed using
the explicit linear and bilinear formulas below.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Section 3.1's `d` chosen generators `ζᵢ` and a choice of coordinate
representation of each fixed element. The reconstruction law, rather
than linear independence, is the required finite-module property. -/
structure CoefficientModel (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] where
  dimension : ℕ
  dimension_pos : 0 < dimension
  generator : Fin dimension → S
  represent : S → (Fin dimension → R)
  represent_correct : ∀ s : S, Fintype.linearCombination R generator (represent s) = s

/-- Equation `eq:coefficient-decomposition`: the coordinate decoding
map `θ(a)=∑ᵢaᵢζᵢ`. It is linear even if the chosen section is not. -/
def coefficientDecode (model : CoefficientModel R S) : (Fin model.dimension → R) →ₗ[R] S :=
  Fintype.linearCombination R model.generator

/-- Fixed matrix reconstruction: decode each fixed vector `vᵢ`,
multiply its chosen coordinates by the variable weight `aᵢ`, and sum.
Every multiplication here has a fixed coefficient as one operand. -/
def coefficientLinearCombination (model : CoefficientModel R S) {κ : Type w} [Fintype κ]
    (vectors : κ → S) (weights : κ → R) : Fin model.dimension → R :=
  fun h => ∑ i, weights i * model.represent (vectors i) h

/-- The `d²` input-dependent products in the always-available naive
coefficient formula. Each has one coordinate from each input. -/
def coefficientProducts (model : CoefficientModel R S)
    (a b : Fin model.dimension → R) : (Fin model.dimension × Fin model.dimension) → R :=
  fun ij => a ij.1 * b ij.2

/-- The chosen multiplication table `tᵢⱼₕ` in the arithmetic-count proof. -/
def coefficientTable (model : CoefficientModel R S)
    (i j h : Fin model.dimension) : R :=
  model.represent (model.generator i * model.generator j) h

/-- Coefficient multiplication: first compute the `d²` products, then
apply the fixed multiplication table once to each output coordinate.
The section is applied only to fixed generator products. -/
def coefficientProduct (model : CoefficientModel R S)
    (a b : Fin model.dimension → R) : Fin model.dimension → R :=
  coefficientLinearCombination model (fun ij : Fin model.dimension × Fin model.dimension =>
    model.generator ij.1 * model.generator ij.2) (coefficientProducts model a b)

/-- Multiplication by one fixed element of `S`, represented as a
fixed `d`-by-`d` matrix over `R`. -/
def coefficientFixedMultiply (model : CoefficientModel R S) (c : S)
    (a : Fin model.dimension → R) : Fin model.dimension → R :=
  coefficientLinearCombination model (fun i => c * model.generator i) a

/-- Include a variable base-ring coefficient through the fixed
coordinate representation of the algebra unit. -/
def coefficientInclude (model : CoefficientModel R S) (r : R) : Fin model.dimension → R :=
  fun h => r * model.represent 1 h

/-- Recover a base-ring coefficient by the fixed linear form with
weights `π(ζᵢ)`, as in the arithmetic-count proof. -/
def coefficientProjection (model : CoefficientModel R S) (π : S →ₗ[R] R)
    (a : Fin model.dimension → R) : R :=
  ∑ i, a i * π (model.generator i)

namespace Statements

/-- Every finite coefficient algebra admits a positive-size model;
this does not require freeness or a basis. -/
abbrev CoefficientModelExists [Module.Finite R S] : Prop := Nonempty (CoefficientModel R S)

/-- The selected fixed coordinate representation decodes to its element. -/
abbrev DecodeRepresentation : Prop := ∀ (model : CoefficientModel R S) (s : S),
  coefficientDecode model (model.represent s) = s

/-- Coordinatewise addition represents addition in the coefficient algebra. -/
abbrev DecodeAdd : Prop := ∀ (model : CoefficientModel R S) (a b : Fin model.dimension → R),
  coefficientDecode model (a + b) = coefficientDecode model a + coefficientDecode model b

/-- Coordinatewise subtraction represents subtraction in the coefficient algebra. -/
abbrev DecodeSub : Prop := ∀ (model : CoefficientModel R S) (a b : Fin model.dimension → R),
  coefficientDecode model (a - b) = coefficientDecode model a - coefficientDecode model b

/-- Fixed base-ring scaling of coordinate vectors is decoded linearly. -/
abbrev DecodeSMul : Prop := ∀ (model : CoefficientModel R S) (r : R) (a : Fin model.dimension → R),
  coefficientDecode model (r • a) = r • coefficientDecode model a

/-- Fixed matrix reconstruction commutes with decoding. This is the
common correctness step for fixed multiplication and table reconstruction. -/
abbrev DecodeLinearCombination {κ : Type w} [Fintype κ] : Prop :=
  ∀ (model : CoefficientModel R S) (vectors : κ → S) (weights : κ → R),
    coefficientDecode model (coefficientLinearCombination model vectors weights) =
      ∑ i, weights i • vectors i

/-- The naive `β_S=d²` instance of equation `eq:coefficient-decomposition`. -/
abbrev CoefficientDecomposition : Prop := ∀ (model : CoefficientModel R S)
  (a b : Fin model.dimension → R),
  coefficientDecode model a * coefficientDecode model b =
    ∑ ij : Fin model.dimension × Fin model.dimension,
      coefficientProducts model a b ij • (model.generator ij.1 * model.generator ij.2)

/-- The explicit table formula computes multiplication in `S` on
all coordinate representatives, whether or not representations are unique. -/
abbrev DecodeProduct : Prop := ∀ (model : CoefficientModel R S)
  (a b : Fin model.dimension → R),
  coefficientDecode model (coefficientProduct model a b) =
    coefficientDecode model a * coefficientDecode model b

/-- The fixed-matrix formula represents multiplication by its fixed element. -/
abbrev DecodeFixedMultiply : Prop := ∀ (model : CoefficientModel R S) (c : S)
  (a : Fin model.dimension → R),
  coefficientDecode model (coefficientFixedMultiply model c a) = c * coefficientDecode model a

/-- The unit representation includes every variable coefficient from `R`. -/
abbrev DecodeInclude : Prop := ∀ (model : CoefficientModel R S) (r : R),
  coefficientDecode model (coefficientInclude model r) = algebraMap R S r

/-- The specified base-ring recovery formula applies `π` to the
decoded element, so it is independent of the chosen representative. -/
abbrev ProjectionDecode : Prop := ∀ (model : CoefficientModel R S) (π : S →ₗ[R] R)
  (a : Fin model.dimension → R),
  coefficientProjection model π a = π (coefficientDecode model a)

/-- Each of the naive coefficient formula's variable products is
the product of fixed linear coordinate forms in the separate inputs. -/
abbrev CoefficientProductsSeparated : Prop := ∀ (model : CoefficientModel R S)
  (ij : Fin model.dimension × Fin model.dimension),
  ∃ L M : (Fin model.dimension → R) →ₗ[R] R, ∀ a b : Fin model.dimension → R,
    coefficientProducts model a b ij = L a * M b

/-- The always-available coefficient formula has `1≤β_S=d²`,
including when the coefficient algebra is a trivial ring. -/
abbrev CoefficientProductCount : Prop := ∀ model : CoefficientModel R S,
  Fintype.card (Fin model.dimension × Fin model.dimension) = model.dimension ^ 2 ∧
    1 ≤ model.dimension ^ 2

end Statements
end MachineProofs.CayleyDickson

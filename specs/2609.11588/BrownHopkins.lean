module

public import specs.«2609.11588».CoordinateModules
public import Mathlib.Analysis.Complex.Basic

/-!
# Matrix coordinates and the Brown–Hopkins trace convention

Source: Hopkins's contribution to the 1992 Oberwolfach report on Jordan
algebras, printed/PDF pages 7–8, preserved in
`sources/literature/Hopkins1992Oberwolfach/paper.pdf`. Page 8 displays
the product on J(S,B), then describes iteration with the commutator
and the bilinear form −(1/2) trace(xy). This supplies a primary source
for the comparison in `sources/2609.11588/main.tex`, introduction and
Remark `rem:brown--hopkins`.

The matrix entries are stored as ((a,b),(α,β)): diagonal scalars first,
then the upper and lower off-diagonal vectors. Those vectors use the
actual nonunit coordinates of V_n. The matrix product includes the
source's factors −2 and +2. For comparison with the standard complex
Cayley–Dickson tower, its S product is explicitly normalized as
(1/2) ×_n = (1/4) of the coordinate commutator.

This file compares explicit coordinate and trace formulas. The precise
1995 Lemmas 3.17, 4.4 and Theorem 4.6 require their separate source review.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

/-- The source's matrix space J(S,B), with S the stored imaginary
coordinates at level n. The tuple is ((a,b),(α,β)). -/
abbrev BrownHopkinsMatrix (n : ℕ) :=
  (ℂ × ℂ) × ((NonunitIndex n → ℂ) × (NonunitIndex n → ℂ))

/-- The form B on S, using the standard tower's bilinear pairing.
Coefficients are complex bilinearly, without Hermitian conjugation. -/
def brownHopkinsForm (n : ℕ) (u v : NonunitIndex n → ℂ) : ℂ :=
  pairing (fun _ => (-1 : ℂ)) n (insertNonunit n u) (insertNonunit n v)

/-- The normalized anticommutative product on S. In the displayed
matrix rule its coefficient 2 cancels this additional factor 1/2. -/
noncomputable def brownHopkinsVectorProduct (n : ℕ) (u v : NonunitIndex n → ℂ) : NonunitIndex n → ℂ :=
  (1 / 2 : ℂ) • restrictNonunit n
    (alternating (fun _ => (-1 : ℂ)) (1 / 2) n (insertNonunit n u) (insertNonunit n v))

/-- The literal displayed product on p.8, retaining the two diagonal
terms B(α,δ), B(β,γ) and the off-diagonal coefficients −2,+2. -/
noncomputable def brownHopkinsMultiply (n : ℕ) (X Y : BrownHopkinsMatrix n) : BrownHopkinsMatrix n :=
  let a := X.1.1; let b := X.1.2; let α := X.2.1; let β := X.2.2
  let c := Y.1.1; let d := Y.1.2; let γ := Y.2.1; let δ := Y.2.2
  ((a * c + brownHopkinsForm n α δ, b * d + brownHopkinsForm n β γ),
    (a • γ + d • α - (2 : ℂ) • brownHopkinsVectorProduct n β δ,
     c • β + b • δ + (2 : ℂ) • brownHopkinsVectorProduct n α γ))

/-- The ordinary two-by-two matrix trace used in the abstract's
iteration: the sum of the two scalar diagonal entries. -/
def brownHopkinsTrace (n : ℕ) (X : BrownHopkinsMatrix n) : ℂ := X.1.1 + X.1.2

/-- The matrix unit, with diagonal entries one and off-diagonal zero. -/
def brownHopkinsUnit (n : ℕ) : BrownHopkinsMatrix n := ((1, 1), (0, 0))

/-- For x=(r+u,s+v), the explicit complex matrix coordinates are
a=r+i*s, b=r−i*s, α=−u+i*v, β=u+i*v. -/
def brownHopkinsCoordinates (n : ℕ) (x : Coordinates ℂ (n + 1)) : BrownHopkinsMatrix n :=
  ((realPart (left x) + Complex.I * realPart (right x),
    realPart (left x) - Complex.I * realPart (right x)),
   (-restrictNonunit n (left x) + Complex.I • restrictNonunit n (right x),
     restrictNonunit n (left x) + Complex.I • restrictNonunit n (right x)))

/-- Recover r=(a+b)/2, s=−i(a−b)/2, u=(β−α)/2 and
v=−i(α+β)/2, then insert the scalar and imaginary coordinates. -/
noncomputable def brownHopkinsInverse (n : ℕ) (X : BrownHopkinsMatrix n) : Coordinates ℂ (n + 1) :=
  pair
    (scalar n ((X.1.1 + X.1.2) / 2) + insertNonunit n ((1 / 2 : ℂ) • (X.2.2 - X.2.1)))
    (scalar n ((-Complex.I / 2) * (X.1.1 - X.1.2)) +
      insertNonunit n ((-Complex.I / 2) • (X.2.1 + X.2.2)))

namespace Statements

/-- The additional normalization needed for the source's coefficient
2: four times the S product is the actual coordinate commutator. -/
abbrev BrownHopkinsVectorNormalization : Prop := ∀ (n : ℕ) (u v : NonunitIndex n → ℂ),
  (4 : ℂ) • brownHopkinsVectorProduct n u v = restrictNonunit n
    (multiply (fun _ => (-1 : ℂ)) n (insertNonunit n u) (insertNonunit n v) -
     multiply (fun _ => (-1 : ℂ)) n (insertNonunit n v) (insertNonunit n u))

/-- The displayed forward and inverse coordinate formulas recover
every element of both spaces, including the n=0 imaginary base case. -/
abbrev BrownHopkinsCoordinatesInverse : Prop := ∀ n : ℕ,
  (∀ x : Coordinates ℂ (n + 1), brownHopkinsInverse n (brownHopkinsCoordinates n x) = x) ∧
  ∀ X : BrownHopkinsMatrix n, brownHopkinsCoordinates n (brownHopkinsInverse n X) = X

/-- The coordinate change is a complex-linear equivalence with
the specified inverse and matrix unit. Multiplication is addressed separately. -/
abbrev BrownHopkinsCoordinatesEquivalence : Prop := ∀ n : ℕ,
  ∃ E : Coordinates ℂ (n + 1) ≃ₗ[ℂ] BrownHopkinsMatrix n,
    (∀ x, E x = brownHopkinsCoordinates n x) ∧
    (∀ X, E.symm X = brownHopkinsInverse n X) ∧ E (unitVector (n + 1)) = brownHopkinsUnit n

/-- The source matrix trace is exactly the scalar-involution trace
2 Re(x) under these explicit coordinates. -/
abbrev BrownHopkinsTraceCoordinates : Prop := ∀ (n : ℕ) (x : Coordinates ℂ (n + 1)),
  brownHopkinsTrace n (brownHopkinsCoordinates n x) = 2 * realPart x

/-- Thus the actual matrix trace-zero space corresponds precisely
to the paper's imaginary subspace, under the specified coordinate change. -/
abbrev BrownHopkinsTraceZero : Prop := ∀ (n : ℕ) (x : Coordinates ℂ (n + 1)),
  brownHopkinsTrace n (brownHopkinsCoordinates n x) = 0 ↔ IsImaginary x

/-- Scalar–imaginary multiplication gives the real part r*s−B(u,v).
This is the diagonal calculation used to compare the two traces. -/
abbrev ProductRealPartImaginary : Prop := ∀ (μ : ℕ → ℂ) (n : ℕ) (x y : Coordinates ℂ n),
  realPart (multiply μ n x y) = realPart x * realPart y - pairing μ n (imaginaryPart x) (imaginaryPart y)

/-- The trace of the actual displayed matrix product agrees with
the scalar-involution trace of the actual Cayley–Dickson product. -/
abbrev BrownHopkinsTraceProductCoordinates : Prop := ∀ (n : ℕ) (x y : Coordinates ℂ (n + 1)),
  brownHopkinsTrace n (brownHopkinsMultiply n (brownHopkinsCoordinates n x) (brownHopkinsCoordinates n y)) =
    2 * realPart (multiply (fun _ => (-1 : ℂ)) (n + 1) x y)

/-- On the corresponding trace-zero vectors the author's literal
iteration form −(1/2) trace(xy) equals the paper's standard pairing. -/
abbrev BrownHopkinsImaginaryTraceForm : Prop := ∀ (n : ℕ) (x y : Coordinates ℂ (n + 1)),
  IsImaginary x → IsImaginary y →
    -(1 / 2 : ℂ) * brownHopkinsTrace n
      (brownHopkinsMultiply n (brownHopkinsCoordinates n x) (brownHopkinsCoordinates n y)) =
        pairing (fun _ => (-1 : ℂ)) (n + 1) x y

/-- The explicit coordinate change preserves the full matrix product,
with S normalized as (1/2) ×_n. The source's unscaled iterative
commutator input is a separate normalization question. -/
abbrev BrownHopkinsMatrixMultiplication : Prop := ∀ (n : ℕ) (x y : Coordinates ℂ (n + 1)),
  brownHopkinsCoordinates n (multiply (fun _ => (-1 : ℂ)) (n + 1) x y) =
    brownHopkinsMultiply n (brownHopkinsCoordinates n x) (brownHopkinsCoordinates n y)

/-- The normalized matrix presentation and standard complex doubled
algebra are linearly isomorphic, preserving unit, product and trace.
Both coordinate maps and the normalization of S are specified above. -/
abbrev BrownHopkinsAlgebraEquivalence : Prop := ∀ n : ℕ,
  ∃ E : Coordinates ℂ (n + 1) ≃ₗ[ℂ] BrownHopkinsMatrix n,
    (∀ x, E x = brownHopkinsCoordinates n x) ∧
    (∀ X, E.symm X = brownHopkinsInverse n X) ∧
    E (unitVector (n + 1)) = brownHopkinsUnit n ∧
    (∀ x y, E (multiply (fun _ => (-1 : ℂ)) (n + 1) x y) = brownHopkinsMultiply n (E x) (E y)) ∧
    ∀ x, brownHopkinsTrace n (E x) = 2 * realPart x

end Statements
end MachineProofs.CayleyDickson

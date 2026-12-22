module

public import specs.«2609.11588».Imaginary
public import Mathlib.Data.Fintype.BigOperators

/-!
# The fastCD octonion leaf identity

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 3.1,
equations (3.1)–(3.4). This is the octonion base case cited in
`sources/2609.11588/main.tex`, Section 5 and Table `tab:operation-counts`.
The preserved PDF's URL and digest are in its sibling `source.json`.

The seven coordinates have the literal source order
`(x₁,x₂,x₃,h,y₁,y₂,y₃)`, after the zero unit coordinate.
The formulas are stated over a commutative coefficient ring,
with explicit `ι²=-1` and `half*2=1` hypotheses. In particular
they apply to the complexified standard real octonions. The
transpose is ordinary transpose, without coefficient conjugation.
The arithmetic evaluation counts are a separate schedule claim.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u
variable {S : Type u} [CommRing S]

/-- Section 3's ordinary three-dimensional bilinear cross product. -/
def cross3 (x y : Fin 3 → S) : Fin 3 → S :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- Insert the seven source coordinates after the zero unit
coordinate in the recursively concatenated level-three basis. -/
def octonionInsert (x : Fin 7 → S) : Coordinates S 3 :=
  pair (pair (pair (fun _ => 0) (fun _ => x 0)) (pair (fun _ => x 1) (fun _ => x 2)))
    (pair (pair (fun _ => x 3) (fun _ => x 4)) (pair (fun _ => x 5) (fun _ => x 6)))

/-- Read the seven nonunit coordinates in the source order. -/
def octonionRead (x : Coordinates S 3) : Fin 7 → S :=
  ![x ![false, false, true], x ![false, true, false], x ![false, true, true],
    x ![true, false, false], x ![true, false, true], x ![true, true, false], x ![true, true, true]]

/-- The coordinate expansion preceding (3.3): for
`X=(x,h,y)`, `Y=(x',h',y')`, this is
`(x×x'−y×y'+hy'−h'y, y·x'−y'·x, h'x−hx'−x×y'−y×x')`. -/
def octonionCross (x y : Fin 7 → S) : Fin 7 → S :=
  let a := ![x 0, x 1, x 2]
  let b := ![x 4, x 5, x 6]
  let c := ![y 0, y 1, y 2]
  let d := ![y 4, y 5, y 6]
  let v := cross3 a c - cross3 b d + x 3 • d - y 3 • b
  let w := y 3 • a - x 3 • c - cross3 a d - cross3 b c
  ![v 0, v 1, v 2,
    (x 4 * y 0 + x 5 * y 1 + x 6 * y 2) - (y 4 * x 0 + y 5 * x 1 + y 6 * x 2),
    w 0, w 1, w 2]

/-- The four literal source linear maps in (3.1), indexed
`0,1,2,3` here for the paper's `L₁,L₂,L₃,L₄`.
The local names `p,z,b,r,c,s` have the source meanings. -/
def octonionLeafMap (ι : S) (j : Fin 4) (x : Fin 7 → S) : Fin 3 → S :=
  let p := -ι * x 3
  let z := x 0 + p
  let b := x 1 + ι * x 5
  let r := x 1 - ι * x 5
  let c := x 2 + ι * x 6
  let s := x 2 - ι * x 6
  ![![x 0, x 4, p], ![b + s, r - c, p], ![z + ι * x 4, b, c], ![z - ι * x 4, r, s]] j

/-- Ordinary transposes of the matrices in (3.1), written
explicitly in the seven source output coordinates. -/
def octonionLeafTranspose (ι : S) (j : Fin 4) (z : Fin 3 → S) : Fin 7 → S :=
  ![![z 0, 0, 0, -ι * z 2, z 1, 0, 0],
    ![0, z 0 + z 1, z 0 - z 1, -ι * z 2, 0, ι * (z 0 - z 1), -ι * (z 0 + z 1)],
    ![z 0, z 1, z 2, -ι * z 0, ι * z 0, ι * z 1, ι * z 2],
    ![z 0, z 1, z 2, -ι * z 0, -ι * z 0, -ι * z 1, -ι * z 2]] j

/-- The exact four-cross-product expression (3.2), before
choosing an arithmetic evaluation of the linear operations. -/
def octonionLeaf (ι half : S) (x y : Fin 7 → S) : Fin 7 → S :=
  let z := fun j => octonionLeafTranspose ι j (cross3 (octonionLeafMap ι j x) (octonionLeafMap ι j y))
  (-ι) • z 0 + half • (z 1 + z 2 + z 3)

namespace Statements

/-- The source cross product is alternating and antisymmetric. -/
abbrev Cross3Alternating : Prop := ∀ x y : Fin 3 → S,
  cross3 x x = 0 ∧ cross3 x y = -cross3 y x

/-- The three-dimensional cross product is bilinear over the
coefficient ring, as used in the complex fusion of Section 3. -/
abbrev Cross3Bilinear : Prop := ∀ (r : S) (x y z : Fin 3 → S),
  cross3 (x + y) z = cross3 x z + cross3 y z ∧
  cross3 x (y + z) = cross3 x y + cross3 x z ∧
  cross3 (r • x) y = r • cross3 x y ∧ cross3 x (r • y) = r • cross3 x y

/-- The seven-coordinate insertion has zero scalar coordinate,
and reading back those coordinates is its left inverse. -/
abbrev OctonionInsertRead : Prop := ∀ x : Fin 7 → S,
  realPart (octonionInsert x) = 0 ∧ octonionRead (octonionInsert x) = x

/-- Inserting the seven source coordinates is a linear map;
this is the fixed output coordinate change in the rank count. -/
abbrev OctonionInsertLinear : Prop := ∀ (r : S) (x y : Fin 7 → S),
  octonionInsert (x + y) = octonionInsert x + octonionInsert y ∧
  octonionInsert (r • x) = r • octonionInsert x

/-- Every level-three vector with zero unit coordinate is the
insertion of its seven nonunit coordinates. -/
abbrev OctonionReadInsert : Prop := ∀ x : Coordinates S 3, realPart x = 0 →
  octonionInsert (octonionRead x) = x

/-- The inserted vectors are imaginary for the actual standard
Cayley–Dickson involution, without requiring division by two. -/
abbrev OctonionInsertImaginary : Prop := ∀ x : Fin 7 → S, IsImaginary (octonionInsert x)

/-- The coordinate expansion used before (3.3), with no
division: the commutator is twice the displayed source vector. -/
abbrev OctonionCommutator : Prop := ∀ x y : Fin 7 → S,
  multiply (fun _ => (-1 : S)) 3 (octonionInsert x) (octonionInsert y) -
    multiply (fun _ => (-1 : S)) 3 (octonionInsert y) (octonionInsert x) =
      (2 : S) • octonionInsert (octonionCross x y)

/-- The actual alternating product has the source coordinate
expansion, under precisely the inverse-of-two hypothesis. -/
abbrev OctonionAlternatingFormula : Prop := ∀ half : S, half * 2 = 1 →
  ∀ x y : Fin 7 → S,
    alternating (fun _ => (-1 : S)) half 3 (octonionInsert x) (octonionInsert y) =
      octonionInsert (octonionCross x y)

/-- The maps in (3.1) and their stated transposes are linear. -/
abbrev OctonionLeafLinear : Prop := ∀ (ι r : S) (j : Fin 4)
    (x y : Fin 7 → S) (v w : Fin 3 → S),
  octonionLeafMap ι j (x + y) = octonionLeafMap ι j x + octonionLeafMap ι j y ∧
  octonionLeafMap ι j (r • x) = r • octonionLeafMap ι j x ∧
  octonionLeafTranspose ι j (v + w) = octonionLeafTranspose ι j v + octonionLeafTranspose ι j w ∧
  octonionLeafTranspose ι j (r • v) = r • octonionLeafTranspose ι j v

/-- The transposition identity used in the proof of (3.2),
for ordinary bilinear dot products, without complex conjugation. -/
abbrev OctonionLeafTransposeIdentity : Prop := ∀ (ι : S) (j : Fin 4)
    (z : Fin 3 → S) (w : Fin 7 → S),
  (∑ k, octonionLeafTranspose ι j z k * w k) = ∑ k, z k * octonionLeafMap ι j w k

/-- Twice (3.2), as a polynomial identity before introducing
halves. It holds whenever the coefficient `ι` squares to `-1`. -/
abbrev OctonionLeafPolynomial : Prop := ∀ ι : S, ι * ι = -1 → ∀ x y : Fin 7 → S,
  let z := fun j => octonionLeafTranspose ι j (cross3 (octonionLeafMap ι j x) (octonionLeafMap ι j y))
  (2 : S) • octonionCross x y = (-2 * ι) • z 0 + z 1 + z 2 + z 3

/-- Proposition 3.1's identity (3.2) for the actual alternating
product, expressed in the seven nonunit coordinates. -/
abbrev OctonionLeafFormula : Prop := ∀ (ι half : S), ι * ι = -1 → half * 2 = 1 →
  ∀ x y : Fin 7 → S, octonionCross x y = octonionLeaf ι half x y

/-- Proposition 3.1's identity (3.2) for the actual alternating
product in the original octonion coordinates. This statement
does not assert the later 243-operation evaluation count. -/
abbrev OctonionLeafCorrect : Prop := ∀ (ι half : S), ι * ι = -1 → half * 2 = 1 →
  ∀ x y : Fin 7 → S,
    alternating (fun _ => (-1 : S)) half 3 (octonionInsert x) (octonionInsert y) =
      octonionInsert (octonionLeaf ι half x y)

end Statements
end MachineProofs.CayleyDickson

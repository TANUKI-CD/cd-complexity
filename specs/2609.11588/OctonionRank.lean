module

public import specs.«2609.11588».Octonion
public import specs.Arithmetic.BilinearOperations
public import Mathlib.Analysis.Complex.Basic

/-!
# Separate product formulas for the fastCD octonion leaf

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 3.1
and the bilinear-property argument in Corollary 4.3. Each of the
four complex cross products has six separate complex products;
the three-real-product coefficient formula therefore gives an
actual 72-term real bilinear decomposition. All input maps act
separately on the two original operands. This rank statement
allows arbitrary fixed linear work; it is distinct from the
note's exact addition and halving schedule.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u
variable {S : Type u} [CommRing S]

/-- Left-coordinate reads of the six products in the source
ordinary cross product, in output-coordinate order. -/
def cross3LeftCoordinate : Fin 6 → Fin 3 := ![1, 2, 2, 0, 0, 1]

/-- Right-coordinate reads of the same six products. -/
def cross3RightCoordinate : Fin 6 → Fin 3 := ![2, 1, 0, 2, 1, 0]

/-- Their signed output coefficient vectors: each cross
coordinate is its first product minus its second product. -/
def cross3Weight : Fin 6 → (Fin 3 → S) :=
  ![Pi.single 0 1, -Pi.single 0 1, Pi.single 1 1, -Pi.single 1 1, Pi.single 2 1, -Pi.single 2 1]

namespace Statements

/-- The six literal separate products of one ordinary cross
product, with their exact coordinate weights. -/
abbrev Cross3SixProducts : Prop := ∀ x y : Fin 3 → S,
  cross3 x y = ∑ j : Fin 6, (x (cross3LeftCoordinate j) * y (cross3RightCoordinate j)) • cross3Weight j

/-- The ordinary cross product has a six-term bilinear formula
over its coefficient ring, without a field hypothesis. -/
abbrev Cross3BilinearRank : Prop := Arithmetic.HasBilinearRankAtMost (R := S) (cross3 (S := S)) 6

/-- The four-cross-product leaf has a 24-term formula over
the coefficient ring, for any fixed choices of `ι` and `half`. -/
abbrev OctonionLeafBilinearRank : Prop := ∀ ι half : S,
  Arithmetic.HasBilinearRankAtMost (R := S) (octonionLeaf ι half) 24

/-- Equation (2.1), collected as a literal three-term real
bilinear formula on arbitrary complex coefficient inputs. -/
abbrev ComplexCoefficientBilinearRank : Prop :=
  Arithmetic.HasBilinearRankAtMost (R := ℝ) (fun a b : ℂ => a * b) 3

/-- The source seven-coordinate complex octonion alternating
product has a real bilinear decomposition with 72 terms. -/
abbrev ComplexOctonionCoordinateRank : Prop :=
  Arithmetic.HasBilinearRankAtMost (R := ℝ) (octonionCross (S := ℂ)) 72

/-- The same 72 separate real products compute the actual
Cayley–Dickson alternating product on the source imaginary
inputs, in the full standard level-three coordinates. -/
abbrev ComplexOctonionBilinearRank : Prop := Arithmetic.HasBilinearRankAtMost (R := ℝ)
  (fun x y : Fin 7 → ℂ => alternating (fun _ => (-1 : ℂ)) (1 / 2) 3
    (octonionInsert x) (octonionInsert y)) 72

end Statements
end MachineProofs.CayleyDickson

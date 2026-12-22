module

public import specs.«2609.11588».NonrecursiveExtension
public import specs.Arithmetic.Bilinear

/-!
# General coefficient formulas and fusion

Source: `sources/2609.11588/main.tex`, equations
`eq:coefficient-decomposition` and `eq:general-fusion`. The fixed
coefficient formula may use any number `β_S` of separate linear-form
products. It is specified on all coordinate representatives, without
assuming that the generating set of the coefficient algebra is free.
The naive `d²` formula proves existence. The fusion statement below
uses the chosen `β_S`, rather than replacing it by `d²`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The complete fixed data in `eq:coefficient-decomposition`:
`α_ℓ`, `β_ℓ`, and `c_ℓ`. The reconstruction law holds for every
pair of representatives. A coordinate section is never applied
to variable inputs or their products. -/
structure CoefficientFormula (model : CoefficientModel R S) (β : ℕ) where
  left : Fin β → (Fin model.dimension → R) →ₗ[R] R
  right : Fin β → (Fin model.dimension → R) →ₗ[R] R
  weight : Fin β → S
  correct : ∀ a b, coefficientDecode model a * coefficientDecode model b =
    ∑ j, (left j a * right j b) • weight j

/-- Actual coordinate reconstruction for the chosen formula.
Only the fixed coefficients `c_ℓ` use `model.represent`. -/
def coefficientFormulaProduct (model : CoefficientModel R S) {β : ℕ}
    (formula : CoefficientFormula model β) (a b : Fin model.dimension → R) : Fin model.dimension → R :=
  coefficientLinearCombination model formula.weight (fun j => formula.left j a * formula.right j b)

namespace Statements

/-- The source's existence assertion `1≤β_S≤d²`, proved with
the naive coordinate products even if the coefficient algebra is
a trivial ring or has nonunique coordinate representations. -/
abbrev CoefficientFormulaExists : Prop := ∀ model : CoefficientModel R S,
  ∃ β : ℕ, 1 ≤ β ∧ β ≤ model.dimension ^ 2 ∧ Nonempty (CoefficientFormula model β)

/-- Decoding the general formula's coordinate reconstruction gives
the actual coefficient-algebra product on every representative. -/
abbrev DecodeCoefficientFormulaProduct : Prop := ∀ (model : CoefficientModel R S) (β : ℕ)
  (formula : CoefficientFormula model β) (a b : Fin model.dimension → R),
  coefficientDecode model (coefficientFormulaProduct model formula a b) =
    coefficientDecode model a * coefficientDecode model b

/-- The formula is a literal bilinear decomposition with `β_S`
terms, in the same sense used for the multiplication tensor. -/
abbrev CoefficientFormulaBilinearRank : Prop := ∀ (model : CoefficientModel R S) (β : ℕ),
  Nonempty (CoefficientFormula model β) → Arithmetic.HasBilinearRankAtMost (R := R)
    (fun a b => coefficientDecode model a * coefficientDecode model b) β

/-- Substituting the coefficient formula in any finite list of
weighted coordinate products and collecting by `ℓ`. This is the
coordinatewise algebraic step underlying `eq:general-fusion`;
the list may have repeated terms. -/
abbrev CoefficientFormulaListFusion {ε : Type w} : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (formula : CoefficientFormula model β)
    (keys : List ε) (weight : ε → R) (a b : ε → Fin model.dimension → R),
    (keys.map (fun e => weight e • (coefficientDecode model (a e) * coefficientDecode model (b e)))).sum =
      ∑ j, ((keys.map (fun e => weight e * (formula.left j (a e) * formula.right j (b e)))).sum) • formula.weight j

/-- Equation `eq:general-fusion` for the source's actual
nonrecursive map: one base-ring evaluation for each of the chosen
`β_S` coefficient products, followed by fixed reconstruction. The
identity holds on every coordinate representative. -/
abbrev NonrecursiveGeneralFusion : Prop := ∀ (model : CoefficientModel R S) (β : ℕ)
  (formula : CoefficientFormula model β) (μ : ℕ → R) (n : ℕ)
  (x y : ((Fin (n + 1) → Bool) × Fin model.dimension) → R),
    nonrecursive (fun k => algebraMap R S (μ k)) n (decodeArray model x) (decodeArray model y) =
      fun o => ∑ j, (nonrecursive μ n (fun i => formula.left j (fun h => x (i, h)))
        (fun i => formula.right j (fun h => y (i, h))) o) • formula.weight j

/-- The base-ring coefficient case in Corollary `cor:field-real`
has a one-product formula when its sole generator is one. The
equivalence only relabels the fixed coordinate array. -/
abbrev ScalarCoefficientFormulaExists : Prop := ∀ (model : CoefficientModel R S)
  (e : Fin model.dimension ≃ Fin 1), model.generator (e.symm 0) = 1 →
    Nonempty (CoefficientFormula model 1)

/-- The three-product formula used in Corollary `cor:field-real`,
now as data usable by general fusion. The two generators are
`1,ρ`, with `ρ²=ε`; independence is unnecessary for the identity.
The fixed output coefficients are `1-ρ`, `ε-ρ`, and `ρ`. -/
abbrev QuadraticCoefficientFormulaExists : Prop := ∀ (model : CoefficientModel R S)
  (e : Fin model.dimension ≃ Fin 2) (ε : R) (ρ : S),
  model.generator (e.symm 0) = 1 → model.generator (e.symm 1) = ρ →
    ρ * ρ = algebraMap R S ε → Nonempty (CoefficientFormula model 3)

end Statements
end MachineProofs.CayleyDickson

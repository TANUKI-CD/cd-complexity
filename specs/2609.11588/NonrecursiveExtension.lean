module

public import specs.«2609.11588».NonrecursiveProgram
public import specs.«2609.11588».SparseExtension

/-!
# Base-ring execution of the nonrecursive coefficient-algebra map

Source: `sources/2609.11588/main.tex`, equation `eq:general-fusion`
and the `B_n^S` step of Algorithm `alg:multiplication`.

The six families of nonrecursive products are expanded in a fixed
finite-generator model. Every variable multiplication is in `R`,
and each has separated first/second original coordinate operands.
Decoding the result gives the exact map over `S`. No coordinates are
chosen for input-dependent algebra elements.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The source's general fusion step as an actual program over `R`.
The paper's top-level `B` is at level `n+1`. -/
noncomputable def nonrecursiveExtensionProgram (model : CoefficientModel R S) (μ : ℕ → R) (n : ℕ) :
    Arithmetic.Program R (Bool × ((Fin (n + 1) → Bool) × Fin model.dimension))
      ((Fin (n + 1) → Bool) × Fin model.dimension) :=
  liftedBilinearProgram model (nonrecursiveRow n) id (nonrecursiveWeight μ n)
    (nonrecursiveLeft n) (nonrecursiveRight n)

namespace Statements

/-- Decoding the actual program gives `B_{n+1}^S` on the decoded
input coefficients. Its correctness does not require unique coordinate
representatives or an imaginary-input restriction. -/
abbrev NonrecursiveExtensionCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R) (n : ℕ)
  (input : (Bool × ((Fin (n + 1) → Bool) × Fin model.dimension)) → R),
  decodeArray model ((nonrecursiveExtensionProgram model μ n).run input) =
    nonrecursive (fun k => algebraMap R S (μ k)) n
      (decodeArray model (fun ih => input (false, ih)))
      (decodeArray model (fun ih => input (true, ih)))

/-- Exact uniform base-ring operation and auxiliary-coefficient
counts for this concrete fusion program. Constants depend on the fixed
generator count, while each expression is linear in `2^n`. -/
abbrev NonrecursiveExtensionCounts : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R) (n : ℕ),
  (nonrecursiveExtensionProgram model μ n).SeparatedProducts ∧
  (nonrecursiveExtensionProgram model μ n).cost =
    (6 * model.dimension ^ 2 + 12 * model.dimension ^ 3) * 2 ^ n ∧
  (nonrecursiveExtensionProgram model μ n).variableProducts = 6 * model.dimension ^ 2 * 2 ^ n ∧
  (nonrecursiveExtensionProgram model μ n).auxiliaryStorage =
    (6 * model.dimension ^ 2 + 4 * model.dimension + 12 * model.dimension ^ 3) * 2 ^ n + 2

end Statements
end MachineProofs.CayleyDickson

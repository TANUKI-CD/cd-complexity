module

public import specs.«2609.11588».FiniteModel
public import specs.Arithmetic.Matrices

/-!
# Base-ring programs for coefficient-algebra linear arithmetic

Source: `sources/2609.11588/main.tex`, Section 3.1's inclusion and
recovery, and "Arithmetic in S" in Theorem `thm:arithmetic`.

The finite-generator formulas are now instantiated as actual arithmetic
programs over `R`. Their matrix entries are fixed coordinate data.
No freeness, field structure, or linearity of the representation section
is required. These are convenient uniform matrix evaluations; their
counts are stated explicitly rather than identified with the source's
more economical individual-operation counts.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Multiply a represented coefficient by one fixed element `c` of
the coefficient algebra, using its precomputed action on the generators. -/
noncomputable def coefficientFixedProgram (model : CoefficientModel R S) (c : S) :
    Arithmetic.Program R (Fin model.dimension) (Fin model.dimension) :=
  Arithmetic.matrixProgram (fun h i => model.represent (c * model.generator i) h)

/-- Apply the fixed recovery form `π` to a represented coefficient. -/
noncomputable def coefficientProjectionProgram (model : CoefficientModel R S) (π : S →ₗ[R] R) :
    Arithmetic.Program R (Fin model.dimension) Unit :=
  Arithmetic.matrixProgram (fun _ i => π (model.generator i))

/-- Include one base-ring input coefficient in the representation of
the coefficient algebra by scaling the chosen coordinates of its unit. -/
noncomputable def coefficientInclusionProgram (model : CoefficientModel R S) :
    Arithmetic.Program R Unit (Fin model.dimension) :=
  Arithmetic.matrixProgram (fun h _ => model.represent 1 h)

namespace Statements

/-- The concrete fixed-multiplication program computes the explicit
coordinate formula, decodes to multiplication by `c`, and has fixed
size determined by `d` alone. It has no variable multiplications. -/
abbrev CoefficientFixedProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (c : S),
  (coefficientFixedProgram model c).Computes (coefficientFixedMultiply model c) ∧
  (∀ a : Fin model.dimension → R,
    coefficientDecode model ((coefficientFixedProgram model c).run a) = c * coefficientDecode model a) ∧
  (coefficientFixedProgram model c).cost = 2 * model.dimension ^ 2 ∧
  (coefficientFixedProgram model c).variableProducts = 0 ∧
  (coefficientFixedProgram model c).auxiliaryStorage = model.dimension ^ 2 + 2 * model.dimension + 1

/-- The actual recovery program applies `π` to the decoded element
on every coordinate representative, with all fixed weights counted. -/
abbrev CoefficientProjectionProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (π : S →ₗ[R] R),
  (coefficientProjectionProgram model π).Computes (fun a _ => π (coefficientDecode model a)) ∧
  (coefficientProjectionProgram model π).cost = 2 * model.dimension ∧
  (coefficientProjectionProgram model π).variableProducts = 0 ∧
  (coefficientProjectionProgram model π).auxiliaryStorage = 2 * model.dimension + 2

/-- The inclusion program's output decodes to the algebra inclusion
of its scalar input. Both its arithmetic and data size are linear in `d`. -/
abbrev CoefficientInclusionProgramCorrect : Prop := ∀ model : CoefficientModel R S,
  (coefficientInclusionProgram model).Computes (fun input => coefficientInclude model (input ())) ∧
  (∀ input : Unit → R,
    coefficientDecode model ((coefficientInclusionProgram model).run input) = algebraMap R S (input ())) ∧
  (coefficientInclusionProgram model).cost = 2 * model.dimension ∧
  (coefficientInclusionProgram model).variableProducts = 0 ∧
  (coefficientInclusionProgram model).auxiliaryStorage = 2 * model.dimension + 2

end Statements
end MachineProofs.CayleyDickson

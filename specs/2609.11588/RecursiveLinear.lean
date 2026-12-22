module

public import specs.«2609.11588».NonrecursiveProgram
public import specs.«2609.11588».SparseExtension

/-!
# Counted linear stages of the two-call recursion

Source: `sources/2609.11588/main.tex`, Algorithm `alg:multiplication`,
the two operand preparations `u±ρs`, and the final recombination in
Theorem `thm:two-call`. The program for one operand can be called on
each input; changing `ρ` to `-ρ` supplies the second recursive call.

All programs execute in `R` on finite-generator coordinates. Their
decoded results are the stated operations in `S`, and their exact
`R`-linear transformations are bundled for separated-product composition.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The two edges of each operand-preparation row: `uᵢ` and `ρsᵢ`. -/
abbrev OperandEdge (n : ℕ) := Bool × (Fin n → Bool)

/-- Each operand edge contributes to the corresponding lower coordinate. -/
def operandRow (n : ℕ) (edge : OperandEdge n) : Fin n → Bool := edge.2

/-- Read the left coordinate (`false`) or right coordinate (`true`). -/
def operandColumn (n : ℕ) (edge : OperandEdge n) : Fin (n + 1) → Bool := Fin.cons edge.1 edge.2

/-- The right edge is masked at the unit and multiplied by the fixed root. -/
def operandWeight (ρ : S) (n : ℕ) (edge : OperandEdge n) : S :=
  if edge.1 then ρ * imaginaryMask n edge.2 else 1

/-- The actual program preparing `u+ρs` in coefficient coordinates. -/
noncomputable def operandProgram (model : CoefficientModel R S) (ρ : S) (n : ℕ) :
    Program R ((Fin (n + 1) → Bool) × Fin model.dimension) ((Fin n → Bool) × Fin model.dimension) :=
  liftedLinearProgram model (operandRow n) (operandColumn n) (operandWeight ρ n)

/-- The exact fixed `R`-linear map computed by operand preparation. -/
noncomputable def operandLinearMap (model : CoefficientModel R S) (ρ : S) (n : ℕ) :
    (((Fin (n + 1) → Bool) × Fin model.dimension) → R) →ₗ[R]
      (((Fin n → Bool) × Fin model.dimension) → R) :=
  liftedLinearMap model (operandRow n) (operandColumn n) (operandWeight ρ n)

/-- Recombination reads the nonrecursive output, the saved plus call,
and the completed minus call. -/
abbrev RecombinationInput (n : ℕ) := (Fin (n + 1) → Bool) ⊕ (Bool × (Fin n → Bool))

/-- One edge per nonrecursive coordinate and four edges per lower
coordinate for plus/minus contributions to both output halves. -/
abbrev RecombinationEdge (n : ℕ) := (Fin (n + 1) → Bool) ⊕ (Bool × Bool × (Fin n → Bool))

/-- The nonrecursive input is already indexed by its output; each
recursive contribution selects one of the output halves. -/
def recombinationRow (n : ℕ) : RecombinationEdge n → (Fin (n + 1) → Bool)
  | .inl i => i
  | .inr (side, _, i) => Fin.cons side i

/-- Select the nonrecursive coordinate or the plus/minus result. -/
def recombinationColumn (n : ℕ) : RecombinationEdge n → RecombinationInput n
  | .inl i => .inl i
  | .inr (_, sign, i) => .inr (sign, i)

/-- Coefficients of `F + ((Z₊+Z₋)/2, -(Z₊-Z₋)/(2ρ))`. -/
def recombinationWeight (half ρinv : S) (n : ℕ) : RecombinationEdge n → S
  | .inl _ => 1
  | .inr (side, sign, _) => if side then
      (if sign then half * ρinv else -(half * ρinv)) else half

/-- The linear recombination part of `recombine`, with the already
computed nonrecursive output supplied as its first input array. -/
def recombinationValue (half ρinv : S) (n : ℕ) (input : RecombinationInput n → S) : Coordinates S (n + 1) :=
  (fun i => input (.inl i)) + pair
    (half • ((fun i => input (.inr (false, i))) + (fun i => input (.inr (true, i)))))
    (-(half * ρinv) • ((fun i => input (.inr (false, i))) - (fun i => input (.inr (true, i)))))

/-- The actual base-ring program recombining the three coefficient arrays. -/
noncomputable def recombinationProgram (model : CoefficientModel R S) (half ρinv : S) (n : ℕ) :
    Program R (RecombinationInput n × Fin model.dimension) ((Fin (n + 1) → Bool) × Fin model.dimension) :=
  liftedLinearProgram model (recombinationRow n) (recombinationColumn n) (recombinationWeight half ρinv n)

/-- The exact fixed `R`-linear transformation used in recombination. -/
noncomputable def recombinationLinearMap (model : CoefficientModel R S) (half ρinv : S) (n : ℕ) :
    ((RecombinationInput n × Fin model.dimension) → R) →ₗ[R]
      (((Fin (n + 1) → Bool) × Fin model.dimension) → R) :=
  liftedLinearMap model (recombinationRow n) (recombinationColumn n) (recombinationWeight half ρinv n)

namespace Statements

/-- The sparse operand edges compute the required lower imaginary split. -/
abbrev OperandExpansion (ρ : S) : Prop := ∀ (n : ℕ) (x : Coordinates S (n + 1)) (i : Fin n → Bool),
  ((sparseKeys (operandRow n) i).map (fun edge => operandWeight ρ n edge * x (operandColumn n edge))).sum =
    left x i + ρ * imaginaryPart (right x) i

/-- Operand preparation computes its fixed `R`-linear map and decodes
to `u+ρs`, with exact linear-size operation and storage counts. -/
abbrev OperandProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (ρ : S) (n : ℕ),
  (operandProgram model ρ n).Computes (operandLinearMap model ρ n) ∧
  (∀ input : ((Fin (n + 1) → Bool) × Fin model.dimension) → R,
    decodeArray model ((operandProgram model ρ n).run input) =
      left (decodeArray model input) + ρ • imaginaryPart (right (decodeArray model input))) ∧
  (operandProgram model ρ n).cost = 4 * model.dimension ^ 2 * 2 ^ n ∧
  (operandProgram model ρ n).variableProducts = 0 ∧
  (operandProgram model ρ n).auxiliaryStorage = (4 * model.dimension ^ 2 + model.dimension) * 2 ^ n + 1

/-- The bundled preparation linear map has the same decoded value
as its program, so child separation and correctness can use one fixed map. -/
abbrev OperandLinearMapDecode : Prop := ∀ (model : CoefficientModel R S) (ρ : S) (n : ℕ)
  (input : ((Fin (n + 1) → Bool) × Fin model.dimension) → R),
  decodeArray model (operandLinearMap model ρ n input) =
    left (decodeArray model input) + ρ • imaginaryPart (right (decodeArray model input))

/-- The sparse recombination edges give exactly the source's linear
combination of the nonrecursive term and two child outputs. -/
abbrev RecombinationExpansion (half ρinv : S) : Prop := ∀ (n : ℕ)
  (input : RecombinationInput n → S) (i : Fin (n + 1) → Bool),
  ((sparseKeys (recombinationRow n) i).map (fun edge =>
    recombinationWeight half ρinv n edge * input (recombinationColumn n edge))).sum =
      recombinationValue half ρinv n input i

/-- Exact execution and linear-size base-ring resources for the
recombination of the nonrecursive result and the plus/minus child calls. -/
abbrev RecombinationProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (half ρinv : S) (n : ℕ),
  (recombinationProgram model half ρinv n).Computes (recombinationLinearMap model half ρinv n) ∧
  (∀ input : (RecombinationInput n × Fin model.dimension) → R,
    decodeArray model ((recombinationProgram model half ρinv n).run input) =
      recombinationValue half ρinv n (decodeArray model input)) ∧
  (recombinationProgram model half ρinv n).cost = 12 * model.dimension ^ 2 * 2 ^ n ∧
  (recombinationProgram model half ρinv n).variableProducts = 0 ∧
  (recombinationProgram model half ρinv n).auxiliaryStorage =
    (12 * model.dimension ^ 2 + 2 * model.dimension) * 2 ^ n + 1

end Statements
end MachineProofs.CayleyDickson

module

public import specs.«2609.11588».KernelProgram

/-!
# Linear-size arithmetic around the recursive root

Source: `sources/2609.11588/main.tex`, the full-product reconstruction
in Algorithm `alg:multiplication`, Section 3.1's inclusion and recovery,
and Proposition `prop:scalar--imaginary`.

These are actual base-ring programs for the three remaining stages:
the scalar and mixed terms, inclusion of the two imaginary operands,
and recovery plus addition. Their uniform counts include zero-weight
terms and do not assert the source's sharper optimized counts.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Scalar and mixed part of the full-product reconstruction, with
the alternating product omitted for evaluation by the recursive kernel. -/
def rootResidual (μ : ℕ → R) (n : ℕ) (x y : Coordinates R n) : Coordinates R n :=
  scalar n (realPart x * realPart y - pairing μ n (imaginaryPart x) (imaginaryPart y)) +
    realPart x • imaginaryPart y + realPart y • imaginaryPart x

/-- Four uniform families: scalar product, weighted pairing,
first scalar times second vector, and second scalar times first vector. -/
abbrev RootTerm (n : ℕ) := Fin 4 × (Fin n → Bool)

/-- Only the pairing family accumulates in the unit-coordinate row. -/
def rootRow (n : ℕ) (t : RootTerm n) : Fin n → Bool :=
  if t.1 = 1 then (fun _ => false) else t.2

/-- First-input selector for each reconstruction family. -/
def rootLeft (n : ℕ) (t : RootTerm n) : Fin n → Bool :=
  if t.1 = 0 ∨ t.1 = 2 then (fun _ => false) else t.2

/-- Second-input selector for each reconstruction family. -/
def rootRight (n : ℕ) (t : RootTerm n) : Fin n → Bool :=
  if t.1 = 0 ∨ t.1 = 3 then (fun _ => false) else t.2

/-- The scalar product contributes only once. Pairing and mixed
terms use the imaginary mask, so the formula holds on arbitrary inputs. -/
def rootWeight (μ : ℕ → R) (n : ℕ) (t : RootTerm n) : R :=
  match t.1.val with
  | 0 => if t.2 = (fun _ => false) then 1 else 0
  | 1 => -pairingWeights μ n t.2 * imaginaryMask n t.2
  | _ => imaginaryMask n t.2

/-- The explicit sparse reconstruction sum, before compilation. -/
noncomputable def rootResidualSparse (μ : ℕ → R) (n : ℕ)
    (x y : Coordinates R n) : Coordinates R n := fun o =>
  ((sparseKeys (rootRow n) o).map (fun t => rootWeight μ n t *
    (x (rootLeft n t) * y (rootRight n t)))).sum

/-- A separated bilinear base-ring program for the scalar and mixed
terms, including all four families and their sparse reconstruction. -/
noncomputable def rootResidualProgram (μ : ℕ → R) (n : ℕ) :
    Program R (Bool × (Fin n → Bool)) (Fin n → Bool) :=
  bilinearSparseProgram (rootRow n) id (rootWeight μ n) (rootLeft n) (rootRight n)

/-- Fixed coordinate weights for including the imaginary part into
the coefficient algebra via the chosen representation of its unit. -/
def imaginaryInclusionWeight (model : CoefficientModel R S) (n : ℕ)
    (j : CoefficientIndex model n) : R := imaginaryMask n j.1 * model.represent 1 j.2

/-- The fixed `R`-linear preparation map of one original operand. -/
noncomputable def imaginaryInclusionMap (model : CoefficientModel R S) (n : ℕ) :
    (Coordinates R n) →ₗ[R] (CoefficientIndex model n → R) :=
  sparseLinearMap id Prod.fst (imaginaryInclusionWeight model n)

/-- Include both original operands' imaginary parts in disjoint
output arrays. Only fixed-scalar multiplication and addition are used. -/
noncomputable def imaginaryInclusionProgram (model : CoefficientModel R S) (n : ℕ) :
    Program R (Bool × (Fin n → Bool)) (Bool × CoefficientIndex model n) :=
  sparseProgram id (fun j => (j.1, j.2.1)) (fun j => imaginaryInclusionWeight model n j.2)

/-- Recovery reads the residual array and the represented kernel
output. Each listed term contributes to its own standard coordinate. -/
def rootRecoveryRow (model : CoefficientModel R S) (n : ℕ) :
    ((Fin n → Bool) ⊕ CoefficientIndex model n) → (Fin n → Bool) :=
  Sum.elim id Prod.fst

/-- The residual is copied with coefficient one; the kernel output
is recovered by the fixed coefficients `π(ζ_h)`. -/
def rootRecoveryWeight (model : CoefficientModel R S) (π : S →ₗ[R] R) (n : ℕ) :
    ((Fin n → Bool) ⊕ CoefficientIndex model n) → R :=
  Sum.elim (fun _ => 1) (fun j => π (model.generator j.2))

/-- An actual linear program for residual plus coefficientwise
recovery of the recursive kernel output. -/
noncomputable def rootRecoveryProgram (model : CoefficientModel R S) (π : S →ₗ[R] R) (n : ℕ) :
    Program R ((Fin n → Bool) ⊕ CoefficientIndex model n) (Fin n → Bool) :=
  sparseProgram (rootRecoveryRow model n) id (rootRecoveryWeight model π n)

namespace Statements

/-- The four product families are exactly the source's scalar and
mixed terms, without imposing imaginary restrictions on raw inputs. -/
abbrev RootResidualSparseCorrect (μ : ℕ → R) : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  rootResidualSparse μ n x y = rootResidual μ n x y

/-- Actual residual-program correctness, separation, and exact
uniform counts. All stored reconstruction weights are included. -/
abbrev RootResidualProgramCorrect (μ : ℕ → R) : Prop := ∀ n : ℕ,
  (rootResidualProgram μ n).Computes (fun input => rootResidual μ n
    (fun i => input (false, i)) (fun i => input (true, i))) ∧
  (rootResidualProgram μ n).SeparatedProducts ∧
  (rootResidualProgram μ n).cost = 12 * 2 ^ n ∧
  (rootResidualProgram μ n).variableProducts = 4 * 2 ^ n ∧
  (rootResidualProgram μ n).auxiliaryStorage = 14 * 2 ^ n + 2

/-- The preparation map is coordinatewise masked inclusion through
the fixed representation of `1`. It is linear independently of inputs. -/
abbrev ImaginaryInclusionMapApply : Prop := ∀ (model : CoefficientModel R S) (n : ℕ)
  (x : Coordinates R n) (j : CoefficientIndex model n),
  imaginaryInclusionMap model n x j = imaginaryInclusionWeight model n j * x j.1

/-- Decoding the preparation gives the imaginary part of the included
operand. No input-dependent representation section is evaluated. -/
abbrev ImaginaryInclusionDecode : Prop := ∀ (model : CoefficientModel R S) (n : ℕ)
  (x : Coordinates R n),
  decodeArray model (imaginaryInclusionMap model n x) =
    imaginaryPart (mapCoefficients (algebraMap R S) n x)

/-- The two-operand preparation program computes the separate
linear maps, with exact linear work and no variable products. -/
abbrev ImaginaryInclusionProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (n : ℕ),
  (imaginaryInclusionProgram model n).Computes (fun input j =>
    imaginaryInclusionMap model n (fun i => input (j.1, i)) j.2) ∧
  (imaginaryInclusionProgram model n).cost = 4 * model.dimension * 2 ^ n ∧
  (imaginaryInclusionProgram model n).variableProducts = 0 ∧
  (imaginaryInclusionProgram model n).auxiliaryStorage = 6 * model.dimension * 2 ^ n + 1

/-- The last linear program adds the residual to the exact projection
of the decoded recursive output, with all fixed projection data counted. -/
abbrev RootRecoveryProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (π : S →ₗ[R] R) (n : ℕ),
  (rootRecoveryProgram model π n).Computes (fun input i => input (.inl i) +
    π (decodeArray model (fun j => input (.inr j)) i)) ∧
  (rootRecoveryProgram model π n).cost = (2 + 2 * model.dimension) * 2 ^ n ∧
  (rootRecoveryProgram model π n).variableProducts = 0 ∧
  (rootRecoveryProgram model π n).auxiliaryStorage = (3 + 2 * model.dimension) * 2 ^ n + 1

end Statements
end MachineProofs.CayleyDickson

module

public import specs.LoopAlgebras.Decomposition
public import Mathlib.LinearAlgebra.StdBasis

/-!
# The quotient ideal and its difference basis

Source: `sources/quasilinear-loop-algebras/main.tex`, proof of
Theorem `thm:decomposition`, from the definition of
`Δ_R(Q_n:H)` through the rule `d_p d_q=σ_n(p,q)d_(p⊕q)`.
The kernel is a submodule closed under multiplication on either
side by arbitrary loop-algebra elements. Its multiplication is
the original possibly nonassociative loop-algebra product.

The coefficient ring is any commutative ring with an inverse of
two. No field, domain or associativity assumption is introduced.
The linear equivalence and explicit product preservation below
state the algebra identification without imposing an associative
algebra structure on a Cayley–Dickson algebra.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

universe u
variable (R : Type u) [CommRing R]

/-- The source quotient homomorphism `κ`, as a bundled linear
map with coordinates `a_p+b_p`. -/
def quotientLinear (n : ℕ) : LoopCoordinates R n →ₗ[R] CayleyDickson.Coordinates R n :=
  LinearMap.pi (fun p =>
    (LinearMap.proj (false, p) : LoopCoordinates R n →ₗ[R] R) + LinearMap.proj (true, p))

/-- The evaluation homomorphism `ε`, with coordinates `a_p-b_p`. -/
def evaluationLinear (n : ℕ) : LoopCoordinates R n →ₗ[R] CayleyDickson.Coordinates R n :=
  LinearMap.pi (fun p =>
    (LinearMap.proj (false, p) : LoopCoordinates R n →ₗ[R] R) - LinearMap.proj (true, p))

/-- The source's ideal `Δ_R(Q_n:H)`, defined as the quotient
map's kernel. Two-sided product closure is stated below. -/
def quotientKernel (n : ℕ) : Submodule R (LoopCoordinates R n) := (quotientLinear R n).ker

variable {R}

/-- The displayed source vector `d_p=([e_p]-[-e_p])/2`.
The signs label distinct formal basis elements over every `R`. -/
def differenceVector (half : R) (n : ℕ) (p : Index n) : LoopCoordinates R n :=
  half • (Pi.single (false, p) 1 - Pi.single (true, p) 1)

/-- The inverse kernel-coordinate map, sending `z_p` to
`(half*z_p,-half*z_p)` in the positive/negative loop basis. -/
def kernelLift (half : R) (n : ℕ) : CayleyDickson.Coordinates R n →ₗ[R] LoopCoordinates R n :=
  LinearMap.pi (fun a => if a.1 then
    (-half) • (LinearMap.proj a.2 : CayleyDickson.Coordinates R n →ₗ[R] R)
    else half • (LinearMap.proj a.2 : CayleyDickson.Coordinates R n →ₗ[R] R))

namespace Statements

/-- The bundled maps are the source coordinate sum/difference
maps used by the already specified decomposition. -/
abbrev KernelCoordinateMaps : Prop := ∀ (n : ℕ) (x : LoopCoordinates R n),
  quotientLinear R n x = quotientCoordinates x ∧ evaluationLinear R n x = evaluationCoordinates x

/-- Kernel membership is exactly vanishing of the source
quotient coordinates. -/
abbrev QuotientKernelMembership : Prop := ∀ (n : ℕ) (x : LoopCoordinates R n),
  x ∈ quotientKernel R n ↔ quotientCoordinates x = 0

/-- The inverse map is the displayed inverse decomposition
applied to `(0,z)`. This equality does not need `half*2=1`. -/
abbrev KernelLiftJoin : Prop := ∀ (half : R) (n : ℕ) (z : CayleyDickson.Coordinates R n),
  kernelLift half n z = joinCoordinates half 0 z

/-- Every lifted vector has zero quotient coordinates. -/
abbrev KernelLiftQuotient : Prop := ∀ (half : R) (n : ℕ) (z : CayleyDickson.Coordinates R n),
  quotientCoordinates (kernelLift half n z) = 0

/-- Evaluation and lifting are inverse on the quotient kernel
and the full Cayley–Dickson coordinate module, respectively. -/
abbrev KernelLiftInverse : Prop := ∀ half : R, half * 2 = 1 → ∀ n : ℕ,
  (∀ x : LoopCoordinates R n, x ∈ quotientKernel R n → kernelLift half n (evaluationCoordinates x) = x) ∧
  (∀ z : CayleyDickson.Coordinates R n, evaluationCoordinates (kernelLift half n z) = z)

/-- The kernel identification `d_p↦e_p` as a linear equivalence,
with its inverse given explicitly in the original loop coordinates. -/
abbrev KernelEvaluationEquivalence : Prop := ∀ half : R, half * 2 = 1 → ∀ n : ℕ,
  ∃ e : quotientKernel R n ≃ₗ[R] CayleyDickson.Coordinates R n,
    (∀ x, e x = evaluationCoordinates x.val) ∧ (∀ z, (e.symm z).val = kernelLift half n z)

/-- Lifting the standard Cayley–Dickson basis gives exactly
the displayed difference vectors of the source. -/
abbrev KernelLiftBasisVector : Prop := ∀ (half : R) (n : ℕ) (p : Index n),
  kernelLift half n (coefficientBasis R n p) = differenceVector half n p

/-- Each displayed difference vector is in the quotient kernel. -/
abbrev DifferenceVectorQuotient : Prop := ∀ (half : R) (n : ℕ) (p : Index n),
  quotientCoordinates (differenceVector half n p) = 0

/-- Under invertibility of two, evaluation sends `d_p` to `e_p`. -/
abbrev DifferenceVectorEvaluation : Prop := ∀ half : R, half * 2 = 1 →
  ∀ (n : ℕ) (p : Index n), evaluationCoordinates (differenceVector half n p) = coefficientBasis R n p

/-- The exact basis assertion in the decomposition proof. -/
abbrev QuotientKernelBasis : Prop := ∀ half : R, half * 2 = 1 → ∀ n : ℕ,
  ∃ b : Module.Basis (Index n) R (quotientKernel R n), ∀ p, (b p).val = differenceVector half n p

/-- Equality is detected by the quotient/evaluation pair, as
used in identifying the kernel multiplication on its basis. -/
abbrev KernelCoordinatesExt : Prop := ∀ half : R, half * 2 = 1 →
  ∀ (n : ℕ) (x y : LoopCoordinates R n),
  quotientCoordinates x = quotientCoordinates y → evaluationCoordinates x = evaluationCoordinates y → x = y

/-- The quotient kernel is a two-sided ideal for the possibly
nonassociative product. No inverse-of-two hypothesis is needed
for this closure property itself. -/
abbrev QuotientKernelIdeal : Prop := ∀ (n : ℕ) (x y : LoopCoordinates R n),
  x ∈ quotientKernel R n → loopProduct n x y ∈ quotientKernel R n ∧ loopProduct n y x ∈ quotientKernel R n

/-- The source's literal kernel-basis multiplication rule,
using the same sign and XOR as the signed basis in `A_n(ℤ)`. -/
abbrev DifferenceVectorProduct : Prop := ∀ half : R, half * 2 = 1 → ∀ (n : ℕ) (p q : Index n),
  loopProduct n (differenceVector half n p) (differenceVector half n q) =
    signCoefficient R (twist n p q) • differenceVector half n (xorIndex p q)

/-- The source identification of the ideal with `A_n(R)`:
evaluation is a linear bijection and carries every actual ideal
product to Cayley–Dickson multiplication. Existence of the
product element records closure inside the original kernel. -/
abbrev KernelAlgebraIdentification : Prop := ∀ half : R, half * 2 = 1 → ∀ n : ℕ,
  ∃ e : quotientKernel R n ≃ₗ[R] CayleyDickson.Coordinates R n,
    (∀ x, e x = evaluationCoordinates x.val) ∧
    ∀ x y : quotientKernel R n, ∃ z : quotientKernel R n,
      z.val = loopProduct n x.val y.val ∧ e z = CayleyDickson.multiply (fun _ => (-1 : R)) n (e x) (e y)

end Statements
end MachineProofs.LoopAlgebras

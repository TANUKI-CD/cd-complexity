module

public import specs.LoopAlgebras.Kernel
public import specs.LoopAlgebras.SignedLoop
public import specs.LoopAlgebras.Main

/-!
# Explicit equivalences for the source decomposition proof

Source: `sources/quasilinear-loop-algebras/main.tex`, Theorem
`thm:decomposition`, its application of de Barros, Proposition 3.1
to `H={±1}`, and the Hadamard isomorphism used in Algorithm
`alg:loop` and Proposition `prop:loop-correctness`.

The quotient/kernel splitting is proved directly for this source
instance. Its explicit kernel projection is multiplicative, and
the resulting linear equivalence preserves both component products.
The final two equivalences express the untransformed and Hadamard
coordinate versions of the source algebra decomposition. Product
preservation is stated using the actual nonassociative products;
no associative-algebra structure is imposed on the second factor.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

universe u
variable {R : Type u} [CommRing R]

/-- Projection onto the source ideal `Δ_R(Q_n:H)`, written
in the original loop coordinates as the lift of `ε(x)`. -/
def kernelProjection (half : R) (n : ℕ) : LoopCoordinates R n →ₗ[R] LoopCoordinates R n :=
  (kernelLift half n).comp (evaluationLinear R n)

/-- The source's coordinate decomposition map `(κ,ε)`. -/
def decompositionLinear (n : ℕ) : LoopCoordinates R n →ₗ[R]
    (CayleyDickson.Coordinates R n × CayleyDickson.Coordinates R n) :=
  (quotientLinear R n).prod (evaluationLinear R n)

namespace Statements

/-- The projection lies in the ideal, preserves the evaluation
coordinates, and is idempotent when two is invertible. -/
abbrev KernelProjectionProperties : Prop := ∀ half : R, half * 2 = 1 → ∀ (n : ℕ) (x : LoopCoordinates R n),
  quotientCoordinates (kernelProjection half n x) = 0 ∧
  evaluationCoordinates (kernelProjection half n x) = evaluationCoordinates x ∧
  kernelProjection half n (kernelProjection half n x) = kernelProjection half n x

/-- The ideal projection is multiplicative in this central-sign
splitting. This supplies the source's componentwise product in
the particular de Barros decomposition used by the proof. -/
abbrev KernelProjectionMultiplicative : Prop := ∀ half : R, half * 2 = 1 →
  ∀ (n : ℕ) (x y : LoopCoordinates R n),
  kernelProjection half n (loopProduct n x y) = loopProduct n (kernelProjection half n x) (kernelProjection half n y)

/-- Theorem `thm:decomposition` as an explicit linear equivalence
`(κ,ε)` of equation `eq:split-n` preserving the actual quotient and
Cayley–Dickson products. -/
abbrev LoopDecompositionEquivalence : Prop := ∀ half : R, half * 2 = 1 → ∀ n : ℕ,
  ∃ e : LoopCoordinates R n ≃ₗ[R] (CayleyDickson.Coordinates R n × CayleyDickson.Coordinates R n),
    (∀ x, e x = (quotientCoordinates x, evaluationCoordinates x)) ∧
    (∀ z, e.symm z = joinCoordinates half z.1 z.2) ∧
    ∀ x y, e (loopProduct n x y) =
      (xorProduct n (e x).1 (e y).1, CayleyDickson.multiply (fun _ => (-1 : R)) n (e x).2 (e y).2)

/-- The exact source instance `R[Q_n]≅R[C₂^n]⊕Δ_R(Q_n:H)`
used before identifying the ideal with `A_n(R)`. -/
abbrev QuotientKernelDecomposition : Prop := ∀ half : R, half * 2 = 1 → ∀ n : ℕ,
  ∃ e : LoopCoordinates R n ≃ₗ[R] (CayleyDickson.Coordinates R n × quotientKernel R n),
    (∀ x, (e x).1 = quotientCoordinates x ∧ ((e x).2).val = kernelProjection half n x) ∧
    ∀ x y, (e (loopProduct n x y)).1 = xorProduct n (e x).1 (e y).1 ∧
      ((e (loopProduct n x y)).2).val = loopProduct n ((e x).2).val ((e y).2).val

/-- The source's Hadamard algebra isomorphism from XOR
convolution to coordinatewise multiplication, with its exact
inverse normalization `N⁻¹=half^n`. -/
abbrev HadamardLinearEquivalence : Prop := ∀ half : R, half * 2 = 1 → ∀ n : ℕ,
  ∃ e : CayleyDickson.Coordinates R n ≃ₗ[R] CayleyDickson.Coordinates R n,
    (∀ x, e x = hadamard n x) ∧ (∀ z, e.symm z = (half ^ n) • hadamard n z) ∧
    ∀ x y, e (xorProduct n x y) = coordinateProduct n (e x) (e y)

/-- The diagonalized decomposition used by Algorithm `alg:loop`:
`x↦(Had(κx),εx)`, preserving pointwise/CD component products,
with the exact source inverse returning the signed coordinates. -/
abbrev LoopDiagonalizedEquivalence : Prop := ∀ half : R, half * 2 = 1 → ∀ n : ℕ,
  ∃ e : LoopCoordinates R n ≃ₗ[R] (CayleyDickson.Coordinates R n × CayleyDickson.Coordinates R n),
    (∀ x, e x = (hadamard n (quotientCoordinates x), evaluationCoordinates x)) ∧
    (∀ z, e.symm z = joinCoordinates half ((half ^ n) • hadamard n z.1) z.2) ∧
    ∀ x y, e (loopProduct n x y) =
      (coordinateProduct n (e x).1 (e y).1, CayleyDickson.multiply (fun _ => (-1 : R)) n (e x).2 (e y).2)

end Statements
end MachineProofs.LoopAlgebras

module

public import specs.Arithmetic.BilinearOperations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Bilinear extraction through actual real complex-coordinate ports

Source: `sources/literature/FastCD2026/paper.pdf`, proof of
Corollary 4.3. Each complex coefficient is represented by its
real and imaginary parts. These two coordinate conventions are
inverse fixed real-linear maps. A separated actual real program
for a complex bilinear map therefore gives a real bilinear
decomposition with exactly its counted real products.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe v w
variable {ι : Type v} {ο : Type w}

/-- Real/imaginary component extraction, as a fixed real-linear
map on an arbitrary indexed complex coefficient array. -/
noncomputable def complexCoordinateParts : (ι → ℂ) →ₗ[ℝ] (ι × Bool → ℝ) :=
  LinearMap.pi (fun o : ι × Bool =>
    (if o.2 then Complex.imLm else Complex.reLm).comp (LinearMap.proj o.1))

/-- Join each pair of real ports into its complex coefficient,
using the standard real-linear equivalence with `ℝ×ℝ`. -/
noncomputable def complexCoordinateJoin : (ι × Bool → ℝ) →ₗ[ℝ] (ι → ℂ) :=
  LinearMap.pi (fun i : ι => Complex.equivRealProdLm.symm.toLinearMap.comp
    ((LinearMap.proj (i, false) : (ι × Bool → ℝ) →ₗ[ℝ] ℝ).prod (LinearMap.proj (i, true))))

/-- The exact real-coordinate bilinear map of a given complex
bilinear map, obtained by restriction of scalars and fixed
input/output coordinate composition. -/
noncomputable def complexRealBilinear (f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] (ο → ℂ)) :
    (ι × Bool → ℝ) →ₗ[ℝ] (ι × Bool → ℝ) →ₗ[ℝ] (ο × Bool → ℝ) :=
  ((f.restrictScalars₁₂ ℝ ℝ).compl₁₂ complexCoordinateJoin complexCoordinateJoin).compr₂ complexCoordinateParts

namespace Statements

/-- Joining the two actual real parts is the literal complex
constructor with those real and imaginary coefficients. -/
abbrev ComplexCoordinateJoinValue : Prop := ∀ (data : ι × Bool → ℝ) i,
  complexCoordinateJoin data i = (⟨data (i, false), data (i, true)⟩ : ℂ)

/-- The two displayed real/complex coordinate maps are inverses. -/
abbrev ComplexCoordinateInverse : Prop :=
  (∀ z : ι → ℂ, complexCoordinateJoin (complexCoordinateParts z) = z) ∧
  (∀ data : ι × Bool → ℝ, complexCoordinateParts (complexCoordinateJoin data) = data)

/-- The bundled real bilinear map is precisely the source
complex map evaluated on the joined input coefficient arrays. -/
abbrev ComplexRealBilinearValue : Prop :=
  ∀ (f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] (ο → ℂ)) (x y : ι × Bool → ℝ),
    complexRealBilinear f x y = complexCoordinateParts (f (complexCoordinateJoin x) (complexCoordinateJoin y))

/-- Extracting the actual separated real products and changing
the two input and output coordinate conventions gives the source
real bilinear rank bound for the original complex map. -/
abbrev ComplexProgramBilinearRank [Fintype ο] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (p : Program ℝ (Bool × (ι × Bool)) (ο × Bool))
    (f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] (ο → ℂ)), p.SeparatedProducts →
    p.Computes (fun input => complexCoordinateParts
      (f (complexCoordinateJoin (fun j => input (false, j))) (complexCoordinateJoin (fun j => input (true, j))))) →
    HasBilinearRankAtMost (R := ℝ) (fun x y => f x y) p.variableProducts

end Statements
end MachineProofs.Arithmetic

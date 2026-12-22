module

public import specs.«2609.11588».PackedCoordinates
public import specs.LoopAlgebras.Decomposition
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The standard free modules and their imaginary coordinates

Source: `sources/2609.11588/main.tex`, Section 2, the assertions
that `A_n` is free of rank `2^n` and `A_n=R⊕V_n` with
`V_n` free of rank `2^n-1`; also the standard-basis convention
in `sources/quasilinear-loop-algebras/main.tex`, Section 2.

The full basis consists of coordinate unit vectors. The
imaginary coordinate submodule is the kernel of the unit
coordinate; under invertibility of two it is exactly the
source's `conjugate x=-x` space. Its basis and coordinate
equivalence use the already specified nonunit read/insert
maps, so the structural ranks refer to the actual program
coordinates. Basis existence is stated for every coefficient
ring; numerical `finrank` assertions assume a nontrivial ring.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u
variable (R : Type u) [CommRing R]

/-- The recursively concatenated standard basis `e_i` of
the source coordinate module `A_n`. -/
noncomputable def coordinateModuleBasis (n : ℕ) : Module.Basis (Fin n → Bool) R (Coordinates R n) :=
  Pi.basisFun R (Fin n → Bool)

/-- The vectors with zero scalar coordinate. The inverse-of-two
condition is used below to identify this kernel with `V_n`. -/
def imaginaryCoordinateSubmodule (n : ℕ) : Submodule R (Coordinates R n) :=
  (LinearMap.proj (fun _ : Fin n => false) : Coordinates R n →ₗ[R] R).ker

variable {R}

/-- Read precisely the nonunit coordinates of an imaginary
vector, in the same indexing used by the recursive kernel. -/
def readImaginaryCoordinates (n : ℕ) :
    imaginaryCoordinateSubmodule R n →ₗ[R] (NonunitIndex n → R) :=
  (restrictNonunit n).comp (imaginaryCoordinateSubmodule R n).subtype

/-- Insert the stored coordinates and certify that the unit
coordinate is zero. No division or arithmetic is performed. -/
def insertImaginaryCoordinates (n : ℕ) :
    (NonunitIndex n → R) →ₗ[R] imaginaryCoordinateSubmodule R n :=
  LinearMap.codRestrict (imaginaryCoordinateSubmodule R n) (insertNonunit n) (by
    intro x
    change (insertNonunit n x) (fun _ => false) = 0
    simp [insertNonunit])

namespace Statements

/-- The full basis consists of the literal coordinate unit
vectors in the source's fixed standard order. -/
abbrev CoordinateModuleBasisApply : Prop := ∀ (n : ℕ) (i j : Fin n → Bool),
  coordinateModuleBasis R n i j = if j = i then 1 else 0

/-- There are exactly `N=2^n` standard basis indices. -/
abbrev CoordinateModuleBasisCard : Prop := ∀ n : ℕ, Fintype.card (Fin n → Bool) = 2 ^ n

/-- The first standard vector is exactly the algebra unit. -/
abbrev CoordinateModuleUnitBasis : Prop := ∀ n : ℕ,
  coordinateModuleBasis R n (fun _ => false) = unitVector n

/-- This is the same standard basis used in the signed-XOR
and loop-algebra decomposition proofs, after changing scalars. -/
abbrev CoordinateModuleLoopBasis : Prop := ∀ (n : ℕ) (i : Fin n → Bool),
  coordinateModuleBasis R n i = LoopAlgebras.coefficientBasis R n i

/-- The full source coordinate module is free over `R`. -/
abbrev CoordinateModuleFree : Prop := ∀ n : ℕ, Module.Free R (Coordinates R n)

/-- Under the paper's assumption that two is invertible,
the coordinate kernel is exactly its imaginary subspace. -/
abbrev ImaginaryCoordinateSubmoduleIff : Prop := ∀ half : R, half * 2 = 1 →
  ∀ (n : ℕ) (x : Coordinates R n), x ∈ imaginaryCoordinateSubmodule R n ↔ IsImaginary x

/-- Inserting and reading an imaginary coordinate array
recovers every one of its stored nonunit entries. -/
abbrev ImaginaryCoordinatesReadInsert : Prop := ∀ (n : ℕ) (x : NonunitIndex n → R),
  readImaginaryCoordinates n (insertImaginaryCoordinates n x) = x

/-- Reading and reinserting any vector in the coordinate
kernel recovers the vector itself, including its zero unit entry. -/
abbrev ImaginaryCoordinatesInsertRead : Prop := ∀ (n : ℕ) (x : imaginaryCoordinateSubmodule R n),
  insertImaginaryCoordinates n (readImaginaryCoordinates n x) = x

/-- The imaginary module has exactly the program's free
nonunit coordinate system, with the literal read/insert maps. -/
abbrev ImaginaryCoordinatesEquiv : Prop := ∀ n : ℕ,
  ∃ equiv : imaginaryCoordinateSubmodule R n ≃ₗ[R] (NonunitIndex n → R),
    equiv.toLinearMap = readImaginaryCoordinates n ∧ equiv.symm.toLinearMap = insertImaginaryCoordinates n

/-- Section 2's scalar–imaginary direct sum is an actual
linear equivalence, with the specified scalar projection,
imaginary projection, and inverse scalar insertion plus addition. -/
abbrev ScalarImaginaryModuleEquiv : Prop := ∀ n : ℕ,
  ∃ equiv : Coordinates R n ≃ₗ[R] (R × imaginaryCoordinateSubmodule R n),
    (∀ x, (equiv x).1 = realPart x ∧ (equiv x).2.val = imaginaryPart x) ∧
    ∀ (r : R) (imaginary : imaginaryCoordinateSubmodule R n),
      equiv.symm (r, imaginary) = scalar n r + imaginary.val

/-- The imaginary basis consists exactly of the nonunit
standard coordinate vectors, transported through the actual
insertion map; no arbitrary coordinate representation is chosen. -/
abbrev ImaginaryCoordinateBasis : Prop := by
  classical
  exact ∀ n : ℕ, ∃ basis : Module.Basis (NonunitIndex n) R (imaginaryCoordinateSubmodule R n),
    ∀ i, (basis i).val = insertNonunit n (Pi.single i 1)

/-- The source imaginary module is free over every `R`. -/
abbrev ImaginaryCoordinateModuleFree : Prop := ∀ n : ℕ,
  Module.Free R (imaginaryCoordinateSubmodule R n)

/-- The numerical full-module rank over a nontrivial
commutative coefficient ring is precisely `2^n`. -/
abbrev CoordinateModuleFinrank [Nontrivial R] : Prop := ∀ n : ℕ,
  Module.finrank R (Coordinates R n) = 2 ^ n

/-- The corresponding imaginary-module rank is `2^n-1`,
including the zero-dimensional imaginary space at level zero. -/
abbrev ImaginaryCoordinateModuleFinrank [Nontrivial R] : Prop := ∀ n : ℕ,
  Module.finrank R (imaginaryCoordinateSubmodule R n) = 2 ^ n - 1

end Statements
end MachineProofs.CayleyDickson

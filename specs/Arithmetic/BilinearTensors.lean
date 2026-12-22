module

public import specs.Arithmetic.Bilinear
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Bilinear complexity and the actual multiplication tensor

Source: `sources/2609.11588/main.tex`, Section 4.1's definition
of bilinear complexity and its identification with tensor rank
over a field. The source tensor is in U*⊗V*⊗W. Parentheses below
are U*⊗(V*⊗W); a rank-one term has three independent factors.

The general definitions use actual Mathlib tensor products and
the minimum number of pure three-factor summands. The finite-free
coordinate equivalence proves that this minimum is exactly the
existing linear-form decomposition bound. The equivalence holds
over a commutative ring, so in particular over every source field.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w t z z'
variable {R : Type u} [CommRing R]
variable {U : Type v} {V : Type w} {W : Type t}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module R U] [Module R V] [Module R W]

/-- The source's actual order-three tensor space, with the two
input duals and the output module as separate tensor factors. -/
abbrev BilinearTensor (R : Type u) (U : Type v) (V : Type w) (W : Type t)
    [CommRing R] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W] :=
  TensorProduct R (Module.Dual R U) (TensorProduct R (Module.Dual R V) W)

/-- A sum of r decomposable three-factor tensors. Zero summands
are allowed, so this expresses rank at most r. -/
def HasTensorRankAtMost (T : BilinearTensor R U V W) (r : ℕ) : Prop :=
  ∃ (L : Fin r → Module.Dual R U) (M : Fin r → Module.Dual R V) (weight : Fin r → W),
    T = ∑ j, TensorProduct.tmul R (L j) (TensorProduct.tmul R (M j) (weight j))

/-- Tensor rank is the least number of pure three-factor terms.
Existence and attainment of this minimum are proved below. -/
noncomputable def bilinearTensorRank (T : BilinearTensor R U V W) : ℕ :=
  sInf {r : ℕ | HasTensorRankAtMost T r}

variable {α : Type z} {β : Type z'} [Fintype α] [Fintype β]
variable {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]

/-- The canonical contraction for arbitrary modules supplied
with finite bases, as in the source's general definition of
bilinear complexity. No coordinate-module specialization is
required for this equivalence. -/
noncomputable def bilinearTensorEquivOfBases (bU : Module.Basis α R U)
    (bV : Module.Basis β R V) (W : Type t) [AddCommGroup W] [Module R W] :
    BilinearTensor R U V W ≃ₗ[R] U →ₗ[R] V →ₗ[R] W := by
  classical
  exact (TensorProduct.congr (LinearEquiv.refl R (Module.Dual R U))
    (dualTensorHomEquivOfBasis (N := W) bV)).trans
      (dualTensorHomEquivOfBasis (N := V →ₗ[R] W) bU)

/-- The canonical finite-coordinate contraction
U*⊗(V*⊗W) ≃ Hom(U,Hom(V,W)), using the standard input bases. -/
noncomputable def bilinearTensorEquiv (ι : Type v) (κ : Type w) (W : Type t)
    [Fintype ι] [Fintype κ] [AddCommGroup W] [Module R W] :
    BilinearTensor R (ι → R) (κ → R) W ≃ₗ[R]
      ((ι → R) →ₗ[R] (κ → R) →ₗ[R] W) := by
  classical
  exact bilinearTensorEquivOfBases (Pi.basisFun R ι) (Pi.basisFun R κ) W

/-- The literal structure-constant tensor in the fixed input
bases. For a bilinear map f, it is its multiplication tensor;
the reconstruction theorem below establishes that correspondence. -/
noncomputable def coordinateBilinearTensor (f : (ι → R) → (κ → R) → W) :
    BilinearTensor R (ι → R) (κ → R) W := by
  classical
  exact ∑ i : ι, ∑ j : κ,
    TensorProduct.tmul R (LinearMap.proj i)
      (TensorProduct.tmul R (LinearMap.proj j) (f (Pi.single i 1) (Pi.single j 1)))

namespace Statements

/-- Arbitrary finite summand indices can be relabelled by Fin r. -/
abbrev FiniteIndexedTensorRank (α : Type z) [Fintype α] : Prop :=
  ∀ (L : α → Module.Dual R U) (M : α → Module.Dual R V) (weight : α → W),
    HasTensorRankAtMost (∑ j, TensorProduct.tmul R (L j) (TensorProduct.tmul R (M j) (weight j)))
      (Fintype.card α)

/-- Padding a tensor decomposition by zero terms preserves it. -/
abbrev TensorRankZero : Prop := ∀ r : ℕ,
  HasTensorRankAtMost (0 : BilinearTensor R U V W) r

/-- The source's rank-one tensor has three independent factors. -/
abbrev TensorRankPure : Prop := ∀ (L : Module.Dual R U) (M : Module.Dual R V) (weight : W),
  HasTensorRankAtMost (TensorProduct.tmul R L (TensorProduct.tmul R M weight)) 1

/-- Concatenating decompositions bounds the rank of a sum. -/
abbrev TensorRankAddition : Prop := ∀ (T T' : BilinearTensor R U V W) (r s : ℕ),
  HasTensorRankAtMost T r → HasTensorRankAtMost T' s → HasTensorRankAtMost (T + T') (r + s)

/-- A decomposition can be padded to any larger bound. -/
abbrev TensorRankMonotone : Prop := ∀ (T : BilinearTensor R U V W) (r s : ℕ),
  r ≤ s → HasTensorRankAtMost T r → HasTensorRankAtMost T s

/-- Every algebraic tensor has a finite pure-tensor decomposition. -/
abbrev TensorRankExists : Prop := ∀ T : BilinearTensor R U V W,
  ∃ r : ℕ, HasTensorRankAtMost T r

/-- The minimum in the definition is attained, not a default
value coming from an empty set of decompositions. -/
abbrev TensorRankAttained : Prop := ∀ T : BilinearTensor R U V W,
  HasTensorRankAtMost T (bilinearTensorRank T)

/-- The numerical tensor-rank bound has exactly the usual
meaning: existence of at most r decomposable summands. -/
abbrev TensorRankLeIff : Prop := ∀ (T : BilinearTensor R U V W) (r : ℕ),
  bilinearTensorRank T ≤ r ↔ HasTensorRankAtMost T r

/-- Pure-tensor contraction for arbitrary finite free input
modules, with the chosen bases used only to package the isomorphism. -/
abbrev BilinearTensorPureEvaluationOfBases : Prop :=
  ∀ (bU : Module.Basis α R U) (bV : Module.Basis β R V)
    (L : Module.Dual R U) (M : Module.Dual R V) (weight : W) (x : U) (y : V),
    bilinearTensorEquivOfBases bU bV W
      (TensorProduct.tmul R L (TensorProduct.tmul R M weight)) x y = (L x * M y) • weight

/-- The source's general identification over arbitrary finite
free input modules: the actual tensor rank equals the minimum
length of a decomposition into separate input linear forms. -/
abbrev BilinearTensorRankOfBasesIff : Prop :=
  ∀ (bU : Module.Basis α R U) (bV : Module.Basis β R V)
    (f : U →ₗ[R] V →ₗ[R] W) (r : ℕ),
    bilinearTensorRank ((bilinearTensorEquivOfBases bU bV W).symm f) ≤ r ↔
      HasBilinearRankAtMost (R := R) (fun x y => f x y) r

/-- Contracting a pure tensor gives the source's product of
separate input linear forms followed by its fixed output vector. -/
abbrev BilinearTensorPureEvaluation : Prop :=
  ∀ (L : Module.Dual R (ι → R)) (M : Module.Dual R (κ → R)) (weight : W) (x : ι → R) (y : κ → R),
    bilinearTensorEquiv ι κ W (TensorProduct.tmul R L (TensorProduct.tmul R M weight)) x y =
      (L x * M y) • weight

/-- The inverse contraction is the literal tensor of structure
constants in the fixed standard bases. -/
abbrev BilinearTensorStructureConstants : Prop :=
  ∀ f : (ι → R) →ₗ[R] (κ → R) →ₗ[R] W,
    (bilinearTensorEquiv ι κ W).symm f = coordinateBilinearTensor (fun x y => f x y)

/-- The literal structure-constant tensor evaluates to the
original bilinear map on all operands. -/
abbrev BilinearTensorEvaluation : Prop :=
  ∀ (f : (ι → R) →ₗ[R] (κ → R) →ₗ[R] W) (x : ι → R) (y : κ → R),
    bilinearTensorEquiv ι κ W (coordinateBilinearTensor (fun a b => f a b)) x y = f x y

/-- The source's identification of bilinear complexity and
actual tensor rank, for every proposed numerical upper bound.
It holds over arbitrary commutative rings and hence over fields. -/
abbrev BilinearTensorRankIff : Prop :=
  ∀ (f : (ι → R) →ₗ[R] (κ → R) →ₗ[R] W) (r : ℕ),
    bilinearTensorRank (coordinateBilinearTensor (fun x y => f x y)) ≤ r ↔
      HasBilinearRankAtMost (R := R) (fun x y => f x y) r

end Statements
end MachineProofs.Arithmetic

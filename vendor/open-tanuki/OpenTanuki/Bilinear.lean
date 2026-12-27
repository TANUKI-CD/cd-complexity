import OpenTanuki.Tensor.Transform
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Free

/-! Bilinear maps between free modules of finite rank. In bases `bM`, `bN`, and `bP` a
bilinear map `f` has the coordinate tensor `T i j o := (bP.repr (f (bM i) (bN j))) o`.
Composing `f` with linear maps on the inputs and the output transforms its tensor, so the
rank does not depend on the bases. The rank of `f` is the rank of its tensor in any bases,
and composition with linear maps never raises it. -/

namespace OpenTanuki

open Finset Module

variable {R : Type*} [CommRing R] {m n k m' n' k' : ℕ}
variable {M N P M' N' P' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  [AddCommGroup P'] [Module R P']

/-- The coordinate tensor of a bilinear map in the given bases. -/
noncomputable def bilinearTensor (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N)
    (bP : Basis (Fin k) R P) (f : M →ₗ[R] N →ₗ[R] P) : Tensor m n k R :=
  fun i j o => bP.repr (f (bM i) (bN j)) o

/-- Composing with linear maps on the inputs and the output transforms the coordinate tensor. -/
theorem bilinearTensor_comp (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N)
    (bP : Basis (Fin k) R P) (bM' : Basis (Fin m') R M') (bN' : Basis (Fin n') R N')
    (bP' : Basis (Fin k') R P') (f : M →ₗ[R] N →ₗ[R] P) (f' : M' →ₗ[R] N' →ₗ[R] P')
    (g₁ : M' →ₗ[R] M) (g₂ : N' →ₗ[R] N) (h : P →ₗ[R] P')
    (hf : ∀ x y, f' x y = h (f (g₁ x) (g₂ y))) :
    bilinearTensor bM' bN' bP' f' =
      (bilinearTensor bM bN bP f).transform (Matrix.of fun i' i => bM.repr (g₁ (bM' i')) i)
        (Matrix.of fun j' j => bN.repr (g₂ (bN' j')) j)
        (Matrix.of fun o' o => bP'.repr (h (bP o)) o') := by
  funext i' j' o'
  have hP : ∀ z, bP'.repr (h z) o' = ∑ o, bP.repr z o * bP'.repr (h (bP o)) o' := by
    intro z
    conv_lhs => rw [← bP.sum_repr z]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  rw [Tensor.transform_apply]
  simp only [bilinearTensor, hf, Matrix.of_apply]
  conv_lhs => rw [← bM.sum_repr (g₁ (bM' i')), ← bN.sum_repr (g₂ (bN' j'))]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hP, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ => by ring

/-- Composition with linear maps never raises the rank of the coordinate tensor. -/
theorem tensorRank_bilinearTensor_comp_le (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N)
    (bP : Basis (Fin k) R P) (bM' : Basis (Fin m') R M') (bN' : Basis (Fin n') R N')
    (bP' : Basis (Fin k') R P') (f : M →ₗ[R] N →ₗ[R] P) (f' : M' →ₗ[R] N' →ₗ[R] P')
    (g₁ : M' →ₗ[R] M) (g₂ : N' →ₗ[R] N) (h : P →ₗ[R] P')
    (hf : ∀ x y, f' x y = h (f (g₁ x) (g₂ y))) :
    tensorRank (bilinearTensor bM' bN' bP' f') ≤ tensorRank (bilinearTensor bM bN bP f) := by
  rw [bilinearTensor_comp bM bN bP bM' bN' bP' f f' g₁ g₂ h hf]
  exact tensorRank_transform_le _ _ _ _

/-- The rank of the coordinate tensor does not depend on the bases. -/
theorem tensorRank_bilinearTensor_eq (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N)
    (bP : Basis (Fin k) R P) (bM' : Basis (Fin m') R M) (bN' : Basis (Fin n') R N)
    (bP' : Basis (Fin k') R P) (f : M →ₗ[R] N →ₗ[R] P) :
    tensorRank (bilinearTensor bM' bN' bP' f) = tensorRank (bilinearTensor bM bN bP f) :=
  le_antisymm
    (tensorRank_bilinearTensor_comp_le bM bN bP bM' bN' bP' f f LinearMap.id LinearMap.id
      LinearMap.id fun _ _ => rfl)
    (tensorRank_bilinearTensor_comp_le bM' bN' bP' bM bN bP f f LinearMap.id LinearMap.id
      LinearMap.id fun _ _ => rfl)

/-- Bilinear maps that agree through linear isomorphisms of the inputs and the output have
equal coordinate tensors in the transported bases. -/
theorem bilinearTensor_congr (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N)
    (bP : Basis (Fin k) R P) (f : M →ₗ[R] N →ₗ[R] P) (f' : M' →ₗ[R] N' →ₗ[R] P')
    (eM : M ≃ₗ[R] M') (eN : N ≃ₗ[R] N') (eP : P ≃ₗ[R] P')
    (hf : ∀ x y, f' (eM x) (eN y) = eP (f x y)) :
    bilinearTensor (bM.map eM) (bN.map eN) (bP.map eP) f' = bilinearTensor bM bN bP f := by
  funext i j o
  simp [bilinearTensor, hf]

section Rank

variable [StrongRankCondition R] [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
  [Module.Free R P] [Module.Finite R P]

/-- The rank of a bilinear map between free modules of finite rank. -/
noncomputable def bilinearRank (f : M →ₗ[R] N →ₗ[R] P) : ℕ :=
  tensorRank (bilinearTensor (Module.finBasis R M) (Module.finBasis R N) (Module.finBasis R P) f)

/-- The rank of a bilinear map is the rank of its coordinate tensor in any bases. -/
theorem bilinearRank_eq (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P)
    (f : M →ₗ[R] N →ₗ[R] P) : bilinearRank f = tensorRank (bilinearTensor bM bN bP f) :=
  tensorRank_bilinearTensor_eq bM bN bP _ _ _ f

variable [Module.Free R M'] [Module.Finite R M'] [Module.Free R N'] [Module.Finite R N']
  [Module.Free R P'] [Module.Finite R P']

/-- A bilinear map obtained from `f` by composition with linear maps has rank at most that
of `f`. Restrictions to subspaces and projections of the output are special cases. -/
theorem bilinearRank_comp_le (f : M →ₗ[R] N →ₗ[R] P) (f' : M' →ₗ[R] N' →ₗ[R] P')
    (g₁ : M' →ₗ[R] M) (g₂ : N' →ₗ[R] N) (h : P →ₗ[R] P')
    (hf : ∀ x y, f' x y = h (f (g₁ x) (g₂ y))) : bilinearRank f' ≤ bilinearRank f :=
  tensorRank_bilinearTensor_comp_le _ _ _ _ _ _ f f' g₁ g₂ h hf

/-- Isomorphic bilinear maps have equal rank. -/
theorem bilinearRank_congr (f : M →ₗ[R] N →ₗ[R] P) (f' : M' →ₗ[R] N' →ₗ[R] P')
    (eM : M ≃ₗ[R] M') (eN : N ≃ₗ[R] N') (eP : P ≃ₗ[R] P')
    (hf : ∀ x y, f' (eM x) (eN y) = eP (f x y)) : bilinearRank f' = bilinearRank f := by
  rw [bilinearRank_eq ((Module.finBasis R M).map eM) ((Module.finBasis R N).map eN)
    ((Module.finBasis R P).map eP) f', bilinearTensor_congr _ _ _ f f' eM eN eP hf]
  rfl

end Rank

end OpenTanuki

import OpenTanuki.Tensor.Sum

/-! The Kronecker (tensor) product of two tensors, indexed by pairs of
coordinates through `finProdFinEquiv`, and the unit tensor. The rank of a
Kronecker product is at most the product of the ranks, which gives recursive
constructions such as Strassen's algorithm. A Kronecker product with the unit
tensor of size `N` is `N` independent copies of a tensor. -/

namespace OpenTanuki

open Finset

variable {R : Type*} [CommRing R] {m n k m' n' k' r s : ℕ}

/-- The Kronecker product of two vectors, indexed by pairs. -/
def kronVec (v : Vec m R) (w : Vec m' R) : Vec (m * m') R :=
  fun i => v (finProdFinEquiv.symm i).1 * w (finProdFinEquiv.symm i).2

namespace Tensor

/-- The Kronecker product: `(T.kron T') (i, i') (j, j') (o, o') = T i j o * T' i' j' o'`. -/
def kron (T : Tensor m n k R) (T' : Tensor m' n' k' R) : Tensor (m * m') (n * n') (k * k') R :=
  fun i j o =>
    T (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm o).1 *
      T' (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm o).2

/-- The unit tensor of size `N`, with coefficient one exactly on the diagonal. It is the
multiplication tensor of the algebra `R^N`. -/
def unit (N : ℕ) : Tensor N N N R := fun i j o => if i = j ∧ j = o then 1 else 0

@[simp] theorem kron_apply (T : Tensor m n k R) (T' : Tensor m' n' k' R) (i : Fin m) (j : Fin n)
    (o : Fin k) (i' : Fin m') (j' : Fin n') (o' : Fin k') :
    T.kron T' (finProdFinEquiv (i, i')) (finProdFinEquiv (j, j')) (finProdFinEquiv (o, o')) =
      T i j o * T' i' j' o' := by
  simp [kron]

end Tensor

namespace Decomposition

variable {T : Tensor m n k R} {T' : Tensor m' n' k' R}

/-- The pairwise Kronecker products of the terms of two decompositions. -/
def kron (d : Decomposition T r) (d' : Decomposition T' s) : Decomposition (T.kron T') (r * s) where
  a t := kronVec (d.a (finProdFinEquiv.symm t).1) (d'.a (finProdFinEquiv.symm t).2)
  b t := kronVec (d.b (finProdFinEquiv.symm t).1) (d'.b (finProdFinEquiv.symm t).2)
  c t := kronVec (d.c (finProdFinEquiv.symm t).1) (d'.c (finProdFinEquiv.symm t).2)
  coefficients i j o := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Tensor.kron, kronVec, Equiv.symm_apply_apply, d.coefficients, d'.coefficients,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    ring

/-- The diagonal decomposition of the unit tensor. -/
def unit (N : ℕ) : Decomposition (Tensor.unit N : Tensor N N N R) N where
  a t := Pi.single t 1
  b t := Pi.single t 1
  c t := Pi.single t 1
  coefficients i j o := by
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        by_cases hio : i = o
        · subst hio
          simp [Tensor.unit]
        · simp [Tensor.unit, hio, Ne.symm hio]
      · simp [Tensor.unit, hij, Pi.single_apply, Ne.symm hij]
    · intro t _ ht
      simp [Pi.single_apply, Ne.symm ht]
    · simp

end Decomposition

theorem tensorRank_kron_le (T : Tensor m n k R) (T' : Tensor m' n' k' R) :
    tensorRank (T.kron T') ≤ tensorRank T * tensorRank T' := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  obtain ⟨d'⟩ := hasDecomposition_tensorRank T'
  exact tensorRank_le (d.kron d')

theorem tensorRank_unit_le (N : ℕ) : tensorRank (Tensor.unit N : Tensor N N N R) ≤ N :=
  tensorRank_le (Decomposition.unit N)

/-- `N` independent copies of `T` have rank at most `N` times the rank of `T`. -/
theorem tensorRank_kron_unit_le (N : ℕ) (T : Tensor m n k R) :
    tensorRank ((Tensor.unit N : Tensor N N N R).kron T) ≤ N * tensorRank T :=
  (tensorRank_kron_le _ T).trans (Nat.mul_le_mul_right _ (tensorRank_unit_le N))

end OpenTanuki

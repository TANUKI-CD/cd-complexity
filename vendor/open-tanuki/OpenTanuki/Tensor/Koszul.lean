import OpenTanuki.Tensor.Flattening
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The Koszul flattening of the first mode with `p = 1`, the map
`A ⊗ B* → Λ²A ⊗ C` that sends `e_i ⊗ β_j` to `∑ l, (e_i ∧ e_l) ⊗ T(e_l, β_j)`.
The exterior square is indexed by pairs `(u, v)` with `u < v`, and the columns
with `u ≥ v` are zero. A pure tensor `a ⊗ b ⊗ c` goes to a matrix of rank at most
`m - 1`, because the combination of its rows weighted by `a` vanishes, so the rank
of the flattening of `T` is at most `(m - 1)` times the tensor rank of `T`. Other
modes are reached through `Tensor.cycle`, and Koszul flattenings of higher degree
and other Young flattenings enter as further `FlatteningMethod`s. -/

namespace OpenTanuki

open Finset Matrix

variable {F : Type*} [Field F] {m n k : ℕ}

namespace Tensor

/-- The Koszul flattening of the first mode with `p = 1`. -/
def koszulFirst {R : Type*} [CommRing R] (T : Tensor m n k R) :
    Matrix (Fin m × Fin n) ((Fin m × Fin m) × Fin k) R :=
  fun ij col =>
    if col.1.1 < col.1.2 then
      (if ij.1 = col.1.1 then T col.1.2 ij.2 col.2 else 0) -
        (if ij.1 = col.1.2 then T col.1.1 ij.2 col.2 else 0)
    else 0

end Tensor

/-- The `A`-factor of the Koszul flattening of a pure tensor: row `i` is `e_i ∧ a`,
paired with `c`. -/
private def wedgeRows (a : Vec m F) (c : Vec k F) : Matrix (Fin m) ((Fin m × Fin m) × Fin k) F :=
  fun i col =>
    if col.1.1 < col.1.2 then
      ((if i = col.1.1 then a col.1.2 else 0) - (if i = col.1.2 then a col.1.1 else 0)) * c col.2
    else 0

private theorem koszulFirst_pure_eq (a : Vec m F) (b : Vec n F) (c : Vec k F) :
    (Tensor.pure a b c).koszulFirst =
      Matrix.of (fun ij i'' => if ij.1 = i'' then b ij.2 else 0 : Fin m × Fin n → Fin m → F) *
        wedgeRows a c := by
  funext ij col
  rw [mul_apply, Finset.sum_eq_single ij.1]
  · simp only [Tensor.koszulFirst, Tensor.pure, wedgeRows, Matrix.of_apply]
    split_ifs <;> ring
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- The rows of `wedgeRows a c` weighted by `a` sum to zero. -/
private theorem wedgeRows_transpose_mulVec (a : Vec m F) (c : Vec k F) :
    (wedgeRows a c)ᵀ *ᵥ a = 0 := by
  funext col
  simp only [mulVec, dotProduct, transpose_apply, wedgeRows, Pi.zero_apply]
  split_ifs with h
  · simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  · simp

private theorem rank_wedgeRows_le (a : Vec m F) (c : Vec k F) : (wedgeRows a c).rank ≤ m - 1 := by
  by_cases ha : a = 0
  · subst ha
    have : wedgeRows (0 : Vec m F) c = 0 := by
      funext i col
      simp [wedgeRows]
    rw [this, Matrix.rank_zero]
    exact Nat.zero_le _
  rw [← Matrix.rank_transpose]
  have hker : 0 < Module.finrank F (LinearMap.ker (wedgeRows a c)ᵀ.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨a, by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact wedgeRows_transpose_mulVec a c⟩,
        fun h => ha (congrArg Subtype.val h)⟩
  have hsum := LinearMap.finrank_range_add_finrank_ker (wedgeRows a c)ᵀ.mulVecLin
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
  unfold Matrix.rank
  omega

/-- The Koszul flattening of the first mode is a flattening method with `s = m - 1`. -/
theorem koszulFirst_method :
    FlatteningMethod (fun T : Tensor m n k F => T.koszulFirst) (m - 1) where
  map_zero := by
    funext ij col
    simp [Tensor.koszulFirst]
  map_add T T' := by
    funext ij col
    simp only [Tensor.koszulFirst, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> ring
  rank_pure_le a b c := by
    rw [koszulFirst_pure_eq]
    exact (Matrix.rank_mul_le_right _ _).trans (rank_wedgeRows_le a c)

/-- Strassen's bound through the Koszul flattening: its rank is at most `m - 1` times the
tensor rank. -/
theorem rank_koszulFirst_le (T : Tensor m n k F) :
    T.koszulFirst.rank ≤ (m - 1) * tensorRank T :=
  koszulFirst_method.rank_le T

end OpenTanuki

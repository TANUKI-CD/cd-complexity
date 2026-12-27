import OpenTanuki.Tensor.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Flattenings and the lower bounds they give. A flattening method is a map from
tensors to matrices that is additive and sends every pure tensor to a matrix of
rank at most `s`. It bounds the rank of `T` below by the rank of its matrix divided
by `s`. The three ordinary flattenings have `s = 1`. Koszul flattenings, in
`OpenTanuki.Tensor.Koszul`, are further instances. A nonzero minor or a right inverse
of a square submatrix certifies a lower bound on the rank of the matrix. -/

namespace OpenTanuki

open Finset Matrix

variable {F : Type*} [Field F] {m n k r q : ℕ}

section MatrixRank

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A scaled right inverse gives an inverse after mapping into any field where the scale is nonzero. -/
theorem map_mul_inv_smul_eq_one {R : Type*} [CommSemiring R] (f : R →+* F)
    (A B : Matrix (Fin q) (Fin q) R) {d : R} (h : A * B = d • 1) (hd : f d ≠ 0) :
    A.map f * ((f d)⁻¹ • B.map f) = 1 := by
  rw [Matrix.mul_smul, ← Matrix.map_mul, h, Matrix.map_smul' f d 1 (map_mul f),
    Matrix.map_one f (map_zero f) (map_one f), smul_smul, inv_mul_cancel₀ hd, one_smul]

omit [Fintype ι] in
/-- The rank of a sum of matrices is at most the sum of the ranks. -/
theorem matrix_rank_add_le (A B : Matrix ι κ F) : (A + B).rank ≤ A.rank + B.rank := by
  classical
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank F (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank F ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

omit [Fintype ι] in
theorem matrix_rank_sum_le {α : Type*} [DecidableEq α] (s : Finset α) (M : α → Matrix ι κ F) :
    (∑ t ∈ s, M t).rank ≤ ∑ t ∈ s, (M t).rank := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

omit [Fintype ι] in
/-- A square submatrix with nonzero determinant certifies the rank of a matrix. -/
theorem le_rank_of_det_submatrix_ne_zero (A : Matrix ι κ F) (rows : Fin q → ι) (cols : Fin q → κ)
    (h : (A.submatrix rows cols).det ≠ 0) : q ≤ A.rank := by
  have e := Matrix.rank_of_det_ne_zero h
  simp only [Fintype.card_fin] at e
  exact e ▸ Matrix.rank_submatrix_le A rows cols

omit [Fintype ι] in
/-- A right inverse of a square submatrix certifies the rank of the original matrix. -/
theorem le_rank_of_mul_submatrix_eq_one {R : Type*} [CommSemiring R] [StrongRankCondition R]
    (A : Matrix ι κ R) (rows : Fin q → ι) (cols : Fin q → κ) (B : Matrix (Fin q) (Fin q) R)
    (h : A.submatrix rows cols * B = 1) : q ≤ A.rank := by
  calc q = (A.submatrix rows cols * B).rank := by rw [h, Matrix.rank_one, Fintype.card_fin]
    _ ≤ (A.submatrix rows cols).rank := Matrix.rank_mul_le_left _ _
    _ ≤ A.rank := Matrix.rank_submatrix_le A rows cols

end MatrixRank

namespace Tensor

variable {R : Type*} [CommRing R]

/-- The first flattening: rows indexed by the first mode, columns by the other two. -/
def flatFirst (T : Tensor m n k R) : Matrix (Fin m) (Fin n × Fin k) R :=
  fun i jo => T i jo.1 jo.2

/-- The second flattening: rows indexed by the second mode. -/
def flatSecond (T : Tensor m n k R) : Matrix (Fin n) (Fin k × Fin m) R := T.cycle.flatFirst

/-- The third flattening: rows indexed by the third mode. -/
def flatThird (T : Tensor m n k R) : Matrix (Fin k) (Fin m × Fin n) R := T.cycle.cycle.flatFirst

end Tensor

/-- A flattening method: an additive map to matrices sending each pure tensor to a matrix of
rank at most `s`. -/
structure FlatteningMethod {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Tensor m n k F → Matrix ι κ F) (s : ℕ) : Prop where
  map_zero : Φ 0 = 0
  map_add : ∀ T T', Φ (T + T') = Φ T + Φ T'
  rank_pure_le : ∀ a b c, (Φ (Tensor.pure a b c)).rank ≤ s

namespace FlatteningMethod

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {Φ : Tensor m n k F → Matrix ι κ F} {s : ℕ}

theorem map_sum (h : FlatteningMethod Φ s) {α : Type*} [DecidableEq α] (u : Finset α)
    (T : α → Tensor m n k F) : Φ (∑ t ∈ u, T t) = ∑ t ∈ u, Φ (T t) := by
  induction u using Finset.induction_on with
  | empty => simpa using h.map_zero
  | insert t u ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, h.map_add, ih]

/-- The rank of the matrix of `T` is at most `s` times the length of any decomposition. -/
theorem rank_le_of_decomposition (h : FlatteningMethod Φ s) {T : Tensor m n k F}
    (d : Decomposition T r) : (Φ T).rank ≤ s * r := by
  rw [d.eq_sum, h.map_sum]
  calc (∑ t, Φ (Tensor.pure (d.a t) (d.b t) (d.c t))).rank
      ≤ ∑ t, (Φ (Tensor.pure (d.a t) (d.b t) (d.c t))).rank := matrix_rank_sum_le _ _
    _ ≤ ∑ _t : Fin r, s := Finset.sum_le_sum fun t _ => h.rank_pure_le _ _ _
    _ = s * r := by simp [mul_comm]

/-- The rank of the matrix of `T` is at most `s` times the tensor rank of `T`. -/
theorem rank_le (h : FlatteningMethod Φ s) (T : Tensor m n k F) : (Φ T).rank ≤ s * tensorRank T := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  exact h.rank_le_of_decomposition d

/-- A nonzero `q × q` minor of the matrix of `T` gives `q ≤ s * tensorRank T`. -/
theorem le_of_det_ne_zero (h : FlatteningMethod Φ s) (T : Tensor m n k F) (rows : Fin q → ι)
    (cols : Fin q → κ) (hdet : ((Φ T).submatrix rows cols).det ≠ 0) : q ≤ s * tensorRank T :=
  (le_rank_of_det_submatrix_ne_zero _ rows cols hdet).trans (h.rank_le T)

/-- A right inverse of a `q × q` submatrix of the flattening gives `q ≤ s * tensorRank T`. -/
theorem le_of_mul_eq_one (h : FlatteningMethod Φ s) (T : Tensor m n k F) (rows : Fin q → ι)
    (cols : Fin q → κ) (B : Matrix (Fin q) (Fin q) F) (hB : (Φ T).submatrix rows cols * B = 1) :
    q ≤ s * tensorRank T :=
  (le_rank_of_mul_submatrix_eq_one _ rows cols B hB).trans (h.rank_le T)

/-- A flattening method for tensors with the modes cycled gives one for the original tensors. -/
theorem comp_cycle {Φ : Tensor n k m F → Matrix ι κ F} (h : FlatteningMethod Φ s) :
    FlatteningMethod (fun T : Tensor m n k F => Φ T.cycle) s where
  map_zero := h.map_zero
  map_add T T' := h.map_add T.cycle T'.cycle
  rank_pure_le a b c := by simpa using h.rank_pure_le b c a

end FlatteningMethod

/-- The first flattening is a flattening method with `s = 1`. -/
theorem flatFirst_method : FlatteningMethod (fun T : Tensor m n k F => T.flatFirst) 1 where
  map_zero := rfl
  map_add _ _ := rfl
  rank_pure_le a b c := by
    have e : (Tensor.pure a b c).flatFirst = Matrix.vecMulVec a (fun jo => b jo.1 * c jo.2) := by
      funext i jo
      simp [Tensor.flatFirst, Tensor.pure, Matrix.vecMulVec_apply, mul_assoc]
    rw [e]
    exact Matrix.rank_vecMulVec_le _ _

theorem rank_flatFirst_le (T : Tensor m n k F) : T.flatFirst.rank ≤ tensorRank T := by
  simpa using flatFirst_method.rank_le T

theorem rank_flatSecond_le (T : Tensor m n k F) : T.flatSecond.rank ≤ tensorRank T := by
  simpa [Tensor.flatSecond] using rank_flatFirst_le T.cycle

theorem rank_flatThird_le (T : Tensor m n k F) : T.flatThird.rank ≤ tensorRank T := by
  simpa [Tensor.flatThird] using rank_flatFirst_le T.cycle.cycle

/-- A tensor is concise when none of its three flattenings has a nonzero kernel on the left,
that is, when each mode is used in full. -/
def IsConcise (T : Tensor m n k F) : Prop :=
  T.flatFirst.rank = m ∧ T.flatSecond.rank = n ∧ T.flatThird.rank = k

/-- The rank of a concise tensor is at least each of its three dimensions. -/
theorem IsConcise.le_tensorRank {T : Tensor m n k F} (h : IsConcise T) :
    max m (max n k) ≤ tensorRank T := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have a := rank_flatFirst_le T
  have b := rank_flatSecond_le T
  have c := rank_flatThird_le T
  omega

end OpenTanuki

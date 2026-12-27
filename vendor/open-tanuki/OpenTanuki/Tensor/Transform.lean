import OpenTanuki.Tensor.Rank
import Mathlib.Data.Matrix.Mul

/-! Linear changes of the three modes. Restricting an input to a subspace,
composing the output with a linear map, and changing bases are all instances of
`Tensor.transform`, and none of them raises the rank. Two tensors that are
restrictions of each other have the same rank, which covers isomorphic algebras
and every relabeling of coordinates. -/

namespace OpenTanuki

open Finset Matrix

variable {R : Type*} [CommRing R] {m n k m' n' k' m'' n'' k'' r : ℕ}

namespace Tensor

/-! Linear maps on one mode at a time. -/

/-- Apply `P` to the first mode: `(mapFirst P T) i' j o = ∑ i, P i' i * T i j o`. -/
def mapFirst (P : Matrix (Fin m') (Fin m) R) (T : Tensor m n k R) : Tensor m' n k R :=
  fun i' j o => ∑ i, P i' i * T i j o

/-- Apply `Q` to the second mode. -/
def mapSecond (Q : Matrix (Fin n') (Fin n) R) (T : Tensor m n k R) : Tensor m n' k R :=
  fun i j' o => ∑ j, Q j' j * T i j o

/-- Apply `S` to the third mode. -/
def mapThird (S : Matrix (Fin k') (Fin k) R) (T : Tensor m n k R) : Tensor m n k' R :=
  fun i j o' => ∑ o, S o' o * T i j o

section Modes

variable (P : Matrix (Fin m') (Fin m) R) (Q : Matrix (Fin n') (Fin n) R) (S : Matrix (Fin k') (Fin k) R)

theorem mapFirst_pure (a : Vec m R) (b : Vec n R) (c : Vec k R) :
    mapFirst P (pure a b c) = pure (P *ᵥ a) b c := by
  funext i' j o
  simp only [mapFirst, pure, mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mapSecond_pure (a : Vec m R) (b : Vec n R) (c : Vec k R) :
    mapSecond Q (pure a b c) = pure a (Q *ᵥ b) c := by
  funext i j' o
  simp only [mapSecond, pure, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem mapThird_pure (a : Vec m R) (b : Vec n R) (c : Vec k R) :
    mapThird S (pure a b c) = pure a b (S *ᵥ c) := by
  funext i j o'
  simp only [mapThird, pure, mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  ring

theorem mapFirst_sum {ι : Type*} (s : Finset ι) (U : ι → Tensor m n k R) :
    mapFirst P (∑ t ∈ s, U t) = ∑ t ∈ s, mapFirst P (U t) := by
  funext i' j o
  simp only [mapFirst, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem mapSecond_sum {ι : Type*} (s : Finset ι) (U : ι → Tensor m n k R) :
    mapSecond Q (∑ t ∈ s, U t) = ∑ t ∈ s, mapSecond Q (U t) := by
  funext i j' o
  simp only [mapSecond, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem mapThird_sum {ι : Type*} (s : Finset ι) (U : ι → Tensor m n k R) :
    mapThird S (∑ t ∈ s, U t) = ∑ t ∈ s, mapThird S (U t) := by
  funext i j o'
  simp only [mapThird, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

@[simp] theorem mapFirst_one (T : Tensor m n k R) : mapFirst 1 T = T := by
  funext i j o
  simp [mapFirst, one_apply]

@[simp] theorem mapSecond_one (T : Tensor m n k R) : mapSecond 1 T = T := by
  funext i j o
  simp [mapSecond, one_apply]

@[simp] theorem mapThird_one (T : Tensor m n k R) : mapThird 1 T = T := by
  funext i j o
  simp [mapThird, one_apply]

theorem mapFirst_mapFirst (P' : Matrix (Fin m'') (Fin m') R) (T : Tensor m n k R) :
    mapFirst P' (mapFirst P T) = mapFirst (P' * P) T := by
  funext i'' j o
  simp only [mapFirst, mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro i' _
  ring

theorem mapSecond_mapSecond (Q' : Matrix (Fin n'') (Fin n') R) (T : Tensor m n k R) :
    mapSecond Q' (mapSecond Q T) = mapSecond (Q' * Q) T := by
  funext i j'' o
  simp only [mapSecond, mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro j' _
  ring

theorem mapThird_mapThird (S' : Matrix (Fin k'') (Fin k') R) (T : Tensor m n k R) :
    mapThird S' (mapThird S T) = mapThird (S' * S) T := by
  funext i j o''
  simp only [mapThird, mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro o' _
  ring

theorem mapFirst_mapSecond (T : Tensor m n k R) :
    mapFirst P (mapSecond Q T) = mapSecond Q (mapFirst P T) := by
  funext i' j' o
  simp only [mapFirst, mapSecond, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mapFirst_mapThird (T : Tensor m n k R) :
    mapFirst P (mapThird S T) = mapThird S (mapFirst P T) := by
  funext i' j o'
  simp only [mapFirst, mapThird, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mapSecond_mapThird (T : Tensor m n k R) :
    mapSecond Q (mapThird S T) = mapThird S (mapSecond Q T) := by
  funext i j' o'
  simp only [mapSecond, mapThird, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Modes

/-- The image of `T` under the linear maps `P`, `Q`, and `S` on the three modes. On
bilinear maps this is `(x', y') ↦ S (T (Pᵀ x', Qᵀ y'))`, so restricting an input to
a subspace and composing the output with a linear map are special cases. -/
def transform (T : Tensor m n k R) (P : Matrix (Fin m') (Fin m) R) (Q : Matrix (Fin n') (Fin n) R)
    (S : Matrix (Fin k') (Fin k) R) : Tensor m' n' k' R :=
  mapFirst P (mapSecond Q (mapThird S T))

theorem transform_apply (T : Tensor m n k R) (P : Matrix (Fin m') (Fin m) R)
    (Q : Matrix (Fin n') (Fin n) R) (S : Matrix (Fin k') (Fin k) R) (i' : Fin m') (j' : Fin n')
    (o' : Fin k') :
    T.transform P Q S i' j' o' = ∑ i, P i' i * ∑ j, Q j' j * ∑ o, S o' o * T i j o := rfl

theorem transform_pure (a : Vec m R) (b : Vec n R) (c : Vec k R) (P : Matrix (Fin m') (Fin m) R)
    (Q : Matrix (Fin n') (Fin n) R) (S : Matrix (Fin k') (Fin k) R) :
    (pure a b c).transform P Q S = pure (P *ᵥ a) (Q *ᵥ b) (S *ᵥ c) := by
  simp [transform, mapThird_pure, mapSecond_pure, mapFirst_pure]

theorem transform_sum {ι : Type*} (s : Finset ι) (U : ι → Tensor m n k R)
    (P : Matrix (Fin m') (Fin m) R) (Q : Matrix (Fin n') (Fin n) R) (S : Matrix (Fin k') (Fin k) R) :
    (∑ t ∈ s, U t).transform P Q S = ∑ t ∈ s, (U t).transform P Q S := by
  simp [transform, mapThird_sum, mapSecond_sum, mapFirst_sum]

theorem transform_transform (T : Tensor m n k R) (P : Matrix (Fin m') (Fin m) R)
    (Q : Matrix (Fin n') (Fin n) R) (S : Matrix (Fin k') (Fin k) R)
    (P' : Matrix (Fin m'') (Fin m') R) (Q' : Matrix (Fin n'') (Fin n') R)
    (S' : Matrix (Fin k'') (Fin k') R) :
    (T.transform P Q S).transform P' Q' S' = T.transform (P' * P) (Q' * Q) (S' * S) := by
  simp only [transform]
  rw [← mapFirst_mapThird, ← mapSecond_mapThird, mapThird_mapThird, ← mapFirst_mapSecond,
    mapSecond_mapSecond, mapFirst_mapFirst]

@[simp] theorem transform_one (T : Tensor m n k R) : T.transform 1 1 1 = T := by
  simp [transform]

/-- Relabeling and selecting coordinates in each mode. -/
def reindex (T : Tensor m n k R) (f : Fin m' → Fin m) (g : Fin n' → Fin n) (h : Fin k' → Fin k) :
    Tensor m' n' k' R :=
  fun i j o => T (f i) (g j) (h o)

end Tensor

namespace Decomposition

variable {T : Tensor m n k R}

/-- Transform every term. -/
def transform (d : Decomposition T r) (P : Matrix (Fin m') (Fin m) R)
    (Q : Matrix (Fin n') (Fin n) R) (S : Matrix (Fin k') (Fin k) R) :
    Decomposition (T.transform P Q S) r :=
  ofEq (fun t => P *ᵥ d.a t) (fun t => Q *ᵥ d.b t) (fun t => S *ᵥ d.c t) <| by
    conv_lhs => rw [d.eq_sum]
    rw [Tensor.transform_sum]
    simp [Tensor.transform_pure]

/-- Relabel and select coordinates in every term. -/
def reindex (d : Decomposition T r) (f : Fin m' → Fin m) (g : Fin n' → Fin n) (h : Fin k' → Fin k) :
    Decomposition (T.reindex f g h) r where
  a t i := d.a t (f i)
  b t j := d.b t (g j)
  c t o := d.c t (h o)
  coefficients i j o := d.coefficients (f i) (g j) (h o)

end Decomposition

theorem tensorRank_transform_le (T : Tensor m n k R) (P : Matrix (Fin m') (Fin m) R)
    (Q : Matrix (Fin n') (Fin n) R) (S : Matrix (Fin k') (Fin k) R) :
    tensorRank (T.transform P Q S) ≤ tensorRank T := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  exact tensorRank_le (d.transform P Q S)

theorem tensorRank_reindex_le (T : Tensor m n k R) (f : Fin m' → Fin m) (g : Fin n' → Fin n)
    (h : Fin k' → Fin k) : tensorRank (T.reindex f g h) ≤ tensorRank T := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  exact tensorRank_le (d.reindex f g h)

/-- Invertible changes of basis in the three modes preserve the rank. -/
theorem tensorRank_transform_eq (T : Tensor m n k R) (P : Matrix (Fin m') (Fin m) R)
    (Q : Matrix (Fin n') (Fin n) R) (S : Matrix (Fin k') (Fin k) R)
    (P' : Matrix (Fin m) (Fin m') R) (Q' : Matrix (Fin n) (Fin n') R) (S' : Matrix (Fin k) (Fin k') R)
    (hP : P' * P = 1) (hQ : Q' * Q = 1) (hS : S' * S = 1) :
    tensorRank (T.transform P Q S) = tensorRank T := by
  apply le_antisymm (tensorRank_transform_le T P Q S)
  have h := tensorRank_transform_le (T.transform P Q S) P' Q' S'
  rwa [Tensor.transform_transform, hP, hQ, hS, Tensor.transform_one] at h

/-- `T'` is a restriction of `T`: it is the image of `T` under linear maps on the three modes. -/
def IsRestriction (T' : Tensor m' n' k' R) (T : Tensor m n k R) : Prop :=
  ∃ P Q S, T' = T.transform P Q S

/-- Restrictions of each other, as isomorphic tensors are. -/
def Equivalent (T' : Tensor m' n' k' R) (T : Tensor m n k R) : Prop :=
  IsRestriction T' T ∧ IsRestriction T T'

theorem IsRestriction.tensorRank_le {T' : Tensor m' n' k' R} {T : Tensor m n k R}
    (h : IsRestriction T' T) : tensorRank T' ≤ tensorRank T := by
  obtain ⟨P, Q, S, rfl⟩ := h
  exact tensorRank_transform_le T P Q S

theorem IsRestriction.refl (T : Tensor m n k R) : IsRestriction T T := ⟨1, 1, 1, by simp⟩

theorem IsRestriction.trans {T'' : Tensor m'' n'' k'' R} {T' : Tensor m' n' k' R}
    {T : Tensor m n k R} (h₁ : IsRestriction T'' T') (h₂ : IsRestriction T' T) :
    IsRestriction T'' T := by
  obtain ⟨P', Q', S', rfl⟩ := h₁
  obtain ⟨P, Q, S, rfl⟩ := h₂
  exact ⟨P' * P, Q' * Q, S' * S, Tensor.transform_transform T P Q S P' Q' S'⟩

theorem Equivalent.tensorRank_eq {T' : Tensor m' n' k' R} {T : Tensor m n k R}
    (h : Equivalent T' T) : tensorRank T' = tensorRank T :=
  le_antisymm h.1.tensorRank_le h.2.tensorRank_le

theorem Equivalent.symm {T' : Tensor m' n' k' R} {T : Tensor m n k R} (h : Equivalent T' T) :
    Equivalent T T' := ⟨h.2, h.1⟩

theorem Equivalent.trans {T'' : Tensor m'' n'' k'' R} {T' : Tensor m' n' k' R}
    {T : Tensor m n k R} (h₁ : Equivalent T'' T') (h₂ : Equivalent T' T) : Equivalent T'' T :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

end OpenTanuki

import OpenTanuki.Tensor.Transform

/-! The direct sum of two tensors, the multiplication tensor of a product of two
algebras and of two independent bilinear maps. Its rank is at most the sum of
the ranks and at least each of them. -/

namespace OpenTanuki

open Finset

variable {R : Type*} [CommRing R] {m n k m' n' k' r s : ℕ}

/-- The vector `v` placed in the first block of coordinates. -/
def inlVec (v : Vec m R) : Vec (m + m') R := Fin.append v 0

/-- The vector `v` placed in the second block of coordinates. -/
def inrVec (v : Vec m' R) : Vec (m + m') R := Fin.append 0 v

namespace Tensor

/-- The block-diagonal tensor with blocks `T` and `T'`. -/
def directSum (T : Tensor m n k R) (T' : Tensor m' n' k' R) : Tensor (m + m') (n + n') (k + k') R :=
  fun i j o =>
    Fin.addCases (motive := fun _ => R)
      (fun i₁ => Fin.addCases (motive := fun _ => R)
        (fun j₁ => Fin.addCases (motive := fun _ => R) (fun o₁ => T i₁ j₁ o₁) (fun _ => 0) o)
        (fun _ => 0) j)
      (fun i₂ => Fin.addCases (motive := fun _ => R) (fun _ => 0)
        (fun j₂ => Fin.addCases (motive := fun _ => R) (fun _ => 0) (fun o₂ => T' i₂ j₂ o₂) o) j) i

variable (T : Tensor m n k R) (T' : Tensor m' n' k' R)

@[simp] theorem directSum_left (i : Fin m) (j : Fin n) (o : Fin k) :
    T.directSum T' (Fin.castAdd m' i) (Fin.castAdd n' j) (Fin.castAdd k' o) = T i j o := by
  simp [directSum]

@[simp] theorem directSum_right (i : Fin m') (j : Fin n') (o : Fin k') :
    T.directSum T' (Fin.natAdd m i) (Fin.natAdd n j) (Fin.natAdd k o) = T' i j o := by
  simp [directSum]

/-- The first block is a restriction of the direct sum. -/
theorem reindex_directSum_left :
    (T.directSum T').reindex (Fin.castAdd m') (Fin.castAdd n') (Fin.castAdd k') = T := by
  funext i j o
  simp [reindex]

/-- The second block is a restriction of the direct sum. -/
theorem reindex_directSum_right :
    (T.directSum T').reindex (Fin.natAdd m) (Fin.natAdd n) (Fin.natAdd k) = T' := by
  funext i j o
  simp [reindex]

end Tensor

namespace Decomposition

variable {T : Tensor m n k R} {T' : Tensor m' n' k' R}

/-- The terms of the two decompositions, each placed in its own block. -/
def directSum (d : Decomposition T r) (d' : Decomposition T' s) :
    Decomposition (T.directSum T') (r + s) where
  a := Fin.append (fun t => inlVec (d.a t)) (fun t => inrVec (d'.a t))
  b := Fin.append (fun t => inlVec (d.b t)) (fun t => inrVec (d'.b t))
  c := Fin.append (fun t => inlVec (d.c t)) (fun t => inrVec (d'.c t))
  coefficients i j o := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      induction o using Fin.addCases <;>
      simp [Tensor.directSum, Fin.sum_univ_add, inlVec, inrVec, d.coefficients, d'.coefficients]

end Decomposition

theorem tensorRank_directSum_le (T : Tensor m n k R) (T' : Tensor m' n' k' R) :
    tensorRank (T.directSum T') ≤ tensorRank T + tensorRank T' := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  obtain ⟨d'⟩ := hasDecomposition_tensorRank T'
  exact tensorRank_le (d.directSum d')

theorem tensorRank_le_directSum_left (T : Tensor m n k R) (T' : Tensor m' n' k' R) :
    tensorRank T ≤ tensorRank (T.directSum T') := by
  have h := tensorRank_reindex_le (T.directSum T') (Fin.castAdd m') (Fin.castAdd n') (Fin.castAdd k')
  rwa [Tensor.reindex_directSum_left] at h

theorem tensorRank_le_directSum_right (T : Tensor m n k R) (T' : Tensor m' n' k' R) :
    tensorRank T' ≤ tensorRank (T.directSum T') := by
  have h := tensorRank_reindex_le (T.directSum T') (Fin.natAdd m) (Fin.natAdd n) (Fin.natAdd k)
  rwa [Tensor.reindex_directSum_right] at h

end OpenTanuki

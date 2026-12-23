module

public import proofs.Octonions.Split
public import OctonionRank.Zorn

/-! Coordinate decompositions and bilinear decompositions have the same lengths. -/

set_option autoImplicit false

public section

namespace MachineProofs.Octonions

open Arithmetic Arithmetic.Proofs

universe u v w z t
variable {R : Type u} [CommRing R] {m n k : ℕ}

private def coordinateForm {ι : Type v} [Fintype ι] (a : ι → R) : (ι → R) →ₗ[R] R :=
  ∑ i, a i • LinearMap.proj i

private theorem coordinateForm_single {ι : Type v} [Fintype ι] [DecidableEq ι] (a : ι → R) (i : ι) :
    coordinateForm a (Pi.single i 1) = a i := by
  classical
  simp [coordinateForm, LinearMap.sum_apply, Pi.single_apply, mul_ite, eq_comm]

section Coordinates

variable {ι : Type v} {κ : Type w} {ζ : Type z}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {r : ℕ}

/-- A coefficient decomposition of a bilinear map gives a bilinear formula of the same length. -/
theorem has_bilinear_rank_at_most_of_coefficients
    (f : (ι → R) →ₗ[R] (κ → R) →ₗ[R] (ζ → R))
    (a : Fin r → ι → R) (b : Fin r → κ → R) (c : Fin r → ζ → R)
    (h : ∀ i j o, f (Pi.single i 1) (Pi.single j 1) o = ∑ l, a l i * b l j * c l o) :
    HasBilinearRankAtMost (R := R) (fun x y => f x y) r := by
  let T := coordinateBilinearTensor (fun x y => f x y)
  apply (bilinear_tensor_rank_iff f r).mp
  apply (tensor_rank_le_iff T r).mpr
  refine ⟨fun l => coordinateForm (a l), fun l => coordinateForm (b l), c, ?_⟩
  apply (bilinearTensorEquiv ι κ (ζ → R)).injective
  apply (Pi.basisFun R ι).ext
  intro i
  apply (Pi.basisFun R κ).ext
  intro j
  funext o
  simpa only [T, bilinear_tensor_evaluation, _root_.map_sum, LinearMap.sum_apply,
    bilinear_tensor_pure_evaluation, Pi.basisFun_apply, coordinateForm_single,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h i j o

/-- Applying a ring homomorphism to the structure constants carries a bilinear formula along. -/
theorem has_bilinear_rank_at_most_map_coefficients {S : Type t} [CommRing S] (φ : R →+* S)
    (f : (ι → R) →ₗ[R] (κ → R) →ₗ[R] (ζ → R))
    (g : (ι → S) →ₗ[S] (κ → S) →ₗ[S] (ζ → S))
    (hc : ∀ i j o, g (Pi.single i 1) (Pi.single j 1) o = φ (f (Pi.single i 1) (Pi.single j 1) o))
    (hr : HasBilinearRankAtMost (R := R) (fun x y => f x y) r) :
    HasBilinearRankAtMost (R := S) (fun x y => g x y) r := by
  obtain ⟨L, M, c, h⟩ := hr
  refine has_bilinear_rank_at_most_of_coefficients g (fun l i => φ (L l (Pi.single i 1)))
    (fun l j => φ (M l (Pi.single j 1))) (fun l o => φ (c l o)) ?_
  intro i j o
  rw [hc]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] using
    congrArg (fun x : ζ → R => φ (x o)) (h (Pi.single i 1) (Pi.single j 1))

end Coordinates

/-- A bilinear formula is equivalent to a coefficient decomposition in the standard bases. -/
theorem has_bilinear_rank_at_most_iff_archive_decomposition
    (f : (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin k → R)) (r : ℕ) :
    HasBilinearRankAtMost (R := R) (fun x y => f x y) r ↔
      OctonionRank.HasDecomposition (fun i j o => f (Pi.single i 1) (Pi.single j 1) o) r := by
  classical
  constructor
  · rintro ⟨L, M, c, h⟩
    refine ⟨⟨fun t i => L t (Pi.single i 1), fun t j => M t (Pi.single j 1), c, ?_⟩⟩
    intro i j o
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (h (Pi.single i 1) (Pi.single j 1)) o
  · rintro ⟨d⟩
    exact has_bilinear_rank_at_most_of_coefficients f d.a d.b d.c d.coefficients

/-- The minimum length agrees for coordinate tensors and actual three-factor tensors. -/
theorem archive_tensor_rank_eq_bilinear_tensor_rank
    (f : (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin k → R)) :
    OctonionRank.tensorRank (fun i j o => f (Pi.single i 1) (Pi.single j 1) o) =
      bilinearTensorRank (coordinateBilinearTensor (fun x y => f x y)) := by
  let A := fun (i : Fin m) (j : Fin n) (o : Fin k) => f (Pi.single i 1) (Pi.single j 1) o
  let T := coordinateBilinearTensor (fun x y => f x y)
  apply le_antisymm
  · obtain ⟨d⟩ := (has_bilinear_rank_at_most_iff_archive_decomposition f (bilinearTensorRank T)).mp
      ((bilinear_tensor_rank_iff f (bilinearTensorRank T)).mp le_rfl)
    exact OctonionRank.tensorRank_le d
  · exact (bilinear_tensor_rank_iff f (OctonionRank.tensorRank A)).mpr
      ((has_bilinear_rank_at_most_iff_archive_decomposition f (OctonionRank.tensorRank A)).mpr
        (OctonionRank.rank_hasDecomposition A))

theorem splitMultiply_eq_zorn (x y : Fin 8 → R) : splitMultiply x y = OctonionRank.zorn x y := rfl

theorem split_tensor_rank_eq_zorn :
    bilinearTensorRank (splitMultiplicationTensor R) =
      OctonionRank.tensorRank (OctonionRank.zornTensor : OctonionRank.Tensor 8 8 8 R) := by
  have hz : (fun (i j o : Fin 8) => splitMultiply (Pi.single i (1 : R)) (Pi.single j 1) o) =
      (OctonionRank.zornTensor : OctonionRank.Tensor 8 8 8 R) := by
    funext i j o
    exact congrFun (splitMultiply_eq_zorn (Pi.single i 1) (Pi.single j 1)) o
  simpa only [splitMultiplicationTensor, splitMultiply_bilinear, hz] using
    (archive_tensor_rank_eq_bilinear_tensor_rank (splitMultiplyBilinear (R := R))).symm

end MachineProofs.Octonions

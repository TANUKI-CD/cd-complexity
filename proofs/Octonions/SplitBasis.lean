module

public import proofs.Octonions.RankBridge
public import proofs.«2609.11588».TensorRank
import proofs.«2609.11588».Coefficients
import proofs.Arithmetic.BilinearOperations
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-! The all-positive Cayley–Dickson octonions and the Zorn octonions have equivalent products. -/

set_option autoImplicit false

public section

namespace MachineProofs.Octonions.Proofs

open Arithmetic CayleyDickson Matrix

universe u v

private def octonionBits : Fin 8 → Fin 3 → Bool :=
  ![![false, false, false], ![false, false, true], ![false, true, false], ![false, true, true],
    ![true, false, false], ![true, false, true], ![true, true, false], ![true, true, true]]

private theorem octonionBits_bijective : Function.Bijective octonionBits := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  change ∀ i j : Fin 8, octonionBits i = octonionBits j → i = j
  decide +kernel

private noncomputable def octonionIndex : Fin 8 ≃ (Fin 3 → Bool) :=
  Equiv.ofBijective octonionBits octonionBits_bijective

private def zornBasis : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
  ![1, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1, 1],
  ![0, 0, 1, -1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, -1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 1],
  ![1, -1, 0, 0, 0, 0, 0, 0]]

private def toZorn {R : Type u} [CommRing R] (x : Coordinates R 3) : Fin 8 → R :=
  zornBasis.map (Int.castRingHom R) *ᵥ (x ∘ octonionBits)

private theorem map_toZorn {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (x : Coordinates R 3) :
    (fun k => f (toZorn x k)) = toZorn (mapCoefficients f 3 x) := by
  funext k
  unfold toZorn
  rw [RingHom.map_mulVec]
  have h : (zornBasis.map (Int.castRingHom R)).map f = zornBasis.map (Int.castRingHom S) := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, map_intCast]
  rw [h]
  rfl

private theorem map_single {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Fin 3 → Bool) :
    mapCoefficients f 3 (Pi.single a (1 : R)) = Pi.single a 1 := by
  funext b
  by_cases hb : b = a <;> simp [mapCoefficients, hb]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem zorn_basis_products (i : Fin 8) : ∀ j k : Fin 8,
    toZorn (multiply (fun _ => (1 : ℤ)) 3
      (Pi.single (octonionBits i) 1) (Pi.single (octonionBits j) 1)) k =
    splitMultiply (toZorn (Pi.single (octonionBits i) (1 : ℤ)))
      (toZorn (Pi.single (octonionBits j) 1)) k := by
  fin_cases i <;> decide +kernel

private theorem split_mul_basis {R : Type u} [CommRing R] (i j : Fin 8) :
    toZorn (multiply (fun _ => (1 : R)) 3
      (Pi.single (octonionBits i) 1) (Pi.single (octonionBits j) 1)) =
    splitMultiply (toZorn (Pi.single (octonionBits i) (1 : R)))
      (toZorn (Pi.single (octonionBits j) 1)) := by
  let f := Int.castRingHom R
  have h := congrArg (fun x : Fin 8 → ℤ => fun k => f (x k)) (funext (zorn_basis_products i j))
  have h' : (fun k => f (splitMultiply (toZorn (Pi.single (octonionBits i) (1 : ℤ)))
      (toZorn (Pi.single (octonionBits j) 1)) k)) =
      splitMultiply (fun k => f (toZorn (Pi.single (octonionBits i) (1 : ℤ)) k))
        (fun k => f (toZorn (Pi.single (octonionBits j) (1 : ℤ)) k)) := by
    simpa only [splitMultiply_eq_zorn] using OctonionRank.map_zorn f
      (toZorn (Pi.single (octonionBits i) (1 : ℤ))) (toZorn (Pi.single (octonionBits j) 1))
  rw [h', map_toZorn, CayleyDickson.Proofs.map_multiply f, map_toZorn, map_toZorn,
    map_single, map_single] at h
  simpa only [map_one] using h

set_option maxRecDepth 8192 in
private theorem zorn_basis_products_inverse :
    zornBasisᵀ * zornBasis = (2 : ℤ) • 1 ∧ zornBasis * zornBasisᵀ = (2 : ℤ) • 1 := by
  constructor <;> ext i j <;> revert j <;> fin_cases i <;> decide +kernel

private theorem cast_two_identity {R : Type u} [CommRing R] :
    ((2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)).map (Int.castRingHom R) = (2 : R) • 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom,
    Int.cast_mul, Int.cast_ofNat, Matrix.one_apply]
  split <;> simp

private noncomputable def zornLinearEquiv {F : Type u} [Field F] (h₂ : (2 : F) ≠ 0) :
    Coordinates F 3 ≃ₗ[F] (Fin 8 → F) := by
  let P := zornBasis.map (Int.castRingHom F)
  let Q := (2 : F)⁻¹ • Pᵀ
  have hpq : P * Pᵀ = (2 : F) • 1 := by
    have h := congrArg (fun m : Matrix (Fin 8) (Fin 8) ℤ => m.map (Int.castRingHom F))
      zorn_basis_products_inverse.2
    rw [Matrix.map_mul, cast_two_identity] at h
    exact h
  have hqp : Pᵀ * P = (2 : F) • 1 := by
    have h := congrArg (fun m : Matrix (Fin 8) (Fin 8) ℤ => m.map (Int.castRingHom F))
      zorn_basis_products_inverse.1
    rw [Matrix.map_mul, cast_two_identity] at h
    exact h
  have hPQ : P * Q = 1 := by
    rw [show Q = (2 : F)⁻¹ • Pᵀ from rfl, Matrix.mul_smul, hpq, smul_smul,
      inv_mul_cancel₀ h₂, one_smul]
  have hQP : Q * P = 1 := by
    rw [show Q = (2 : F)⁻¹ • Pᵀ from rfl, Matrix.smul_mul, hqp, smul_smul,
      inv_mul_cancel₀ h₂, one_smul]
  let e : (Fin 8 → F) ≃ₗ[F] (Fin 8 → F) :=
    { toLinearMap := P.mulVecLin
      invFun := Q.mulVec
      left_inv := fun x => by
        change Q *ᵥ (P *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
      right_inv := fun x => by
        change P *ᵥ (Q *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec] }
  exact (LinearEquiv.funCongrLeft F F octonionIndex).trans e

private theorem zornLinearEquiv_apply {F : Type u} [Field F] (h₂ : (2 : F) ≠ 0)
    (x : Coordinates F 3) : zornLinearEquiv h₂ x = toZorn x := rfl

/-- The all-positive Cayley–Dickson octonions are linearly isomorphic to the Zorn product. -/
theorem split_cayley_dickson_equivalence {F : Type u} [Field F] (h₂ : (2 : F) ≠ 0) :
    ∃ e : Coordinates F 3 ≃ₗ[F] (Fin 8 → F), ∀ x y,
      e (multiply (fun _ => (1 : F)) 3 x y) = splitMultiply (e x) (e y) := by
  let e := zornLinearEquiv h₂
  obtain ⟨f, hf⟩ := CayleyDickson.Proofs.multiplication_bilinear_map (fun _ => (1 : F)) 3
  have h : f.compr₂ e.toLinearMap = splitMultiplyBilinear.compl₁₂ e.toLinearMap e.toLinearMap := by
    apply (Pi.basisFun F (Fin 3 → Bool)).ext
    intro a
    apply (Pi.basisFun F (Fin 3 → Bool)).ext
    intro b
    obtain ⟨i, rfl⟩ := octonionBits_bijective.surjective a
    obtain ⟨j, rfl⟩ := octonionBits_bijective.surjective b
    simpa only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, Pi.basisFun_apply,
      LinearEquiv.coe_coe, hf, splitMultiply_bilinear, e, zornLinearEquiv_apply] using
      split_mul_basis (R := F) i j
  refine ⟨e, fun x y => ?_⟩
  simpa only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hf,
    splitMultiply_bilinear] using congrArg (fun g => g x y) h

/-- The Cayley–Dickson and Zorn presentations assign the same rank to split multiplication. -/
theorem split_cayley_dickson_rank_eq {F : Type u} [Field F] (h₂ : (2 : F) ≠ 0) :
    bilinearTensorRank (multiplicationTensor (fun _ => (1 : F)) 3) =
      bilinearTensorRank (splitMultiplicationTensor F) := by
  obtain ⟨e, he⟩ := split_cayley_dickson_equivalence h₂
  have forward (r : ℕ) (h : HasBilinearRankAtMost (R := F) (multiply (fun _ => (1 : F)) 3) r) :=
    Arithmetic.Proofs.bilinear_rank_linear_composition _ r h
      e.symm.toLinearMap e.symm.toLinearMap e.toLinearMap
  have backward (r : ℕ) (h : HasBilinearRankAtMost (R := F) (splitMultiply (R := F)) r) :=
    Arithmetic.Proofs.bilinear_rank_linear_composition _ r h
      e.toLinearMap e.toLinearMap e.symm.toLinearMap
  have hl : (fun x y => e (multiply (fun _ => (1 : F)) 3 (e.symm x) (e.symm y))) =
      (splitMultiply (R := F)) := by
    funext x y
    simp only [he, e.apply_symm_apply]
  have hr : (fun x y => e.symm (splitMultiply (e x) (e y))) = multiply (fun _ => (1 : F)) 3 := by
    funext x y
    simp only [← he, e.symm_apply_apply]
  apply le_antisymm
  · apply (CayleyDickson.Proofs.multiplication_tensor_rank_iff _ 3 _).mpr
    have h := backward _ ((split_multiplication_tensor_rank_iff _).mp le_rfl)
    change HasBilinearRankAtMost (R := F) (fun x y => e.symm (splitMultiply (e x) (e y))) _ at h
    rwa [hr] at h
  · apply (split_multiplication_tensor_rank_iff _).mpr
    have h := forward _ ((CayleyDickson.Proofs.multiplication_tensor_rank_iff _ 3 _).mp le_rfl)
    change HasBilinearRankAtMost (R := F) (fun x y => e (multiply (fun _ => (1 : F)) 3
      (e.symm x) (e.symm y))) _ at h
    rwa [hl] at h

end MachineProofs.Octonions.Proofs

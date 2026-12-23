module

public import proofs.Octonions.SplitBasis
import proofs.«2609.11588».Coefficients
import proofs.«2609.11588».TowerScaling
import proofs.Arithmetic.BilinearOperations

/-! Scalar extension from the real division octonions to the complex split form can only lower rank. -/

set_option autoImplicit false

public section

namespace MachineProofs.Octonions.Proofs

open Arithmetic CayleyDickson

universe u v

private theorem cd_map_single {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (i : Fin n → Bool) :
    mapCoefficients φ n (Pi.single i (1 : R)) = Pi.single i 1 := by
  funext j
  by_cases hj : j = i <;> simp [mapCoefficients, hj]

/-- A bilinear formula for Cayley–Dickson multiplication extends with the coefficient ring. -/
theorem cayley_dickson_bilinear_rank_map {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (μ : ℕ → R) (n : ℕ) {r : ℕ}
    (h : HasBilinearRankAtMost (R := R) (multiply μ n) r) :
    HasBilinearRankAtMost (R := S) (multiply (fun k => φ (μ k)) n) r := by
  obtain ⟨f, hf⟩ := CayleyDickson.Proofs.multiplication_bilinear_map μ n
  obtain ⟨g, hg⟩ := CayleyDickson.Proofs.multiplication_bilinear_map (fun k => φ (μ k)) n
  have h' : HasBilinearRankAtMost (R := R) (fun x y => f x y) r := by simpa only [hf] using h
  have hc (i j k : Fin n → Bool) :
      g (Pi.single i 1) (Pi.single j 1) k = φ (f (Pi.single i 1) (Pi.single j 1) k) := by
    have he := CayleyDickson.Proofs.map_multiply φ μ n (Pi.single i 1) (Pi.single j 1)
    rw [cd_map_single, cd_map_single] at he
    rw [hg, hf]
    exact (congrFun he k).symm
  simpa only [hg] using has_bilinear_rank_at_most_map_coefficients φ f g hc h'

/-- The complex split rank is at most the real division octonion rank. -/
theorem split_complex_rank_le_real_division_rank :
    bilinearTensorRank (splitMultiplicationTensor ℂ) ≤
      bilinearTensorRank (multiplicationTensor (fun _ => (-1 : ℝ)) 3) := by
  let r := bilinearTensorRank (multiplicationTensor (fun _ => (-1 : ℝ)) 3)
  have hreal : HasBilinearRankAtMost (R := ℝ) (multiply (fun _ => (-1 : ℝ)) 3) r :=
    (CayleyDickson.Proofs.multiplication_tensor_rank_iff _ 3 r).mp le_rfl
  have hcomplex : HasBilinearRankAtMost (R := ℂ) (multiply (fun _ => (-1 : ℂ)) 3) r := by
    simpa only [map_neg, map_one] using
      cayley_dickson_bilinear_rank_map Complex.ofRealHom (fun _ => (-1 : ℝ)) 3 hreal
  obtain ⟨E, _, _, _, _, _, hE, _, _⟩ := CayleyDickson.Proofs.complex_split_tower_equivalence 3
  have he : (fun x y => E (multiply (fun _ => (-1 : ℂ)) 3 (E.symm x) (E.symm y))) =
      multiply (fun _ => (1 : ℂ)) 3 := by
    funext x y
    simp only [hE, E.apply_symm_apply]
  have hsplit := Arithmetic.Proofs.bilinear_rank_linear_composition _ r hcomplex
    E.symm.toLinearMap E.symm.toLinearMap E.toLinearMap
  change HasBilinearRankAtMost (R := ℂ)
    (fun x y => E (multiply (fun _ => (-1 : ℂ)) 3 (E.symm x) (E.symm y))) r at hsplit
  rw [he] at hsplit
  have hb : bilinearTensorRank (multiplicationTensor (fun _ => (1 : ℂ)) 3) ≤ r :=
    (CayleyDickson.Proofs.multiplication_tensor_rank_iff _ 3 r).mpr hsplit
  rw [split_cayley_dickson_rank_eq (by norm_num : (2 : ℂ) ≠ 0)] at hb
  exact hb

end MachineProofs.Octonions.Proofs

import CDComplexity.Cube.CopyThreshold
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Theorem C and Proposition 5.5

The integer threshold for the weighted cube implies both the real
logarithmic statement of the paper and the recurrence for the tree.
For the cube and the mirrors we can even drop the invertibility of two.
The transfer to multiplication still uses that assumption.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.LoopAlgebras
universe u

theorem cube_rank_55 : ∃ C : ℕ, CubeRank55.{u} C (2^39) := by
  obtain ⟨C,h⟩ := Cube.rank_all.{u}
  refine ⟨C,?_⟩
  intro R _ _ L m hL hm
  have hI : Fintype.card (Index m) = 2^m := by simp [Index]
  refine (h R L (Index m) hL (by rw [hI];exact Nat.pow_le_pow_right (by decide) hm)).mono ?_
  rw [hI,pow_add]
  exact le_of_eq (by ring)

theorem Cube.bits_real (n : ℕ) : bits n = ⌈Real.logb 2 (2*n)⌉₊ := by
  simpa [bits] using (Real.natCeil_logb_natCast 2 (2*n)).symm

theorem Cube.bits_factor {n : ℕ} (hn : 1 ≤ n) :
    (bits n:ℝ) ≤ 2 * Real.logb 2 (2*n) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : 1 ≤ Real.logb 2 (2*n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_one]
    linarith
  rw [bits_real]
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.logb 2 (2*n))]

/-- Proposition 5.5, including the ceiling in the first logarithm and
the unrounded logarithms of K and 2t. -/
theorem cube_rank_all :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : Type u) [CommRing R] [Nontrivial R],
      ∀ L K : ℕ, 1 ≤ L → 1 ≤ K →
        (let t := ⌈Real.logb 2 (2*L)⌉₊
         B*(t:ℝ)^4*(Real.logb 2 (2*t))^3 ≤ Real.logb 2 K) →
        TriRankLE (cube (R := R) (L := L) (I := Fin K)) (2^39*2^L*K) := by
  obtain ⟨C,h⟩ := Cube.rank_all.{u}
  refine ⟨8*C+1,by positivity,?_⟩
  intro R _ _ L K hL hK hh
  rw [←Cube.bits_real] at hh
  let t := Cube.bits L
  have ht := Cube.bits_pos hL
  have hd : 0 ≤ Real.logb 2 (2*t) := by
    have h' := Cube.bits_factor ht
    change (Cube.bits t:ℝ) ≤ 2 * Real.logb 2 (2*t) at h'
    linarith [Nat.cast_nonneg (α := ℝ) (Cube.bits t)]
  have hs : ((C*t^4*Cube.bits t^3:ℕ):ℝ) ≤ Real.logb 2 K := by
    push_cast
    apply le_trans _ hh
    calc
      _ ≤ C*(t:ℝ)^4*(2*Real.logb 2 (2*t))^3 := by gcongr;exact Cube.bits_factor ht
      _ = 8*C*(t:ℝ)^4*(Real.logb 2 (2*t))^3 := by ring
      _ ≤ (8*C+1)*(t:ℝ)^4*(Real.logb 2 (2*t))^3 := by gcongr;linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_natCast] at hs
  simpa only [Fintype.card_fin] using h R L (Fin K) hL (by
    rw [Fintype.card_fin]
    exact_mod_cast hs)

theorem cube_rank_bound : ∃ C D : ℕ, CubeRankBound.{u} C D (2^39) := by
  obtain ⟨C,h⟩ := cube_rank_55.{u}
  exact ⟨C,7,h.weaken⟩

/-- The exact-rank bound for the mirrors over every nonzero commutative ring. -/
theorem mirror_rank_bound :
    ∃ B : ℕ, ∀ (R : Type u) [CommRing R] [Nontrivial R],
      ∀ n : ℕ, omegaRank R n ≤ B * (1 + logStar n) * 2^n := by
  obtain ⟨_,_,h⟩ := cube_rank_bound.{u}
  exact mirror_rank_of_cube h

/-- Theorem C. The constant is independent of the ring and the level. -/
theorem theoremC :
    ∃ B : ℕ, ∀ (R : Type u) [CommRing R] [Nontrivial R], IsUnit (2 : R) →
      ∀ n : ℕ, omegaRank R n ≤ B * (1 + logStar n) * 2^n ∧
        cdRank R n ≤ B * (1 + logStar n) * 2^n := by
  obtain ⟨_,_,h⟩ := cube_rank_bound.{u}
  exact theoremC_of_cube h

end CDComplexity

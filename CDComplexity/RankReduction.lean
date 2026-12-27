import CDComplexity.RankIdentities

/-!
# Proposition 4.8, the two tensor-rank inequalities

Both ranks are the exact natural-number ranks of tensors over R. The
stronger estimates with descentCost are also useful for the recurrence.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.CayleyDickson MachineProofs.LoopAlgebras

variable {R : Type*} [CommRing R]

theorem exists_half (htwo : IsUnit (2 : R)) : ∃ h : R, h * 2 = 1 := by
  obtain ⟨u, hu⟩ := htwo
  exact ⟨↑u⁻¹, by rw [← hu]; exact u.inv_mul⟩

theorem map_half {S : Type*} [CommRing S] (φ : R →+* S) {h : R} (hh : h*2 = 1) :
    φ h * 2 = 1 := by simpa only [map_mul, map_ofNat, map_one] using congrArg φ hh

theorem rank_remainder (htwo : IsUnit (2 : R)) (n : ℕ) :
    TriRankLE (remainderForm (R := R) (n := n)) (3 * descentCost R * omegaRank R n) := by
  obtain ⟨half,hh⟩ := exists_half htwo
  unfold descentCost
  split
  · next h =>
      obtain ⟨ι,hi⟩ := h
      simpa using rank_remainder_split ι half hi hh n
  · let φ := algebraMap R (Quad R)
    have h := rank_remainder_split loopCoefficientRoot (φ half) root_sq (map_half φ hh) n
    have h' := h.descend (map_remainder φ)
    rw [mul_assoc]
    exact h'.mono (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (omegaRank_map φ n)))

theorem rank_corrected (htwo : IsUnit (2 : R)) (n : ℕ) :
    TriRankLE (correctedForm (R := R) (n := n)) (descentCost R * cdRank R (n+2)) := by
  obtain ⟨half,hh⟩ := exists_half htwo
  unfold descentCost
  split
  · next h =>
      obtain ⟨ι,hi⟩ := h
      simpa using rank_corrected_split ι half hi hh n
  · let φ := algebraMap R (Quad R)
    have h := rank_corrected_split loopCoefficientRoot (φ half) root_sq (map_half φ hh) n
    have h' := h.descend (map_corrected φ)
    exact h'.mono (Nat.mul_le_mul_left 3 (cdRank_map φ (n+2)))

theorem rank_forward_sharp (htwo : IsUnit (2 : R)) (n : ℕ) :
    cdRank R n ≤ 3 * 2^n + 3 * descentCost R * omegaRank R n := by
  apply cdRank_tri.mpr
  refine ((rank_scalarTerms R n).add (rank_remainder htwo n)).congr ?_
  intro x y z
  exact add_sub_cancel _ _

theorem rank_backward_sharp (htwo : IsUnit (2 : R)) (k : ℕ) :
    omegaRank R k ≤ 2^k + descentCost R * cdRank R (k+2) := by
  rw [add_comm]
  apply omegaRank_tri.mpr
  refine ((rank_corrected htwo k).sub (rank_diagonal R k)).rotate.rotate.congr ?_
  intro w x y
  exact add_sub_cancel_right _ _

/-- The two bounds of Proposition 4.8, also valid at level zero. -/
theorem rank_reductions (htwo : IsUnit (2 : R)) (n k : ℕ) :
    cdRank R n ≤ 3 * 2^n + 3 * rootDegree R ^ 2 * omegaRank R n ∧
    omegaRank R k ≤ 2^k + rootDegree R ^ 2 * cdRank R (k+2) := by
  have h := cost_le_square R
  constructor
  · exact (rank_forward_sharp htwo n).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h)) _)
  · exact (rank_backward_sharp htwo k).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

end CDComplexity

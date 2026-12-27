import CDComplexity.Cube.MatrixCount
import CDComplexity.TheoremC

/-!
# Uniform copy counts for Proposition 7.5 and Lemma 7.7

The construction works over arbitrary nonzero commutative rings. Its
two coefficient shifts and bit projections remove the hypotheses on
residue fields and on the number of maximal ideals.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open MachineProofs.Arithmetic
universe u

theorem bits_twice_factor {r : ℕ} (hr : 1 ≤ r) :
    (bits (bits r):ℝ) ≤ 4 * Real.logb 2 (Real.logb 2 (4*r)) := by
  have h : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have h₁ : 1 ≤ Real.logb 2 (2*r) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_one]
    linarith
  have h₂ : Real.logb 2 (4*r) = 1 + Real.logb 2 (2*r) := by
    rw [show (4:ℝ)*r = 2*(2*r) by ring, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num)]
  have h₃ : (bits r:ℝ) ≤ Real.logb 2 (4*r) := by
    rw [bits_real,h₂,add_comm]
    exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.logb 2 (2*r))).le
  have h₄ : 2 * (bits r:ℝ) ≤ (Real.logb 2 (4*r))^2 := by
    nlinarith [show 2 ≤ Real.logb 2 (4*r) by linarith]
  have ht := bits_pos hr
  have h₅ := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h₄
  rw [Real.logb_pow] at h₅
  norm_num at h₅
  linarith [bits_factor ht]

theorem width_log_le {r : ℕ} (hr : 1 ≤ r) (D : ℕ) :
    (width D (bits r) : ℝ) ≤
      (16*D+1:ℝ) * (Real.logb 2 (2*r))^2 * Real.logb 2 (Real.logb 2 (4*r)) := by
  have h₁ : 0 ≤ Real.logb 2 (2*r) := by
    linarith [bits_factor hr,Nat.cast_nonneg (α := ℝ) (bits r)]
  have h₂ : 0 ≤ Real.logb 2 (Real.logb 2 (4*r)) := by
    linarith [bits_twice_factor hr,Nat.cast_nonneg (α := ℝ) (bits (bits r))]
  unfold width
  push_cast
  calc
    _ ≤ D * (2 * Real.logb 2 (2*r))^2 * (4 * Real.logb 2 (Real.logb 2 (4*r))) := by
      gcongr
      · exact bits_factor hr
      · exact bits_twice_factor hr
    _ = 16*D * (Real.logb 2 (2*r))^2 * Real.logb 2 (Real.logb 2 (4*r)) := by ring
    _ ≤ _ := by gcongr;linarith

/-- Convert the real hypothesis of Proposition 7.5 into the bit budget. -/
theorem log_matrix_threshold {r K D : ℕ} (hr : 1 ≤ r) (hK : 1 ≤ K)
    (h : (16*D+1:ℝ) * (Real.logb 2 (2*r))^2 * Real.logb 2 (Real.logb 2 (4*r)) ≤
      Real.logb 2 K) : 2^(D * bits r^2 * bits (bits r)) ≤ K := by
  have hb := (width_log_le hr D).trans h
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast] at hb
  exact_mod_cast hb

/-- Rank of the map (w,X) ↦ (∑ᵢ wᵢ Λᵢ) X for K columns of data. -/
theorem shared_matrix_rank :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : Type u) [CommRing R] [Nontrivial R],
      ∀ r h₁ h₂ K : ℕ, 1 ≤ r → 1 ≤ K →
      C * (Real.logb 2 (2*r))^2 * Real.logb 2 (Real.logb 2 (4*r)) ≤ Real.logb 2 K →
      ∀ M : Fin r → Matrix (Fin h₁) (Fin h₂) R,
        HasBilinearRankAtMost (R := R) (rectangular (K := Fin K) M)
          (2^18 * (h₁ + h₂) * K) := by
  obtain ⟨D,h⟩ := rectangular_rank_bits.{u}
  refine ⟨16*D+1,by positivity,?_⟩
  intro R _ _ r h₁ h₂ K hr hK hk M
  have hb := log_matrix_threshold hr hK hk
  simpa only [Fintype.card_fin] using h R (Fin r) (Fin h₁) (Fin h₂) (Fin K)
    (by simpa using hr) (by simpa using hb) M

/-- Lemma 7.7. The number of shared copies can be chosen as a power of
two depending only on L. The same choice works over every nonzero
commutative ring, with no lower bound on residue field sizes. -/
theorem uniform_copies :
    ∃ B : ℕ, 0 < B ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ K : ℕ, 1 ≤ K ∧ (∃ a : ℕ, K = 2^a) ∧
        (let t := ⌈Real.logb 2 (2*L)⌉₊
         Real.logb 2 K ≤ (B:ℝ) * (t:ℝ)^4 * (Real.logb 2 (2*t))^3) ∧
        ∀ (R : Type u) [CommRing R] [Nontrivial R],
          TriRankLE (cube (R := R) (L := L) (I := Fin K)) (B * 2^L * K) := by
  obtain ⟨C,h⟩ := rank_all.{u}
  let B := 8*C + 2^39
  refine ⟨B, by unfold B; positivity, fun L hL => ?_⟩
  let t := bits L
  let a := C*t^4*bits t^3
  let K := 2^a
  refine ⟨K, Nat.one_le_pow _ _ (by decide), ⟨a,rfl⟩, ?_, ?_⟩
  · rw [← bits_real]
    change Real.logb 2 (↑(2^a : ℕ)) ≤ (B:ℝ) * (t:ℝ)^4 * (Real.logb 2 (2*t))^3
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have ht : 1 ≤ t := bits_pos hL
    have hd : 0 ≤ Real.logb 2 (2*t) := by
      linarith [bits_factor ht, Nat.cast_nonneg (α := ℝ) (bits t)]
    unfold a
    push_cast
    calc
      _ ≤ C*(t:ℝ)^4*(2*Real.logb 2 (2*t))^3 := by gcongr; exact bits_factor ht
      _ = 8*C*(t:ℝ)^4*(Real.logb 2 (2*t))^3 := by ring
      _ ≤ _ := by
        have hb : (8:ℝ)*C ≤ B := by exact_mod_cast (Nat.le_add_right (8*C) (2^39))
        gcongr
  · intro R _ _
    have bound := h R L (Fin K) hL (by rw [Fintype.card_fin])
    rw [Fintype.card_fin] at bound
    exact bound.mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

end CDComplexity.Cube

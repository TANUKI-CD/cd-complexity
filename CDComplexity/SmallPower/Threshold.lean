import CDComplexity.SmallPower.Split

/-!
# Removing the constant in the copy threshold

A single split reduces D+1 to D for D ≥ 1. Both halves may use one
more bit of copies, which is supplied by zero padding. Iteration changes
only the constant in the estimate.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
universe u

namespace SmallPower

variable {α C : ℝ} {L M m c d D : ℕ}

theorem split_cost (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hc : (c:ℝ) ≤ C*2^(m+1+L)*growth α L)
    (hd : (d:ℝ) ≤ C*2^(m+1+M)*growth α M) :
    ((2^M*(c+1)+2^L*(d+1)+1:ℕ):ℝ) ≤ (4*C+5)*2^(m+(M+L))*growth α (M+L) := by
  have hu := growth_one hα (M+L)
  have hv (k : ℕ) (h : k ≤ M+L) :
      (2:ℝ)^k ≤ 2^(m+(M+L))*growth α (M+L) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (h.trans (Nat.le_add_left _ m))).trans
      (le_mul_of_one_le_right (by positivity) hu)
  have h₁ := mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left
    (growth_mono hα (Nat.le_add_left L M)) (by positivity))) (by positivity : 0 ≤ (2:ℝ)^M)
  have h₂ := mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left
    (growth_mono hα (Nat.le_add_right M L)) (by positivity))) (by positivity : 0 ≤ (2:ℝ)^L)
  have h₃ := hv L (Nat.le_add_left L M)
  have h₄ := hv M (Nat.le_add_right M L)
  have h₅ := hv 0 (Nat.zero_le _)
  push_cast
  simp only [pow_add,pow_one,pow_zero] at h₁ h₂ h₃ h₄ h₅ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem drop (hD : 1 ≤ D) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (h : Long.{u} (D+1) α C) : Long.{u} D α (4*C+5) := by
  intro R _ _ h2 n m hn hm
  by_cases he : n = 1
  · subst n
    refine ⟨_,cube_direct R 1 m,?_⟩
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (growth_one hα 1))
    push_cast
    rw [pow_succ]
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]
  let L := n / 2
  let M := n - L
  have hh : M ≤ D*L+1 := by
    have := Nat.le_mul_of_pos_left L hD
    unfold M L at *
    omega
  have hu : (D+1)*M ≤ m+1 := by
    rw [show n = M+L by unfold M L;omega,mul_add] at hm
    rw [add_mul,one_mul]
    omega
  have hv := (Nat.mul_le_mul_left (D+1) (show L ≤ M by unfold M L;omega)).trans hu
  obtain ⟨c,pc,hc⟩ := h R h2 L _ (by unfold L;omega) hv
  obtain ⟨d,pd,hd⟩ := h R h2 M _ (by unfold M L;omega) hu
  rw [show n = M+L by unfold M L;omega]
  exact ⟨_,split_steps pc pd,split_cost hα hC hc hd⟩

theorem shorten (hα : 0 ≤ α) (hC : 0 ≤ C) (h : Long.{u} D α C) :
    ∃ B : ℝ, 0 ≤ B ∧ CubeArithBound.{u} α B := by
  induction D generalizing C with
  | zero =>
    exact ⟨C,hC,fun R _ _ h2 L m hl _ => h R h2 L m hl (by simp)⟩
  | succ D ih =>
    by_cases he : D = 0
    · subst D
      exact ⟨C,hC,fun R _ _ h2 L m hl hm => h R h2 L m hl (by simpa using hm)⟩
    exact ih (by positivity) (drop (by omega) hα hC h)

end SmallPower

/-- The weighted scalar cube admits every positive power of its dimension
at K ≥ 2^L, uniformly over the rings of Theorem B. -/
theorem cube_arithmetic_pos {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ CubeArithBound.{u} α C := by
  obtain ⟨_,_,hC,h⟩ := SmallPower.long.{u} hα
  exact SmallPower.shorten hα.le hC h

end CDComplexity

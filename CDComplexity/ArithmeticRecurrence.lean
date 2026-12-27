import CDComplexity.Arithmetic.Cut
import CDComplexity.Arithmetic.Loop

/-!
# The arithmetic recurrence

For any exponent α ≥ 1/2, the bounds for the scalar weighted cube
and the binary Fourier transform give the same exponent for each of
the three bilinear maps. There is no loss in α in this step.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity

universe u
variable {α C H : ℝ} {R : Type u} [CommRing R] [Nontrivial R] {n m L : ℕ}

def growth (α : ℝ) (n : ℕ) := (1+n:ℝ)^α

theorem growth_one (hα : 0 ≤ α) (n : ℕ) : 1 ≤ growth α n :=
  Real.one_le_rpow (by simp) hα

theorem growth_pos (α : ℝ) (n : ℕ) : 0 < growth α n := by
  unfold growth
  positivity

theorem growth_mono (hα : 0 ≤ α) : Monotone (growth α) := by
  intro i j hij
  unfold growth
  gcongr

theorem growth_shift (hα : 0 ≤ α) (n : ℕ) : growth α (n+2) ≤ (3:ℝ)^α * growth α n := by
  unfold growth
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hα
  push_cast
  linarith [(Nat.cast_nonneg (α := ℝ) n)]

theorem growth_half (hα : 1/2 ≤ α) (hm : 4*(1+m) ≤ 3*(1+n)) :
    growth α m ≤ (7/8) * growth α n := by
  have he : (3/4:ℝ)^α ≤ 7/8 := by
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 3/4)
      (by norm_num) hα).trans ?_
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have h : 4*(1+(m:ℝ)) ≤ 3*(1+(n:ℝ)) := by exact_mod_cast hm
  calc
    _ ≤ (3/4 * (1+n:ℝ))^α :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    _ = (3/4:ℝ)^α * growth α n := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right he (growth_pos _ _).le

/-- The part of Proposition 5.4 needed by the cut, with K = 2^m. -/
def CubeArithBound (α C : ℝ) : Prop :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R], IsUnit (2:R) →
    ∀ L m : ℕ, 1 ≤ L → L ≤ m →
      ∃ c : ℕ, CubeSteps R L m c ∧ (c:ℝ) ≤ C * 2^(m+L) * growth α L

private theorem cost_step (hα : 1/2 ≤ α) (hC : 0 ≤ C)
    (hm : 4*(1+m) ≤ 3*(1+(m+L))) {c d : ℕ}
    (hc : (c:ℝ) ≤ C * 2^(m+L) * growth α L)
    (hd : (d:ℝ) ≤ 8*(C+3) * 2^m * growth α m) :
    ((c+2^L*d+2*2^L+1:ℕ):ℝ) ≤ 8*(C+3) * 2^(m+L) * growth α (m+L) := by
  have ha : 0 ≤ α := by linarith
  have hg := growth_one ha (m+L)
  have h₁ := hc.trans (mul_le_mul_of_nonneg_left
    (growth_mono ha (Nat.le_add_left L m)) (by positivity))
  have h₂ := hd.trans (mul_le_mul_of_nonneg_left (growth_half hα hm) (by positivity))
  have h₃ : (2:ℝ)^L ≤ 2^(m+L) * growth α (m+L) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_left L m)).trans
      (le_mul_of_one_le_right (by positivity) hg)
  have h₄ := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := L)).trans h₃
  push_cast
  have h₅ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (2:ℝ)^L)
  rw [pow_add] at h₁ h₃ h₄ ⊢
  linarith

theorem omega_recurrence (hα : 1/2 ≤ α) (hC : 0 ≤ C) (hc : CubeArithBound.{u} α C)
    (h2 : IsUnit (2:R)) (n : ℕ) :
    ∃ c : ℕ, OmegaSteps R n c ∧ (c:ℝ) ≤ 8*(C+3) * 2^n * growth α n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · refine ⟨_,omega_direct R n,?_⟩
      have hg := growth_one (show 0 ≤ α by linarith) n
      push_cast
      calc
        _ ≤ 8*(C+3) * (2:ℝ)^n := by
          rw [mul_comm ((2:ℝ)^n)]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (n:ℝ) < 2 := by exact_mod_cast hn
          linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hg
    · let L := n/2
      let m := n-L
      have hm : m < n := by unfold m L; omega
      obtain ⟨d,ho,hd⟩ := ih m hm
      obtain ⟨c,ht,hc'⟩ := hc R h2 L m (by unfold L; omega) (by unfold m L; omega)
      rw [show n = m+L by unfold m L; omega]
      exact ⟨_, arith_cut ht ho, cost_step hα hC (by unfold m L; omega) hc' hd⟩

/-- A single constant for the mirror tensor, multiplication and the
loop product. These are the actual minimal total costs. -/
theorem arithmetic_bounds (hα : 1/2 ≤ α) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hc : CubeArithBound.{u} α C) (hf : FourierUpperBound α H)
    (h2 : IsUnit (2:R)) (n : ℕ) :
    let b := (4000*(C+H+4)) * 2^n * growth α n
    omegaArith R n ≤ b ∧ cdArith R n ≤ b ∧ loopArith R n ≤ b := by
  obtain ⟨c,ho,hc'⟩ := omega_recurrence hα hC hc h2 n
  have h₁ : (omegaArith R n : ℝ) ≤ 5*c := by exact_mod_cast ho.arith
  have h₂ : (cdArith R n : ℝ) ≤ 90*omegaArith R n + 90*walshCost n + 900*(2:ℝ)^n := by
    exact_mod_cast arith_forward h2 n
  have h₃ : (loopArith R n : ℝ) ≤ cdArith R n + 3*walshCost n + 10*(2:ℝ)^n := by
    exact_mod_cast loop_arith_upper h2 n
  have hw : (walshCost n : ℝ) ≤ H * 2^n * growth α n := hf n
  have hg := growth_one (show 0 ≤ α by linarith) n
  have hn := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (2:ℝ)^n)
  have h0 : 0 ≤ C * (2:ℝ)^n * growth α n := by positivity
  have h0' : 0 ≤ H * (2:ℝ)^n * growth α n := by positivity
  have hn0 : 0 ≤ (2:ℝ)^n := by positivity
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> linarith

def FourierUpper : Prop :=
  ∀ α : ℝ, 1/2 < α → ∃ H : ℝ, 0 ≤ H ∧ FourierUpperBound α H

def CubeArithmetic : Prop :=
  ∀ α : ℝ, 1/2 < α → ∃ C : ℝ, 0 ≤ C ∧ CubeArithBound.{u} α C

theorem theoremB_of_cube (hf : FourierUpper) (hc : CubeArithmetic.{u}) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : Type u) [CommRing R] [Nontrivial R], IsUnit (2:R) →
      ∀ n : ℕ, let b := B * 2^n * (1+n:ℝ)^(1/2+ε)
        omegaArith R n ≤ b ∧ cdArith R n ≤ b ∧ loopArith R n ≤ b := by
  have ha : (1/2:ℝ) < 1/2 + ε := by linarith
  obtain ⟨C,hC,hc⟩ := hc _ ha
  obtain ⟨H,hH,hf⟩ := hf _ ha
  exact ⟨_,by positivity,fun _ _ _ h2 n => arithmetic_bounds ha.le hC hH hc hf h2 n⟩

end CDComplexity

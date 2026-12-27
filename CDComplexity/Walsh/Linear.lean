import CDComplexity.Walsh.Upper
import CDComplexity.LowerReduction
import Batteries.Tactic.OpenPrivate

/-!
# Linear complexity of a direct sum of Walsh transforms

The arithmetic upper bound works over the square-zero extension by the
space of all input rows. Taking linear parts gives an upper bound in
the same circuit model used by the Fourier lower bound.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity

open Set MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
-- Use the same basis vectors and output rows as the lower-bound reduction.
open private firstJet row_jet from CDComplexity.WalshCircuit

universe u v
variable {F : Type u} [Field F]

/-- The minimum gate count of a joint circuit on J independent blocks. -/
def walshLinearCost (F : Type*) [Field F] (n J : ℕ) : ℕ :=
  sInf {s | ComputesWalsh F n J s}

/-- Run one arithmetic program per block. The linearization theorem allows
each block's outputs to be read in the common input space. -/
private theorem walsh_linear_batch (n J c : ℕ)
    (prog : ∀ x : Coordinates (Jet F (Fin J × Index n)) n,
      Steps F (range x) c (range (hadamard n x))) :
    ∃ s ≤ J * c, ComputesWalsh F n J s := by
  let e := batchIndex n J
  let x : Fin (J * 2^n) → Jet F (Fin J × Index n) :=
    fun i => firstJet F (e.symm i).1 (e.symm i).2
  let rows (j : Fin J) := range (hadamard n (firstJet F j))
  have each (j : Fin J) : Steps F (range x) c (rows j) := by
    refine (prog (firstJet F j)).weaken ?_
    rintro _ ⟨p,rfl⟩
    exact ⟨e (j,p), by simp [x]⟩
  have run := Steps.gather rows each
  rw [Fintype.card_fin] at run
  obtain ⟨m,P,hP,h⟩ := run.program
  have hx (i) : (x i).snd ∈ inputRows F (Fin J × Index n) :=
    Or.inr ⟨e.symm i,1,(one_smul _ _).symm⟩
  obtain ⟨s,S,hs,C,available⟩ := linear_parts P x hx
  refine ⟨s,hs.trans hP,S,C,?_⟩
  intro j r
  obtain ⟨i,hi⟩ := h (mem_iUnion.mpr ⟨j,mem_range_self r⟩)
  have hr := available i
  rwa [hi, row_jet] at hr

/-- Ordinary butterflies give an admissible cost even in characteristic two. -/
theorem walshLinearCost_spec (F : Type*) [Field F] (n J : ℕ) :
    ComputesWalsh F n J (walshLinearCost F n J) := by
  obtain ⟨s,_,hs⟩ := walsh_linear_batch (F := F) n J _ butterflies
  exact Nat.sInf_mem (s := {s | ComputesWalsh F n J s}) ⟨s,hs⟩

theorem walshLinearCost_le (h2 : (2 : F) ≠ 0) (n J : ℕ) :
    walshLinearCost F n J ≤ J * walshCost n := by
  obtain ⟨s,h,hs⟩ := walsh_linear_batch n J _ (walsh_steps (isUnit_iff_ne_zero.mpr h2))
  exact (Nat.sInf_le (s := {s | ComputesWalsh F n J s}) hs).trans h

/-- Upper half of Theorem 2.5. One coefficient works for every field
of characteristic other than two and every batch size. -/
theorem walsh_linear_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
      ∀ n J : ℕ, (walshLinearCost F n J : ℝ) ≤ C * J * 2^n * (1+n:ℝ)^(1/2+ε) := by
  obtain ⟨C,hC,h⟩ := fourier_upper (1/2+ε) (by linarith)
  refine ⟨C+1,by linarith,?_⟩
  intro F _ h2 n J
  calc
    _ ≤ (J:ℝ) * walshCost n := by exact_mod_cast walshLinearCost_le h2 n J
    _ ≤ (J:ℝ) * (C * 2^n * (1+n:ℝ)^(1/2+ε)) :=
      mul_le_mul_of_nonneg_left (h n) (Nat.cast_nonneg J)
    _ = C * J * 2^n * (1+n:ℝ)^(1/2+ε) := by ring
    _ ≤ _ := by
      gcongr
      linarith

/-- The full two-sided estimate of Theorem 2.5 from its circuit lower bound. -/
theorem walsh_direct_sum_of_fourier {c : ℝ} (hc : FourierLowerBound.{u} c)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
      ∀ n J : ℕ, 1 ≤ n → 1 ≤ J →
        c * J * 2^n * Real.sqrt n ≤ walshLinearCost F n J ∧
        (walshLinearCost F n J : ℝ) ≤ C * J * 2^n * (1+n:ℝ)^(1/2+ε) := by
  obtain ⟨C,hC,h⟩ := walsh_linear_upper.{u} ε hε
  exact ⟨C,hC,fun F _ h2 n J hn hJ =>
    ⟨hc F h2 n J _ hn hJ (walshLinearCost_spec F n J), h F h2 n J⟩⟩

/-- Corollary 2.6. Forward and normalized transforms each have a circuit
at the displayed cost. The input algebra may be a polynomial algebra, so
the conclusion applies to formal input variables over finite rings too. -/
theorem walsh_ring (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : Type u) [CommRing R], IsUnit (2:R) →
      ∀ n : ℕ, ∃ (a : R) (s : ℕ), a * 2^n = 1 ∧
        (s : ℝ) ≤ C * 2^n * (1+n:ℝ)^(1/2+ε) ∧
        ∀ (A : Type v) [CommRing A] [Algebra R A] (x : Coordinates A n),
          Steps R (range x) s (range (hadamard n x)) ∧
          Steps R (range x) s (range (algebraMap R A a • hadamard n x)) := by
  obtain ⟨C,hC,h⟩ := fourier_upper (1/2+ε) (by linarith)
  refine ⟨C+1,by linarith,?_⟩
  intro R _ h2 n
  obtain ⟨a,ha⟩ := exists_half h2
  refine ⟨a^n,walshCost n + 2^n,by rw [← mul_pow, ha, one_pow],?_,?_⟩
  · push_cast
    have hg := growth_one (show 0 ≤ 1/2+ε by linarith) n
    calc
      _ ≤ C * 2^n * (1+n:ℝ)^(1/2+ε) + 2^n * (1+n:ℝ)^(1/2+ε) :=
        add_le_add (h n) (le_mul_of_one_le_right (by positivity) hg)
      _ = _ := by ring
  · intro A _ _ x
    exact ⟨(walsh_steps h2 x).mono (Nat.le_add_right _ _),
      by rw [map_pow]; exact inverse_walsh_steps h2 a x⟩

end CDComplexity

import CDComplexity.TheoremB

/-! # The arithmetic bound with an arbitrary number of columns -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.LoopAlgebras
universe u

/-- The statement uses arbitrary finite index types for the K copies. -/
def CubeCircuit (R : Type u) [CommRing R] (L : ℕ) (I : Type) [Fintype I] (c : ℕ) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (S : Set A)
    (w : Weights A L) (f h : Data A L I),
    (∀ i, w i ∈ S) → (∀ i, f i ∈ S) → (∀ i, h i ∈ S) → Steps R S c {cube w f h}

theorem CubeSteps.pad {R : Type u} [CommRing R] {L m c : ℕ} (h : CubeSteps R L m c)
    {I : Type} [Fintype I] (hi : Fintype.card I ≤ 2^m) : CubeCircuit R L I c := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Index m) by simpa [Index] using hi)
  intro A _ _ S w x y hw hx hy
  rw [Local.cube_pad e w x y]
  exact (Steps.zero (R := R) (S := S)).chain
    (h A _ w _ _ (fun i => Or.inl (hw i)) (Local.pad_mem e x hx) (Local.pad_mem e y hy))
    |>.mono (by omega)

/-- Proposition 5.4. Rounding K up to the next power of two costs a factor of at most two. -/
theorem cube_arithmetic_all {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : Type u) [CommRing R] [Nontrivial R], IsUnit (2:R) →
      ∀ (L : ℕ) (I : Type) [Fintype I], 1 ≤ L → 2^L ≤ Fintype.card I →
        ∃ c : ℕ, CubeCircuit R L I c ∧
          (c:ℝ) ≤ D * 2^L * Fintype.card I * (1+L:ℝ)^(1/2+ε) := by
  obtain ⟨C,hC,h⟩ := cube_arithmetic.{u} (1/2+ε) (by linarith)
  refine ⟨2*C+1,by positivity,?_⟩
  intro R _ _ h2 L I _ hL hI
  let K := Fintype.card I
  let m := Nat.clog 2 K
  have hk : K ≤ 2^m := Nat.le_pow_clog (by decide) _
  have hm : L ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hI.trans hk)
  have hk' : 2^m ≤ 2*K := by
    have hK : 1 < K := lt_of_lt_of_le (Nat.one_lt_pow (by omega) (by decide)) hI
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < (2:ℕ)) hK
    rw [show m = m-1+1 by omega,pow_succ']
    exact Nat.mul_le_mul_left 2 hp.le
  obtain ⟨c,hc,hb⟩ := h R h2 L m hL hm
  refine ⟨c,hc.pad hk,hb.trans (mul_le_mul_of_nonneg_right ?_ (growth_pos _ _).le)⟩
  have hkr : (2:ℝ)^m ≤ 2*K := by exact_mod_cast hk'
  rw [pow_add]
  calc
    _ ≤ C * (2*K * 2^L) := by gcongr
    _ = 2*C * 2^L * K := by ring
    _ ≤ _ := by unfold K;gcongr;linarith

end CDComplexity

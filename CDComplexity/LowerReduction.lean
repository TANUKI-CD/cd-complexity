import CDComplexity.WalshCircuit
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# From the direct-sum Walsh inequality to Theorem A

This reduction is independent of the proof of the Walsh bound. We use
binary logarithms, so the logarithm of the dimension is just the level.
Theorem A specializes this reduction to the constant in WalshLower.
-/

set_option autoImplicit false
noncomputable section

namespace CDComplexity
open MachineProofs.LoopAlgebras OpenTanuki.StraightLine

universe u

/-- The binary case of the lower bound in Theorem 2.5. -/
def FourierLowerBound (c : ℝ) : Prop :=
  ∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
    ∀ (k J s : ℕ), 1 ≤ k → 1 ≤ J → ComputesWalsh F k J s →
      c * J * 2^k * Real.sqrt k ≤ s

variable {R : Type u} [CommRing R] {n d m J : ℕ} {c : ℝ}

/-- The same circuit bound at a specified batch size. For J = 1 this only
asks for the single-transform WHT estimate over fields. -/
def WalshLowerAt (J : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
    ∀ (k s : ℕ), 1 ≤ k → ComputesWalsh F k J s →
      c * J * 2^k * Real.sqrt k ≤ s

theorem FourierLowerBound.atBatch (hc : FourierLowerBound.{u} c) (hJ : 1 ≤ J) :
    WalshLowerAt.{u} J c :=
  fun F _ hF k s hk hw => hc F hF k J s hk hJ hw

theorem transferConstant_pos (hc : 0 < c) : 0 < c / (4 * Real.sqrt 3) :=
  div_pos hc (by positivity)

def batchIndex (n J : ℕ) : (Fin J × Index n) ≃ Fin (J * 2^n) :=
  (Equiv.prodCongr (Equiv.refl _) (enumWord n)).trans finProdFinEquiv

/-- J independent pairs, with the first J vectors followed by the second J. -/
def independent (n J : ℕ) : ProductInputs n J (J * 2^n + J * 2^n) where
  first p := finSumFinEquiv (.inl (batchIndex n J p))
  second p := some (finSumFinEquiv (.inr (batchIndex n J p)))
  inj := fun _ _ h => (batchIndex n J).injective (Sum.inl.inj (finSumFinEquiv.injective h))
  separate := by
    intro p q h
    have e := finSumFinEquiv.injective (Option.some.inj h)
    contradiction

/-- A single multiplication with fixed right operand (1,...,1). -/
def fixedOnes (n : ℕ) : ProductInputs n 1 (2^n) where
  first p := enumWord n p.2
  second _ := none
  inj := fun _ _ h => Prod.ext (Subsingleton.elim _ _) ((enumWord n).injective h)
  separate := by simp

/-- The exact dimension loss of the unconditional circuit reduction.
The coefficient field can be any algebra over the source ring in which 2 survives. -/
theorem walsh_transfer (hc : WalshLowerAt.{u} J c)
    (F : Type u) [Field F] [Algebra R F] (hF : (2 : F) ≠ 0)
    (hn : 1 ≤ n) {P : Program R d m} {I : ProductInputs (n+2) J d}
    (h : ComputesProducts P I) :
    c * J * 2^n * Real.sqrt n ≤ P.cost Costs.total := by
  obtain ⟨s, hs, hw⟩ := walsh_circuit F h
  exact (hc F hF n s hn hw).trans (Nat.cast_le.mpr hs)

theorem fourier_transfer (hc : FourierLowerBound.{u} c)
    (F : Type u) [Field F] [Algebra R F] (hF : (2 : F) ≠ 0)
    (hn : 1 ≤ n) (hJ : 1 ≤ J) {P : Program R d m} {I : ProductInputs (n+2) J d}
    (h : ComputesProducts P I) :
    c * J * 2^n * Real.sqrt n ≤ P.cost Costs.total :=
  walsh_transfer (hc.atBatch hJ) F hF hn h

/-- From order 2ᵏ of the restriction to dimension 2^(k+2) of the product.
This estimate is independent of the doubling parameters. -/
theorem walsh_dimension_loss (hcpos : 0 < c) {k : ℕ} (h : 1 ≤ k) :
    c / (4 * Real.sqrt 3) * J * 2^(k+2) * Real.sqrt (k+2 : ℕ) ≤
      c * J * 2^k * Real.sqrt k := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h
  have hs : Real.sqrt ((k+2 : ℕ) : ℝ) ≤ Real.sqrt 3 * Real.sqrt k := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  apply (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ c / (4 * Real.sqrt 3) * J * 2^(k+2))).trans
  rw [pow_add]
  have hpos : 0 < Real.sqrt 3 := by positivity
  apply le_of_eq
  field_simp
  norm_num
  exact mul_comm _ _

/-- Remark 3.4. It suffices that 2 survives in one field receiving a ring
homomorphism from R, for example in a residue field. -/
theorem theoremA_of_walsh_algebra (hc : WalshLowerAt.{u} J c) (hcpos : 0 < c)
    (F : Type u) [Field F] [Algebra R F] (hF : (2 : F) ≠ 0) (hn : 3 ≤ n)
    {P : Program R d m} {I : ProductInputs n J d} (h : ComputesProducts P I) :
    c / (4 * Real.sqrt 3) * J * 2^n * Real.sqrt n ≤ P.cost Costs.total := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  have hk : 1 ≤ k := by omega
  exact (walsh_dimension_loss hcpos hk).trans (walsh_transfer hc F hF hk h)

/-- The reduction preserves the number of transforms. -/
theorem theoremA_of_walsh [Nontrivial R] (hc : WalshLowerAt.{u} J c) (hcpos : 0 < c)
    (h2 : IsUnit (2 : R)) (hn : 3 ≤ n)
    {P : Program R d m} {I : ProductInputs n J d} (h : ComputesProducts P I) :
    c / (4 * Real.sqrt 3) * J * 2^n * Real.sqrt n ≤ P.cost Costs.total := by
  obtain ⟨M,hM⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field M
  have hF : (2 : R ⧸ M) ≠ 0 := by
    simpa only [map_ofNat] using (h2.map (algebraMap R (R ⧸ M))).ne_zero
  exact theoremA_of_walsh_algebra hc hcpos (R ⧸ M) hF hn h

/-- This transfer includes all three cases of Theorem A and permits shared right inputs.
The same absolute constant works for every ring and every batch size. -/
theorem theoremA_of_fourier [Nontrivial R] (hc : FourierLowerBound.{u} c) (hcpos : 0 < c)
    (h2 : IsUnit (2 : R)) (hn : 3 ≤ n) (hJ : 1 ≤ J)
    {P : Program R d m} {I : ProductInputs n J d} (h : ComputesProducts P I) :
    c / (4 * Real.sqrt 3) * J * 2^n * Real.sqrt n ≤ P.cost Costs.total :=
  theoremA_of_walsh (hc.atBatch hJ) hcpos h2 hn h

/-- For the fixed multiplier, even the J = 1 hypothesis suffices. -/
theorem fixed_multiplier_lower_of_walsh [Nontrivial R] (hc : WalshLowerAt.{u} 1 c)
    (hcpos : 0 < c) (h2 : IsUnit (2 : R)) (hn : 3 ≤ n) {P : Program R (2^n) m}
    (h : ComputesProducts P (fixedOnes n)) :
    c / (4 * Real.sqrt 3) * 2^n * Real.sqrt n ≤ P.cost Costs.total := by
  simpa using theoremA_of_walsh hc hcpos h2 hn h

theorem batch_lower_of_fourier [Nontrivial R] (hc : FourierLowerBound.{u} c)
    (hcpos : 0 < c) (h2 : IsUnit (2 : R)) (hn : 3 ≤ n) (hJ : 1 ≤ J)
    {P : Program R (J * 2^n + J * 2^n) m} (h : ComputesProducts P (independent n J)) :
    c / (4 * Real.sqrt 3) * J * 2^n * Real.sqrt n ≤ P.cost Costs.total :=
  theoremA_of_fourier hc hcpos h2 hn hJ h

end CDComplexity

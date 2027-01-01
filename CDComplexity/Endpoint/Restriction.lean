import CDComplexity.Endpoint.Bounds
import CDComplexity.Arithmetic.LowerTransfer

/-!
# Recovering a Walsh circuit over the same ring

The restriction to a fixed multiplier works before passing to a
field. Charge one scalar multiplication for each signed input or
output, including a generous allowance for zero padding.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint
open Set MachineProofs.CayleyDickson MachineProofs.LoopAlgebras

universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {n c : ℕ} {S : Set A} {v : A}

private theorem signed (p : Index n) (h : v ∈ S) :
    Steps R S 1 {paritySign A p * v} := by
  simpa [Algebra.smul_def,paritySign,hadamardEntry,map_prod,apply_ite (algebraMap R A)]
    using Steps.smul (paritySign R p) h

theorem restrict (h : ∀ (A : Type u) [CommRing A] [Algebra R A] (x : Coordinates A (n+2)),
    Steps R (range x) c (range (product (n+2) x 1))) :
    WalshAt R n (2^(n+2)*1+c+2^n*1) := by
  intro A _ _ x
  have hi : Steps R (range x) (2^(n+2)*1) (range (walshInput x)) := by
    apply Steps.onWords
    intro p
    unfold walshInput
    split
    · exact signed _ (mem_range_self _)
    · exact Steps.zero.mono (by decide)
  refine (hi.thenDo (h _ _)).thenDo (Steps.onWords _ fun p => ?_)
  have hw : paritySign A p * hadamard n x p ∈ range (product (n+2) (walshInput x) 1) :=
    ⟨tag p t3, walsh_restriction x p⟩
  simpa only [← mul_assoc,parity_sq,one_mul] using signed (R := R) p hw

theorem shifted (B : ℝ) (hB : 0 < B) (n : ℕ) {c : ℕ}
    (hc : (c:ℝ) ≤ B * 2^(n+2) * growth (1/2) (n+2)) :
    ((2^(n+2)*1+c+2^n*1:ℕ):ℝ) ≤ (8*B+5) * 2^n * growth (1/2) n := by
  have hg : growth (1/2) (n+2) ≤ 2 * growth (1/2) n := by
    unfold growth
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := hc.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have h' := mul_le_mul_of_nonneg_left (growth_one (by norm_num : (0:ℝ) ≤ 1/2) n)
    (by positivity : 0 ≤ (2:ℝ)^n)
  push_cast
  rw [pow_add] at h ⊢
  linarith

end CDComplexity.Endpoint

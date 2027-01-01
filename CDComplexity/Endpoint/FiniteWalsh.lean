import CDComplexity.Endpoint.Specialize
import CDComplexity.Endpoint.FromCircuit

/-! # An upper bound at levels where all the denominators are units -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint
open MachineProofs.CayleyDickson MachineProofs.LoopAlgebras MachineProofs.LoopAlgebras.Proofs
open Set Sharp

variable {n a t : ℕ} {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private def axis (s : Finset (Fin n)) (i : Index n) : ℚ :=
  if subsets n i = s then 1 else 0

private theorem ready_axis (x : Coordinates A n) (s : Finset (Fin n)) :
    Ready R x (range x) (axis s) := by
  obtain ⟨j,rfl⟩ := (subsets n).surjective s
  refine ⟨fun i => if i = j then 1 else 0,?_,_,.inr (mem_range_self j),1,?_⟩
  · intro i
    simp only [axis,Equiv.apply_eq_iff_eq]
    split
    · exact Specializes.one
    · exact Specializes.zero
  · simp [ite_smul]

private theorem row (i j : Index n) :
    Specializes (Sharp.act (Sharp.walsh n) axis (subsets n i) j)
      (hadamardEntry i j : R) := by
  have h : Sharp.act (Sharp.walsh n) axis (subsets n i) j =
      Sharp.walsh n (subsets n i) (subsets n j) := by
    simp [Sharp.act,Finset.sum_apply,axis,mul_ite]
  rw [h,entries]
  simpa only [hadamardEntry,Int.cast_prod,apply_ite Int.cast,Int.cast_neg,Int.cast_one]
    using Specializes.int (R := R) (hadamardEntry i j)

theorem at_level (ht : UnitsTo R t) (h : HCircuit (Sharp.walsh n) a t) :
    WalshAt R n (3*a + 2^n) := by
  intro A _ _ x
  obtain ⟨V,hv,hw⟩ := specialize_make ht (h _ axis) (x := x) (U := range x)
    (by rintro _ ⟨s,rfl⟩;exact ready_axis x s)
  rw [← Nat.mul_one (2^n)]
  refine hv.thenDo (Steps.onWords _ fun i => ?_)
  simpa [hadamard_matrix_entries,Algebra.smul_def,hadamardEntry,map_prod,
    apply_ite (algebraMap R A)] using (hw _ (mem_range_self (subsets n i))).output (row (R:=R) i)

theorem cost_at_level (ht : UnitsTo R t)
    (h : HCircuit (Sharp.walsh n) (2^n * n.sqrt * a) t) :
    ∃ c, WalshAt R n c ∧ (c:ℝ) ≤ (3*a+1) * 2^n * growth (1/2) n := by
  refine ⟨_,at_level ht h,?_⟩
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left (sqrt_le_growth n)
    (by positivity : (0:ℝ) ≤ (2:ℝ)^n * a)
  have h₂ := mul_le_mul_of_nonneg_left (growth_one (by norm_num : (0:ℝ) ≤ 1/2) n)
    (by positivity : (0:ℝ) ≤ (2:ℝ)^n)
  linarith

end CDComplexity.Endpoint

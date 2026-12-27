import CDComplexity.TheoremC
import CDComplexity.TheoremD
import proofs.LoopAlgebras.Algorithm
import proofs.LoopAlgebras.SignedLoop

/-!
# Multiplication in the loop algebra (Section 9)

Signs are distinct coordinates. The decomposition theorem from the
earlier paper supplies the equality of the two bilinear maps. Its
coordinatewise summand contributes exactly N terms to our algorithms.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.LoopAlgebras MachineProofs.LoopAlgebras.Proofs
open MachineProofs.CayleyDickson MachineProofs.Arithmetic OpenTanuki

universe u
variable {R S : Type*} [CommRing R] [CommRing S] {n r : ℕ}

def enumLoop (n : ℕ) : SignedIndex n ≃ Fin (2*2^n) :=
  Fintype.equivFinOfCardEq (by simp [SignedIndex, Index])

def loopTensor (R : Type*) [CommRing R] (n : ℕ) : Tensor (2*2^n) (2*2^n) (2*2^n) R :=
  fun i j o =>
    if signedMultiply n ((enumLoop n).symm i) ((enumLoop n).symm j) = (enumLoop n).symm o
    then 1 else 0

theorem loopTensor_map (φ : R →+* S) (n : ℕ) :
    (fun i j o => φ (loopTensor R n i j o)) = loopTensor S n := by
  funext i j o
  simp [loopTensor, apply_ite φ]

theorem loopTensor_eval (x y : Vec (2*2^n) R) (k : SignedIndex n) :
    (loopTensor R n).eval x y (enumLoop n k) =
      loopProduct n (x ∘ enumLoop n) (y ∘ enumLoop n) k := by
  rw [loopProduct, Tensor.eval, ← (enumLoop n).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (enumLoop n).sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [loopTensor, Equiv.symm_apply_apply, Function.comp_apply]
  split <;> simp

theorem loopRank_iff :
    tensorRank (loopTensor R n) ≤ r ↔ HasBilinearRankAtMost (R := R) (loopProduct (R := R) n) r :=
  tensorRank_iff_bilinear _ (enumLoop n) (enumLoop n) (enumLoop n) _ loopTensor_eval

theorem loop_minor (R : Type*) [CommRing R] (n : ℕ) : OutputMinor (loopTensor R n) := by
  refine ⟨id, fun _ => enumLoop n (signedOne n), fun i j => ?_⟩
  simp only [loopTensor, id_eq, Equiv.symm_apply_apply, (signed_one_identity _ _).2,
    EmbeddingLike.apply_eq_iff_eq, eq_comm]

namespace Loop
abbrev Label (n : ℕ) := Fin (2*2^n)

def unit (R : Type*) [CommRing R] (i : Label n) : LoopCoordinates R n :=
  Pi.single i 1 ∘ enumLoop n

def first (R : Type*) [CommRing R] (i : Label n) : Coordinates R n :=
  hadamard n (quotientCoordinates (unit R i))

def second (R : Type*) [CommRing R] (i : Label n) : Coordinates R n :=
  evaluationCoordinates (unit R i)

def project (half : R) (i : Label n) : Coordinates R n :=
  let a := (enumLoop n).symm i
  Pi.single a.2 (if a.1 then -half else half)

def groupTerm (half : R) (n : ℕ) : Tensor (2*2^n) (2*2^n) (2*2^n) R :=
  fun i j o => half * (half^n *
    hadamard n (first R i * first R j) ((enumLoop n).symm o).2)

def cdTerm (half : R) (n : ℕ) : Tensor (2*2^n) (2*2^n) (2*2^n) R :=
  fun i j o => triple (second R i) (second R j) (project half o)

theorem split_tensor {half : R} (hh : half * 2 = 1) (n : ℕ) :
    loopTensor R n = groupTerm half n + cdTerm half n := by
  funext i j o
  have h := loopTensor_eval (Pi.single i (1:R)) (Pi.single j 1) ((enumLoop n).symm o)
  rw [Equiv.apply_symm_apply, Tensor.eval_single,
      ← loop_algorithm_correct half hh n (product n) (by intros; rfl)] at h
  rw [h]
  simp only [loopAlgorithm, joinCoordinates, hadamardProduct,
    groupTerm, cdTerm, triple, form_sum, project, Pi.single_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.mul_def, first, second, unit]
  unfold MachineProofs.LoopAlgebras.coordinateProduct
  split <;> ring

def groupDecomposition (half : R) (n : ℕ) : Decomposition (groupTerm half n) (2^n) where
  a l i := first R i ((enumWord n).symm l)
  b l j := first R j ((enumWord n).symm l)
  c l o := half * half^n * hadamardEntry ((enumLoop n).symm o).2 ((enumWord n).symm l)
  coefficients i j o := by
    rw [groupTerm, hadamard_matrix_entries, Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [← (enumWord n).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Equiv.symm_apply_apply, Pi.mul_apply]
    ring

theorem cd_rank (half : R) (n : ℕ) : tensorRank (cdTerm half n) ≤ cdRank R n := by
  obtain ⟨a,b,c,h⟩ := cdRank_tri.mp (le_refl (cdRank R n))
  exact tensorRank_le ⟨fun l i => a l (second R i), fun l j => b l (second R j),
    fun l o => c l (project half o), fun _ _ _ => h _ _ _⟩

end Loop

open Loop

theorem loop_rank (htwo : IsUnit (2:R)) (n : ℕ) :
    tensorRank (loopTensor R n) ≤ 2^n + cdRank R n := by
  obtain ⟨half,hh⟩ := exists_half htwo
  rw [split_tensor hh]
  exact (tensorRank_add_le _ _).trans
    (Nat.add_le_add (tensorRank_le (groupDecomposition half n)) (cd_rank half n))

theorem loop_rank_bound :
    ∃ B : ℕ, ∀ (R : Type u) [CommRing R] [Nontrivial R], IsUnit (2 : R) →
      ∀ n : ℕ, tensorRank (loopTensor R n) ≤ B * (1 + logStar n) * 2^n := by
  obtain ⟨B,h⟩ := theoremC.{u}
  refine ⟨B+1, fun R _ _ htwo n => (loop_rank htwo n).trans ?_⟩
  exact (Nat.add_le_add_left (h R htwo n).2 _).trans (by ring_nf; omega)

theorem loop_formal [Nontrivial R] (htwo : IsUnit (2:R)) (n : ℕ) :
    2*2^n ≤ formalRank (loopTensor R n) ∧ formalRank (loopTensor R n) ≤ 4*2^n-1 := by
  refine ⟨(loop_minor R n).formal, formalRank_le_iff.mpr ?_⟩
  obtain ⟨half,hh⟩ := exists_half htwo
  have h : FormalLE (cdTerm half n) (3*2^n-1) :=
    formal_triple htwo (second R) (second R) (project half)
  rw [split_tensor hh]
  refine ((FormalLE.of_decomposition (groupDecomposition half n)).add h).mono ?_
  have hp : 0 < 2^n := by positivity
  omega

theorem loop_field {F : Type*} [Field F] (h2 : (2:F) ≠ 0) (n : ℕ) :
    2*2^n ≤ borderRank (loopTensor F n) ∧ borderRank (loopTensor F n) ≤ 4*2^n-1 :=
  ⟨(loop_minor F n).border, (borderRank_le_formalRank _).trans
    (loop_formal (isUnit_iff_ne_zero.mpr h2) n).2⟩

theorem loop_real (n : ℕ) :
    2*2^n ≤ realBorderRank (loopTensor ℝ n) ∧ realBorderRank (loopTensor ℝ n) ≤ 4*2^n-1 ∧
    RationalApprox (loopTensor ℝ n) (4*2^n-1) := by
  have h := (loop_formal (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)) n).2
  have ht := (formalRank_le_iff.mp h).rational
  unfold rationalCast at ht
  rw [loopTensor_map] at ht
  exact ⟨(loop_minor ℝ n).real, ht.real, ht⟩

end CDComplexity

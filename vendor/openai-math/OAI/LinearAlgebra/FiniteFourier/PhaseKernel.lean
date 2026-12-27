-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.FiniteFourier.SlotMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.RationalSpan
import Mathlib.LinearAlgebra.Matrix.Kronecker

-- OAI/LinearAlgebra/FiniteFourier/Endpoint.lean
section

/-! # The two collapsed rectangles of a controlled phase

At height zero the two copies of each register are at the same site, so
its flattening is the original matrix on the two diagonal subspaces. At
width zero it is a diagonal matrix indexed by pairs of register values.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {O I K : Type*} [Field K]

/-- The four-leg coefficient with its output pair and input pair written
separately. The left label is repeated at both left sites, and the right
label is repeated at both right sites. -/
def phaseEntry (M : Matrix O I K) (x : O) (y : I) (x' : O) (y' : I) : K :=
  if x = x' ∧ y = y' then M x y else 0

/-- Width zero groups both input legs and both output legs. -/
def phaseWidthZero (M : Matrix O I K) : Matrix (O × I) (O × I) K :=
  fun p q ↦ phaseEntry M p.1 p.2 q.1 q.2

/-- Height zero groups the two left legs and the two right legs. -/
def phaseHeightZero (M : Matrix O I K) : Matrix (O × O) (I × I) K :=
  fun p q ↦ phaseEntry M p.1 q.1 p.2 q.2

theorem phaseWidthZero_eq_diagonal (M : Matrix O I K) :
    phaseWidthZero M = Matrix.diagonal (fun p ↦ M p.1 p.2) := by
  ext p q
  simp [phaseWidthZero, phaseEntry, Matrix.diagonal, Prod.ext_iff]

/-- The grouped phase matrix acts as the controlled phase used in the
weighted-swap construction. -/
theorem phaseWidthZero_mulVec [Fintype O] (M : Matrix O O K) (v : O × O → K) :
    (phaseWidthZero M).mulVec v = controlledPhase M v := by
  funext p
  rw [phaseWidthZero_eq_diagonal, Matrix.mulVec_diagonal]
  rfl

variable [Fintype O] [Fintype I]

/-- At zero width the two-site flattening rank counts all nonzero entries. -/
theorem rank_phaseWidthZero (M : Matrix O I K) :
    (phaseWidthZero M).rank = ∑ o, (Finset.univ.filter (fun i ↦ M o i ≠ 0)).card := by
  rw [phaseWidthZero_eq_diagonal, Matrix.rank_diagonal, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]

private def copyRegister (A : Type*) : Matrix (A × A) A K := fun p a ↦
  if p.1 = p.2 then (if p.1 = a then 1 else 0) else 0

/-- At zero height the flattening has the original matrix rank. -/
theorem rank_phaseHeightZero (M : Matrix O I K) : (phaseHeightZero M).rank = M.rank := by
  have hfactor : copyRegister O * M * (copyRegister I).transpose = phaseHeightZero M := by
    ext p q
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
      simp [copyRegister, hp, hq, phaseHeightZero, phaseEntry, Matrix.mul_apply, Matrix.transpose_apply,
        mul_ite, ite_mul]
  apply le_antisymm
  · rw [← hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have hsub : (phaseHeightZero M).submatrix (fun o ↦ (o, o)) (fun i ↦ (i, i)) = M := by
      ext o i
      simp [phaseHeightZero, phaseEntry, Matrix.submatrix]
    have hle := Matrix.rank_submatrix_le (phaseHeightZero M) (fun o ↦ (o, o)) (fun i ↦ (i, i))
    rwa [hsub] at hle

/-- Sharing one row label and one column label on their respective triangles
and applying the functional `M` at the common center gives the phase entries. -/
theorem phaseEntry_common_labels (M : Matrix O I K) (x : O) (y : I) (x' : O) (y' : I) :
    (∑ a : O, ∑ b : I, (if x = a then 1 else 0 : K) * (if x' = a then 1 else 0) *
      (if y = b then 1 else 0) * (if y' = b then 1 else 0) * M a b) = phaseEntry M x y x' y' := by
  by_cases hx : x = x' <;> by_cases hy : y = y' <;>
    simp [phaseEntry, hx, hy, ite_mul, mul_ite]

open MatrixMultiplication.Foundation

omit [Fintype I] in
/-- Grouping the two right sites yields a three-tensor with at most one
simple summand per row. This is the grouping `A,A',(B,B')` in the disk bound. -/
theorem rankAtMost_phase_group_right (M : Matrix O I K) :
    Tensor.RankAtMost (fun x x' (q : I × I) ↦ phaseEntry M x q.1 x' q.2) (Fintype.card O) := by
  let a (o x : O) : K := if x = o then 1 else 0
  let c (o : O) (q : I × I) : K := if q.1 = q.2 then M o q.1 else 0
  have heq : (fun x x' (q : I × I) ↦ phaseEntry M x q.1 x' q.2) =
      fun x x' q ↦ ∑ o, Tensor.rankOne (a o) (a o) (c o) x x' q := by
    funext x x' q
    by_cases h : x = x' <;> by_cases hq : q.1 = q.2 <;>
      simp [phaseEntry, a, c, Tensor.rankOne, h, hq, ite_mul, mul_ite]
  rw [heq]
  exact Tensor.rankAtMost_sum_rankOne a a c

omit [Fintype O] in
/-- Grouping the left sites gives the corresponding column bound. The order
`B',B,(A,A')` matches the second phase in the force argument. -/
theorem rankAtMost_phase_group_left (M : Matrix O I K) :
    Tensor.RankAtMost (fun y' y (p : O × O) ↦ phaseEntry M p.1 y p.2 y') (Fintype.card I) := by
  let a (i y : I) : K := if y = i then 1 else 0
  let c (i : I) (p : O × O) : K := if p.1 = p.2 then M p.1 i else 0
  have heq : (fun y' y (p : O × O) ↦ phaseEntry M p.1 y p.2 y') =
      fun y' y p ↦ ∑ i, Tensor.rankOne (a i) (a i) (c i) y' y p := by
    funext y' y p
    by_cases h : y' = y <;> by_cases hp : p.1 = p.2 <;>
      simp [phaseEntry, a, c, Tensor.rankOne, h, hp, ite_mul, mul_ite, Ne.symm]
  rw [heq]
  exact Tensor.rankAtMost_sum_rankOne a a c

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/PhaseKernel.lean
section

/-!
# The kernel of a two-phase construction

The rows index the output registers and the columns index the input registers.
Expanding the two intermediate pairs of labels gives the contraction used
in the first-phase price estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical Kronecker

variable {G K : Type*} [Fintype G] [Field K]

/-- The kernel of the circuit with first phase `H`, second phase `D`, and
three successive pairs of local maps. -/
def twoPhaseKernel (H D A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K) : Matrix (G × G) (G × G) K :=
  (A₂ ⊗ₖ B₂) * phaseWidthZero D * (A₁ ⊗ₖ B₁) * phaseWidthZero H * (A₀ ⊗ₖ B₀)

/-- Expanding the circuit over the two intermediate register pairs. -/
theorem twoPhaseKernel_apply (H D A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K) (x y : G × G) :
    twoPhaseKernel H D A₀ B₀ A₁ B₁ A₂ B₂ x y =
      ∑ i : G × G, ∑ j : G × G, D j.1 j.2 * H i.1 i.2 *
        A₀ i.1 y.1 * B₀ i.2 y.2 * A₁ j.1 i.1 * B₁ j.2 i.2 * A₂ x.1 j.1 * B₂ x.2 j.2 := by
  rw [twoPhaseKernel, phaseWidthZero_eq_diagonal, phaseWidthZero_eq_diagonal, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]
  simp only [Matrix.kroneckerMap_apply]
  ring

/-- The Kronecker product of the two coordinate matrices realizes the product
of local changes of basis from the swap construction. -/
theorem localProduct_mulVec (A B : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) :
    (A.toLinearMap.toMatrix' ⊗ₖ B.toLinearMap.toMatrix').mulVec v = localProduct A B v := by
  have act (Q : (G → K) ≃ₗ[K] (G → K)) (u : G → K) (i : G) :
      Q u i = ∑ j, Q.toLinearMap.toMatrix' i j * u j :=
    congrFun (LinearMap.toMatrix'_mulVec Q.toLinearMap u).symm i
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    localProduct, onFirst, onSecond, act A, act B, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Multiplication by the kernel is the action of the two controlled phases
interleaved with the independent changes of basis. -/
theorem twoPhaseKernel_mulVec (H D : Matrix G G K)
    (A₀ B₀ A₁ B₁ A₂ B₂ : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) :
    (twoPhaseKernel H D A₀.toLinearMap.toMatrix' B₀.toLinearMap.toMatrix'
      A₁.toLinearMap.toMatrix' B₁.toLinearMap.toMatrix'
      A₂.toLinearMap.toMatrix' B₂.toLinearMap.toMatrix').mulVec v =
      localProduct A₂ B₂ (controlledPhase D
        (localProduct A₁ B₁ (controlledPhase H (localProduct A₀ B₀ v)))) := by
  simp only [twoPhaseKernel, ← Matrix.mulVec_mulVec, localProduct_mulVec, phaseWidthZero_mulVec]

/-- An exact two-phase weighted swap has a kernel supported on the swapped
register pairs, with its prescribed nonzero output weight on that support. -/
theorem TwoPhasesGiveWeightedSwap.exists_kernel_eq {M : Matrix G G K}
    (h : TwoPhasesGiveWeightedSwap M) :
    ∃ (A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K) (w : G × G → Kˣ),
      twoPhaseKernel M M A₀ B₀ A₁ B₁ A₂ B₂ =
        fun x y ↦ if y.1 = x.2 ∧ y.2 = x.1 then (w x : K) else 0 := by
  obtain ⟨A₀, B₀, A₁, B₁, A₂, B₂, w, hw⟩ := h
  refine ⟨A₀.toLinearMap.toMatrix', B₀.toLinearMap.toMatrix', A₁.toLinearMap.toMatrix',
    B₁.toLinearMap.toMatrix', A₂.toLinearMap.toMatrix', B₂.toLinearMap.toMatrix', w, ?_⟩
  ext x y
  have heq := congrFun (twoPhaseKernel_mulVec M M A₀ B₀ A₁ B₁ A₂ B₂
    (Pi.single y (1 : K))) x
  rw [Matrix.mulVec_single_one, hw] at heq
  refine heq.trans ?_
  by_cases hxy : y = x.swap
  · subst y
    simp
  · have h' : ¬ (y.1 = x.2 ∧ y.2 = x.1) := by simpa [Prod.ext_iff] using hxy
    simp [h', Pi.single_eq_of_ne (Ne.symm hxy)]

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

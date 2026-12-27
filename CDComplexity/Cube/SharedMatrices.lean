import CDComplexity.Cube.Interpolation
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Decompositions of block matrices with a common coefficient argument
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Matrix
open scoped Matrix Kronecker
variable {R : Type*} [CommRing R] {I J K B B' X Y W : Type}
  {a b : R}

namespace Factored
variable [Fintype B] [Fintype B'] {M N : W → Matrix J K R}

theorem add (h : Factored M a B) (g : Factored N a B') :
    Factored (fun w => M w + N w) a (B ⊕ B') := by
  obtain ⟨p,q,r,h⟩ := h
  obtain ⟨p',q',r',g⟩ := g
  refine ⟨fun w => Sum.elim (p w) (p' w),fun j => Sum.elim (q j) (q' j),
    fun k => Sum.elim (r k) (r' k),fun w j k => ?_⟩
  simp only [Matrix.add_apply,mul_add,h,g,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem congr (h : Factored M a B) (h' : ∀ w, a • M w = b • N w) : Factored N b B := by
  obtain ⟨p,q,r,h⟩ := h
  refine ⟨p,q,r,fun w j k => ?_⟩
  rw [← h]
  exact congrArg (fun Z : Matrix J K R => Z j k) (h' w).symm

theorem combine [Fintype I] {M : I → Matrix J K R} (h : Factored M a B) (w : W → I → R) :
    Factored (fun v => ∑ i, w v i • M i) a B := by
  obtain ⟨p,q,r,h⟩ := h
  refine ⟨fun v b => ∑ i, w v i * p i b,q,r,fun v j k => ?_⟩
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Independent blocks. The coefficient argument can be shared across
the blocks, since it is read by linear forms. -/
theorem blocks [Fintype I] [DecidableEq I] {M : I → W → Matrix J K R}
    (h : ∀ i, Factored (M i) a B) :
    Factored (fun w => Matrix.of (fun (x : I × J) (y : I × K) =>
      if x.1=y.1 then M x.1 w x.2 y.2 else 0)) a (I × B) := by
  choose p q r he using h
  refine ⟨fun w z => p z.1 w z.2,
    fun x z => if z.1=x.1 then q z.1 x.2 z.2 else 0,
    fun y z => if z.1=y.1 then r z.1 y.2 z.2 else 0, ?_⟩
  rintro w ⟨i,j⟩ ⟨i',k⟩
  simp only [Fintype.sum_prod_type,of_apply]
  rw [Fintype.sum_eq_single i]
  · by_cases h : i=i'
    · subst i'; simp [he]
    · simp [h]
  · intro i' hi; simp [hi]

theorem repeatLeft (h : Factored M a B) (X : Type) [Fintype X] [DecidableEq X] :
    Factored (fun w => (1 : Matrix X X R) ⊗ₖ M w) a (X × B) := by
  refine (blocks (fun _ : X => h)).congr ?_
  intro w
  ext ⟨x,j⟩ ⟨y,k⟩
  simp [Matrix.one_apply,ite_mul]

end Factored

def blocks (P : X × Y → Matrix J K R) : Matrix (X × J) (Y × K) R :=
  Matrix.of fun i j => P (i.1,j.1) i.2 j.2

end CDComplexity.Cube

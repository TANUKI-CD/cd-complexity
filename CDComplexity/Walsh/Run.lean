import CDComplexity.Arithmetic.Quadratic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Costed matrix operations

The circuit computes a matrix on arbitrary inputs in a commutative
algebra. This gives formal polynomial identities by specializing to
indeterminates, and lets us compose without restricting the input data.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Set Matrix
open scoped Kronecker

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
  {M N : Matrix Y X R} {P : Matrix Z Y R} {c d : ℕ}

def act (M : Matrix Y X R) (x : X → A) (i : Y) : A := ∑ j, M i j • x j

def Run (M : Matrix Y X R) (c : ℕ) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra R A] (x : X → A),
    Steps R (range x) c (range (act M x))

namespace Run

omit [Fintype Y] in
theorem mono (h : Run M c) (hc : c ≤ d) : Run M d :=
  fun A _ _ x => (h A x).mono hc

omit [Fintype Z] in
theorem mul (h : Run P c) (g : Run M d) : Run (P * M) (c+d) := by
  intro A _ _ x
  have he : act (P * M) x = act P (act M x) := by
    funext i
    simp only [act,Matrix.mul_apply,Finset.sum_smul,mul_smul,Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [he,add_comm]
  exact (g A x).thenDo (h A _)

theorem add (h : Run M c) (g : Run N d) : Run (M+N) (c+d+Fintype.card Y) := by
  intro A _ _ x
  have he : act (M+N) x = act M x + act N x := by
    funext i
    simp [act,add_smul,Finset.sum_add_distrib]
  rw [he,←Nat.mul_one (Fintype.card Y)]
  exact ((h A x).join (g A x)).thenDo
    (Steps.tabulate _ fun i => .add (Or.inl (mem_range_self i)) (Or.inr (mem_range_self i)))

theorem sub (h : Run M c) (g : Run N d) : Run (M-N) (c+d+Fintype.card Y) := by
  intro A _ _ x
  have he : act (M-N) x = act M x - act N x := by
    funext i
    simp [act,sub_smul,Finset.sum_sub_distrib]
  rw [he,←Nat.mul_one (Fintype.card Y)]
  exact ((h A x).join (g A x)).thenDo
    (Steps.tabulate _ fun i => .sub (Or.inl (mem_range_self i)) (Or.inr (mem_range_self i)))

theorem scale (h : Run M c) (a : R) : Run (a • M) (c+Fintype.card Y) := by
  intro A _ _ x
  have he : act (a • M) x = a • act M x := by
    funext i
    simp [act,mul_smul,Finset.smul_sum]
  rw [he,←Nat.mul_one (Fintype.card Y)]
  exact (h A x).thenDo (Steps.tabulate _ fun i => .smul a (mem_range_self i))

omit [Fintype Y] in
theorem zero : Run (0 : Matrix Y X R) 0 := by
  intro A _ _ x
  refine Steps.zero.outputs ?_
  rintro y ⟨i,rfl⟩
  simp [act]

theorem one [DecidableEq X] : Run (1 : Matrix X X R) 0 := by
  intro A _ _ x
  have he : act (1 : Matrix X X R) x = x := by
    funext i; simp [act,Matrix.one_apply,ite_smul]
  rw [he]
  exact .read Subset.rfl

theorem pow [DecidableEq X] {Q : Matrix X X R} (h : Run Q c) (n : ℕ) : Run (Q^n) (n*c) := by
  induction n with
  | zero => rw [pow_zero,zero_mul];exact one
  | succ n ih => rw [pow_succ,Nat.succ_mul];exact ih.mul h

omit [Fintype I] in
theorem sum (s : Finset I) (B : I → Matrix Y X R) {f : I → ℕ} (h : ∀ i ∈ s, Run (B i) (f i)) :
    Run (∑ i ∈ s, B i) ((∑ i ∈ s, f i)+s.card*Fintype.card Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Finset.card_empty,zero_mul,zero_add];exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))).mono (by rw [Nat.succ_mul];omega)

theorem dense (M : Matrix Y X R) : Run M (Fintype.card Y * (Fintype.card X * 2)) := by
  intro A _ _ x
  exact Steps.tabulate _ fun i => Steps.sumOf _ fun j => Steps.smul (M i j) (mem_range_self j)

/-- Each output reads a single input with a coefficient, or is zero. -/
theorem sparse (h : ∀ i, (∀ j, M i j = 0) ∨ ∃ j, ∀ k, k ≠ j → M i k = 0) :
    Run M (Fintype.card Y) := by
  intro A _ _ x
  rw [←Nat.mul_one (Fintype.card Y)]
  refine Steps.tabulate _ fun i => ?_
  rcases h i with h|⟨j,h⟩
  · rw [show act M x i = 0 by simp [act,h]]
    exact Steps.zero.mono (by decide)
  · rw [act,Fintype.sum_eq_single j]
    · exact Steps.smul _ (mem_range_self _)
    · intro k hk;rw [h k hk,zero_smul]

omit [Fintype Y] in
theorem copy (h : ∀ i, ∃ j, M i j = 1 ∧ ∀ k, k ≠ j → M i k = 0) :
    Run M 0 := by
  intro A _ _ x
  apply Steps.read
  rintro y ⟨i,rfl⟩
  obtain ⟨j,hj,h⟩ := h i
  refine ⟨j,?_⟩
  rw [act,Fintype.sum_eq_single j]
  · rw [hj,one_smul]
  · intro k hk;rw [h k hk,zero_smul]

omit [Fintype Y] in
/-- Row replication. The left identity adds independent copies. -/
theorem left (h : Run M c) (I : Type) [Fintype I] [DecidableEq I] :
    Run ((1 : Matrix I I R) ⊗ₖ M) (Fintype.card I*c) := by
  intro A _ _ x
  have hs (i : I) := (h A (fun j => x (i,j))).weaken
    (show range (fun j => x (i,j)) ⊆ range x from range_comp_subset_range (Prod.mk i) x)
  refine (Steps.gather _ hs).outputs ?_
  rintro y ⟨⟨i,j⟩,rfl⟩
  apply mem_iUnion.mpr
  refine ⟨i,j,?_⟩
  simp [act,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,ite_smul]

omit [Fintype Y] in
/-- Apply a fixed linear map at each array index. -/
theorem right (h : Run M c) (I : Type) [Fintype I] [DecidableEq I] :
    Run (M ⊗ₖ (1 : Matrix I I R)) (Fintype.card I*c) := by
  intro A _ _ x
  have hs (i : I) := (h A (fun j => x (j,i))).weaken
    (show range (fun j => x (j,i)) ⊆ range x from range_comp_subset_range (fun j => (j,i)) x)
  refine (Steps.gather _ hs).outputs ?_
  rintro y ⟨⟨j,i⟩,rfl⟩
  apply mem_iUnion.mpr
  refine ⟨i,j,?_⟩
  simp [act,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_smul]

end Run
end CDComplexity.Walsh

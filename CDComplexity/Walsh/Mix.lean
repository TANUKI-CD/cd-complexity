import CDComplexity.Walsh.Separate
import CDComplexity.Walsh.Queries

/-!
# Changes of basis inside a group of active pairs

Each bit position has two D-vectors. Acting by dual transformations
on the opposite vectors preserves the character of the full transform.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset
open scoped Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] {R : Type} [CommRing R] {f : ℕ}

def mix (A B : Change D) (f : ℕ) : Space D f ≃ₗ[Bit] Space D f where
  toFun x d := (fun i => A (fun t => (x t).1 i) d,fun i => B (fun t => (x t).2 i) d)
  invFun x d := (fun i => A.symm (fun t => (x t).1 i) d,fun i => B.symm (fun t => (x t).2 i) d)
  left_inv x := by
    funext d;apply Prod.ext <;> funext i <;> simp
  right_inv x := by
    funext d;apply Prod.ext <;> funext i <;> simp
  map_add' x y := by
    funext d;apply Prod.ext <;> funext i
    · exact congrFun (map_add A (fun t => (x t).1 i) (fun t => (y t).1 i)) d
    · exact congrFun (map_add B (fun t => (x t).2 i) (fun t => (y t).2 i)) d
  map_smul' a x := by
    funext d;apply Prod.ext <;> funext i
    · exact congrFun (map_smul A a (fun t => (x t).1 i)) d
    · exact congrFun (map_smul B a (fun t => (x t).2 i)) d

omit [Fintype D] [DecidableEq D] in
theorem mix_symm (A B : Change D) (f : ℕ) :
    (mix A B f).symm = mix A.symm B.symm f := by ext <;> rfl

omit [DecidableEq D] in
theorem mix_form (A B C E : Change D) (x y : Space D f)
    (h₁ : ∀ u v, A u ⬝ᵥ E v = u ⬝ᵥ v) (h₂ : ∀ u v, B u ⬝ᵥ C v = u ⬝ᵥ v) :
    ∑ i, form (mix A B f x i) (mix C E f y i) = ∑ i, form (x i) (y i) := by
  unfold form
  rw [sum_comm,sum_comm (s := univ) (t := univ (α := Fin f)) (f := fun i j =>
    (x i).1 j * (y i).2 j + (x i).2 j * (y i).1 j)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_add_distrib,sum_add_distrib]
  exact congrArg₂ (· + ·) (h₁ (fun i => (x i).1 j) (fun i => (y i).2 j))
    (h₂ (fun i => (x i).2 j) (fun i => (y i).1 j))

def full (h : R) (D : Type) [Fintype D] (f : ℕ) :=
  grid fun _ : D => cross h f

omit [DecidableEq D] in
theorem full_entry (h : R) (x y : Space D f) :
    full h D f x y = (h^f)^Fintype.card D * χ R (∑ i, form (x i) (y i)) := by
  simp [full,grid_apply,cross_entry,prod_mul_distrib,χ_sum]

theorem same_mix (h : R) (A : Change D) (x y : Space D f) :
    full h D f (mix A (dual A) f x) (mix A (dual A) f y) = full h D f x y := by
  rw [full_entry,full_entry,mix_form _ _ _ _ _ _ (dual_flip A) (dual_preserves A)]

theorem dual_mix (h : R) (C : Change D) (x y : Space D f) :
    full h D f (mix (dual C) (dual C) f x) (mix C C f y) = full h D f x y := by
  rw [full_entry,full_entry,mix_form _ _ _ _ _ _ (dual_preserves C) (dual_preserves C)]

omit [Fintype D] [DecidableEq D] in
/-- The distinguished component vanishes in both halves after undoing a
basis change, provided its row annihilates the supported coordinates. -/
theorem mix_zero (o : D) (S : Finset D) (A B : Change D)
    (ha : ∀ x, (∀ i ∉ S, x i = 0) → A.symm x o = 0)
    (hb : ∀ x, (∀ i ∉ S, x i = 0) → B.symm x o = 0)
    (x : Space D f) (hx : ∀ i ∉ S, x i = 0) : (mix A B f).symm x o = 0 := by
  apply Prod.ext <;> funext j
  · exact ha (fun i => (x i).1 j) fun i hi => by rw [hx i hi];rfl
  · exact hb (fun i => (x i).2 j) fun i hi => by rw [hx i hi];rfl

end CDComplexity.Walsh

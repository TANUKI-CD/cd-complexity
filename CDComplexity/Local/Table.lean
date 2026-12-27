import CDComplexity.Local.Maps

/-!
# Evaluation of the diagonal table

The table is computed only once for all the groups of copies. Its
cost is kept separate from operations on the data.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local.Term
open Set
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {C H I J D : Type} [Fintype H] {n W : ℕ} {S : Set A}
  (B : Term R A C H I J)

def table (c : H → A) (s : C) : A := ∑ h, algebraMap R A (B.sign h s) * c h

variable [Fintype C] [Fintype I]

def evaluate (c : H → A) (x : C × I → A) : C × J → A :=
  B.post.act fun u => B.table c (B.proj u) * B.pre.act x u

theorem evaluate_eq (c : H → A) (x : C × I → A) (y : C × J) :
    B.evaluate c x y = ∑ h, c h * ∑ i, B.value h i y * x i := by
  unfold evaluate Kernel.act table value
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
theorem table_steps (c : H → A) (hc : ∀ h, Steps R S 0 {c h}) :
    Steps R S (Fintype.card C * (Fintype.card H * 2)) (range (B.table c)) :=
  Steps.tabulate _ fun _ => Steps.sumOf _ fun h => (hc h).scale _

variable {B}

theorem Ok.evaluate_steps [Fintype D] (hb : B.Ok n W) (c : H → A)
    (hc : ∀ h, Steps R S 0 {c h}) (x : D → C × I → A) (hx : ∀ d i, x d i ∈ S) :
    Steps R S (Fintype.card C * (Fintype.card H * 2) +
      (2*n+1)*(Fintype.card D*Fintype.card C*W)) (⋃ d, range (B.evaluate c (x d))) := by
  let y (d : D) (u : B.U) := B.table c (B.proj u) * B.pre.act (x d) u
  have h₁ := (B.table_steps c hc).join (apply_many hb.2.1 x hx)
  have h₂ : Steps R (range (B.table c) ∪ ⋃ d, range (B.pre.act (x d)))
      (Fintype.card D * (Fintype.card B.U * 1)) (⋃ d, range (y d)) := by
    refine Steps.gather _ fun d => Steps.tabulate _ fun u => ?_
    exact .mul (Or.inl (mem_range_self _))
      (Or.inr (mem_iUnion.mpr ⟨d,mem_range_self u⟩))
  have h₃ := apply_many hb.2.2 y (S := ⋃ d, range (y d))
    (fun d u => mem_iUnion.mpr ⟨d,mem_range_self u⟩)
  refine ((h₁.thenDo h₂).thenDo h₃).mono ?_
  rw [mul_one]
  have h := Nat.mul_le_mul_left (Fintype.card D) hb.1
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left h _) _)
  exact le_of_eq (by ring)

end CDComplexity.Local.Term

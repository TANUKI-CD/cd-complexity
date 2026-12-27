import CDComplexity.Walsh.Fast

/-! # Zero-cost rewiring, inclusions and restrictions of rows -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Set
open scoped Kronecker

variable {R : Type} [CommRing R] {V X Y Z : Type}

def pull (R : Type) [CommRing R] [DecidableEq Y] (e : X → Y) : Matrix X Y R :=
  of fun x y => if e x = y then 1 else 0

section Pull
variable [Fintype Y] [DecidableEq Y] (e : X → Y)

@[simp] theorem pull_mul (M : Matrix Y Z R) (x : X) (z : Z) :
    (pull R e * M) x z = M (e x) z := by simp [mul_apply,pull,ite_mul]

@[simp] theorem mul_pull (M : Matrix Z Y R) (z : Z) (x : X) :
    (M * (pull R e)ᵀ) z x = M z (e x) := by simp [mul_apply,pull,mul_ite]

theorem Run.pull : Run (Walsh.pull R e) 0 := by
  apply Run.copy
  exact fun x => ⟨e x,by simp [Walsh.pull],fun y hy => by simp [Walsh.pull,Ne.symm hy]⟩

theorem pull_comp [DecidableEq Z] (g : Y → Z) :
    pull R e * pull R g = pull R (g ∘ e) := by
  ext x z;rw [pull_mul];rfl

theorem pull_inv [DecidableEq X] (p : X ≃ Y) :
    pull R p * pull R p.symm = 1 := by
  ext x z;rw [pull_mul]; simp [pull,Matrix.one_apply]

omit [Fintype Y] in
theorem pull_transpose [DecidableEq X] (p : X ≃ Y) :
    (pull R p)ᵀ = pull R p.symm := by
  ext x z; simp [pull,p.symm_apply_eq,eq_comm]

theorem pull_cancel [DecidableEq X] (p : X ≃ Y) :
    pull R p * (pull R p)ᵀ = 1 := by rw [pull_transpose,pull_inv]

omit [Fintype Y] in
theorem Run.push [Fintype X] (he : Function.Injective e) :
    Run (Walsh.pull R e)ᵀ 0 := by
  classical
  intro A _ _ x
  refine ((Steps.read (Subset.rfl : range x ⊆ range x) (R := R)).join Steps.zero).outputs ?_
  rintro a ⟨y,rfl⟩
  by_cases h : ∃ i, e i = y
  · obtain ⟨i,rfl⟩ := h
    left
    exact ⟨i,by simp [act,Walsh.pull,ite_smul,he.eq_iff]⟩
  · right
    push Not at h
    simp [act,Walsh.pull,h]

end Pull

variable [DecidableEq V] [DecidableEq X]

def get (R X : Type) [CommRing R] [DecidableEq X] (v : V) := pull R (Prod.mk v : X → V × X)
def put (R X : Type) [CommRing R] [DecidableEq X] (v : V) := (get R X v)ᵀ

variable [Fintype V] [Fintype X]

theorem Run.get (v : V) : Run (Walsh.get R X v) 0 := Run.pull _
omit [Fintype V] in
theorem Run.put (v : V) : Run (Walsh.put R X v) 0 :=
  Run.push _ (fun _ _ h => (Prod.mk.inj h).2)

@[simp] theorem get_put (v w : V) :
    get R X v * put R X w = if v=w then 1 else 0 := by
  ext x y
  rw [get,put,get,pull_mul]
  by_cases hv : v=w
  · simp [pull,hv,Matrix.one_apply,eq_comm]
  · simp [pull,hv,Ne.symm hv]

theorem assemble (M : Matrix X X R) :
    ∑ v : V, put R X v * M * get R X v = (1 : Matrix V V R) ⊗ₖ M := by
  ext ⟨v,x⟩ ⟨w,y⟩
  simp [Matrix.sum_apply,Matrix.mul_apply,get,put,pull,ite_mul,mul_ite,Matrix.one_apply,ite_and,eq_comm]

omit [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq X] in
theorem sum_kron {I : Type} (s : Finset I) (M : I → Matrix X Y R) (P : Matrix V Z R) :
    (∑ i ∈ s, M i) ⊗ₖ P = ∑ i ∈ s, M i ⊗ₖ P := by
  ext ⟨x,v⟩ ⟨y,z⟩; simp [Matrix.sum_apply,Finset.sum_mul]

omit [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq X] in
theorem kron_sum {I : Type} (s : Finset I) (M : I → Matrix X Y R) (P : Matrix V Z R) :
    P ⊗ₖ (∑ i ∈ s, M i) = ∑ i ∈ s, P ⊗ₖ M i := by
  ext ⟨v,x⟩ ⟨z,y⟩; simp [Matrix.sum_apply,Finset.mul_sum]

end CDComplexity.Walsh

import CDComplexity.Arithmetic.Quadratic
import CDComplexity.Clifford

/-!
# Circuit costs for products of linear maps

A kernel is indexed first by input, then by output. Applying a tensor
product takes two stages, one along each axis. All changes of finite
index sets below are permutations of wires.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open Set

variable {I J K I' J' : Type} {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {n m : ℕ} {S : Set A}

def Kernel (I J : Type) (A : Type*) := I → J → A

namespace Kernel

instance : CoeFun (Kernel I J A) (fun _ => I → J → A) := ⟨fun f => f⟩

def tensor (f : Kernel I J A) (g : Kernel I' J' A) : Kernel (I × I') (J × J') A :=
  fun x y => f x.1 y.1 * g x.2 y.2

def relabel (f : Kernel I J A) (e : I' ≃ I) (d : J' ≃ J) : Kernel I' J' A :=
  fun x y => f (e x) (d y)

variable [Fintype I]

def act (f : Kernel I J A) (x : I → A) (j : J) : A := ∑ i, f i j * x i

def Efficient (R : Type*) [CommRing R] [Algebra R A] (f : Kernel I J A) (n : ℕ) : Prop :=
  ∀ (S : Set A) (x : I → A), (∀ i, x i ∈ S) → Steps R S n (range (f.act x))

variable {f : Kernel I J A} {g : Kernel I' J' A}

theorem Efficient.mono (hf : f.Efficient R n) (h : n ≤ m) : f.Efficient R m :=
  fun _ _ hx => (hf _ _ hx).mono h

variable [Fintype I']

theorem act_relabel (f : Kernel I J A) (e : I' ≃ I) (d : J' ≃ J) (x : I' → A) (j : J') :
    (f.relabel e d).act x j = f.act (x ∘ e.symm) (d j) := by
  exact Fintype.sum_equiv e _ _ (fun i => by simp [relabel])

theorem Efficient.relabel (hf : f.Efficient R n) (e : I' ≃ I) (d : J' ≃ J) :
    (f.relabel e d).Efficient R n := by
  intro S x hx
  refine (hf S (x ∘ e.symm) (fun i => hx _)).outputs ?_
  rintro _ ⟨j,rfl⟩
  exact ⟨_,(act_relabel ..).symm⟩

theorem act_tensor (f : Kernel I J A) (g : Kernel I' J' A) (x : I × I' → A) (y : J × J') :
    (f.tensor g).act x y =
      g.act (fun i' => f.act (fun i => x (i,i')) y.1) y.2 := by
  simp only [act,Fintype.sum_prod_type,tensor,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Efficient.tensor [Fintype J] (hf : f.Efficient R n) (hg : g.Efficient R m) :
    (f.tensor g).Efficient R (Fintype.card I'*n + Fintype.card J*m) := by
  intro S x hx
  let y (i' : I') := f.act (fun i => x (i,i'))
  have h₁ : Steps R S (Fintype.card I'*n) (⋃ i', range (y i')) :=
    Steps.gather _ fun _ => hf _ _ (fun _ => hx _)
  have h₂ : Steps R (⋃ i', range (y i')) (Fintype.card J*m)
      (⋃ j, range (g.act (fun i' => y i' j))) :=
    Steps.gather _ fun j => hg _ _ (fun i' => mem_iUnion.mpr ⟨i',mem_range_self j⟩)
  refine (h₁.thenDo h₂).outputs ?_
  rintro _ ⟨j,rfl⟩
  exact mem_iUnion.mpr ⟨j.1,j.2,(act_tensor ..).symm⟩

end Kernel

/-- Running a kernel on independent copies. -/
theorem apply_many [Fintype I] [Fintype K] {f : Kernel I J A} (hf : f.Efficient R n)
    (x : K → I → A) (hx : ∀ k i, x k i ∈ S) :
    Steps R S (Fintype.card K*n) (⋃ k, range (f.act (x k))) :=
  Steps.gather _ fun k => hf _ _ (hx k)

end CDComplexity.Local

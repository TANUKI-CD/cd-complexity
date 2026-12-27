import CDComplexity.Local.Axes

/-!
# From linear maps on copies to kernels

The Clifford identity uses curried arrays. This file converts such
maps to kernels and transfers the step counts without a charge for
rearranging the arrays.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open Set Classical
open MachineProofs.LoopAlgebras

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {C I J K : Type} {n m W r : ℕ}

abbrev Maps (A : Type*) [CommRing A] (C I J : Type) :=
  (C → I → A) →ₗ[A] (C → J → A)

def delta (A : Type*) [CommRing A] (x : C × I) (s : C) (i : I) : A :=
  flag A ((s,i) = x)

def entries (F : Maps A C I J) : Kernel (C × I) (C × J) A :=
  fun x y => F (delta A x) y.1 y.2

def values (x : C → I → A) := range (Function.uncurry x)

omit [CommRing A] in
theorem in_values (x : C → I → A) (s : C) (i : I) : x s i ∈ values x :=
  ⟨(s,i),rfl⟩

def Cost (R : Type*) [CommRing R] [Algebra R A] (F : Maps A C I J) (n : ℕ) : Prop :=
  ∀ (S : Set A) (x : C → I → A), (∀ s i, x s i ∈ S) → Steps R S n (values (F x))

variable {F : Maps A C I J} {G : Maps A C J K}

theorem Cost.comp (hg : Cost R G m) (hf : Cost R F n) : Cost R (G.comp F) (n+m) :=
  fun _ _ h => (hf _ _ h).thenDo (hg _ _ (in_values _))

theorem Cost.mono (h : Cost R F n) (hn : n ≤ m) : Cost R F m :=
  fun _ _ hx => (h _ _ hx).mono hn

theorem Cost.id : Cost R (LinearMap.id : Maps A C I I) 0 := by
  intro S x hx
  exact Steps.read (by rintro _ ⟨⟨s,i⟩,rfl⟩;exact hx s i)

variable [Fintype C] [Fintype I]

theorem delta_expansion (x : C → I → A) :
    (∑ t : C × I, x t.1 t.2 • delta A t) = x := by
  funext s i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,delta]
  rw [Fintype.sum_eq_single (s,i)]
  · simp
  · intro t ht; simp [Ne.symm ht]

theorem entries_act (F : Maps A C I J) (x : C → I → A) :
    (entries F).act (Function.uncurry x) = Function.uncurry (F x) := by
  funext y
  calc
    _ = F (∑ t : C × I, x t.1 t.2 • delta A t) y.1 y.2 := by
      simp only [Kernel.act,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,Function.uncurry]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    _ = _ := by rw [delta_expansion];rfl

theorem Cost.entries (h : Cost R F n) : (Local.entries F).Efficient R n := by
  intro S x hx
  have hh := h S (Function.curry x) (fun _ _ => hx _)
  rw [values,←entries_act] at hh
  exact hh

variable {H : Type}
def term (F : Maps A C I J) (G : Maps A C J K) (a : H → C → R)
    [Fintype J] : Term R A C H I K where
  U := C × J
  finite := inferInstanceAs (Fintype (C × J))
  proj := Prod.fst
  sign := a
  pre := entries F
  post := entries G

variable [Fintype J]

theorem term_ok (hF : Cost R F (n*(Fintype.card C*W)))
    (hG : Cost R G (n*(Fintype.card C*W))) (a : H → C → R) (hw : Fintype.card J ≤ W) :
    (term F G a).Ok n W :=
  ⟨(Fintype.card_prod _ _).trans_le (Nat.mul_le_mul_left _ hw),hF.entries,hG.entries⟩

omit [Fintype I] in
theorem term_value (F : Maps A C I J) (G : Maps A C J K) (a : H → C → R)
    (h : H) (x : C × I) (y : C × K) :
    (term F G a).value h x y =
      G (fun s => algebraMap R A (a h s) • F (delta A x) s) y.1 y.2 := by
  have he := congrFun (entries_act G (fun s => algebraMap R A (a h s) • F (delta A x) s)) y
  refine Eq.trans ?_ he
  unfold Term.value Kernel.act
  change (∑ t : C × J, F (delta A x) t.1 t.2 * algebraMap R A (a h t.1) *
    entries G t y) = _
  simp only [Function.uncurry,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end CDComplexity.Local

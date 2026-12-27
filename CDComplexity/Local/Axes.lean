import CDComplexity.Local.Fast

/-!
# Products along finitely many axes

Passive axes require no Clifford factors. Active axes may have
different dimensions, as occurs for the paired monomial maps.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open Set Classical
universe u
variable {I H : Type} {A R : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {r a : ℕ}

def same (H I : Type) : Family H I I := fun _ i j => i = j

def unitKernel (A : Type*) [CommRing A] (I : Type) : Kernel I I A :=
  fun i j => flag A (i = j)

theorem unit_efficient [Fintype I] : (unitKernel A I).Efficient R 0 := by
  intro S x hx
  apply Steps.read
  rintro _ ⟨j,rfl⟩
  have h : (unitKernel A I).act x j = x j := by
    rw [Kernel.act,Fintype.sum_eq_single j]
    · simp [unitKernel]
    · intro i h; simp [unitKernel,h]
  rw [h]; exact hx j

def unitTerm (R A : Type*) [CommRing R] [CommRing A] (H I : Type) [Fintype I] :
    Term R A Unit H I I where
  U := Unit × I
  finite := by infer_instance
  proj := Prod.fst
  sign := fun _ _ => 1
  pre := unitKernel A _
  post := unitKernel A _

theorem Fast.same (r : ℕ) (H I : Type) [Fintype I] :
    Fast.{u} r 0 (Fintype.card I) (Local.same H I) := by
  refine ⟨le_rfl,le_rfl,?_⟩
  intro R A _ _ _ h2
  refine ⟨Unit,Unit,inferInstance,inferInstance,fun _ => unitTerm R A H I,
    by simp,by simp,?_,?_⟩
  · intro b
    simp only [Term.Ok,rate,zero_mul]
    exact ⟨(Fintype.card_prod _ _).le,unit_efficient,unit_efficient⟩
  · intro h s t i j
    rw [Fintype.sum_unique]
    unfold Term.value
    rw [Fintype.sum_eq_single (show (unitTerm R A H I).U from (s,i))]
    · simp [unitTerm,unitKernel,Local.same]
    · intro y hy
      change flag A ((s,i) = y) * _ * _ = 0
      erw [flag_no (Ne.symm hy),zero_mul,zero_mul]

theorem Fast.axes {X Y : Fin a → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (M : ∀ i, Family H (X i) (Y i)) (w : Fin a → ℕ)
    (h : ∀ i, Fast.{u} r 1 (w i) (M i)) :
    Fast.{u} r a (∏ i, w i) (fun j (x : ∀ i, X i) (y : ∀ i, Y i) => ∀ i, M i j (x i) (y i)) := by
  induction a with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.prod_empty]
    have hs := Fast.same.{u} r H Unit
    rw [Fintype.card_unit] at hs
    refine (hs.relabel (Equiv.ofUnique (∀ i, X i) _) (Equiv.ofUnique (∀ i, Y i) _)).congr ?_
    intro j x y
    exact iff_of_true (Subsingleton.elim ..) (fun i => Fin.elim0 i)
  | succ n ih =>
    have g := ih (fun i => M i.succ) (fun i => w i.succ) (fun i => h i.succ)
    rw [Fin.prod_univ_succ]
    have hm := ((h 0).prod g).relabel (Fin.consEquiv X).symm (Fin.consEquiv Y).symm
    rw [Nat.add_comm 1 n] at hm
    exact hm.congr fun j x y => (Fin.forall_fin_succ (P := fun i => M i j (x i) (y i))).symm

def zip {a : ℕ} (X Y : Fin a → Type) :
    ((∀ i, X i) × (∀ i, Y i)) ≃ (∀ i, X i × Y i) where
  toFun x i := (x.1 i,x.2 i)
  invFun y := (fun i => (y i).1,fun i => (y i).2)
  left_inv _ := rfl
  right_inv _ := rfl

end CDComplexity.Local

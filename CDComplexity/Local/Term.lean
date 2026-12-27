import CDComplexity.Local.Kernel

/-!
# One summand of a local diagonalization

Each summand has a fixed input map, a diagonal with entries indexed
by the copies alone, and a fixed output map. The intermediate data
space may be different for each summand.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {H I J C H' I' J' C' : Type} {n m W V : ℕ}

def cross : (C × C') × (I × I') ≃ (C × I) × (C' × I') where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

structure Term (R A : Type*) (C H I J : Type) where
  U : Type
  finite : Fintype U
  proj : U → C
  sign : H → C → R
  pre : Kernel (C × I) U A
  post : Kernel U (C × J) A

attribute [instance] Term.finite

namespace Term
variable (B : Term R A C H I J)

def value (h : H) (x : C × I) (y : C × J) : A :=
  ∑ u, B.pre x u * algebraMap R A (B.sign h (B.proj u)) * B.post u y

def relabel (k : H' → H) (e : I' ≃ I) (d : J' ≃ J) : Term R A C H' I' J' where
  U := B.U
  finite := B.finite
  proj := B.proj
  sign := fun h => B.sign (k h)
  pre := B.pre.relabel ((Equiv.refl _).prodCongr e) (Equiv.refl _)
  post := B.post.relabel (Equiv.refl _) ((Equiv.refl _).prodCongr d)

theorem value_relabel (k : H' → H) (e : I' ≃ I) (d : J' ≃ J) (h : H') (x : C × I') (y : C × J') :
    (B.relabel k e d).value h x y = B.value (k h) (x.1,e x.2) (y.1,d y.2) := rfl

def tensor (D : Term R A C' H I' J') : Term R A (C × C') H (I × I') (J × J') where
  U := B.U × D.U
  finite := inferInstanceAs (Fintype (B.U × D.U))
  proj := fun u => (B.proj u.1,D.proj u.2)
  sign := fun h s => B.sign h s.1 * D.sign h s.2
  pre := (B.pre.tensor D.pre).relabel cross (Equiv.refl _)
  post := (B.post.tensor D.post).relabel (Equiv.refl _) cross

theorem value_tensor (D : Term R A C' H I' J') (h : H) (x : (C × C') × I × I')
    (y : (C × C') × J × J') :
    (B.tensor D).value h x y =
      B.value h (x.1.1,x.2.1) (y.1.1,y.2.1) * D.value h (x.1.2,x.2.2) (y.1.2,y.2.2) := by
  unfold value
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  change (∑ u : B.U × D.U, (B.pre (x.1.1,x.2.1) u.1 * D.pre (x.1.2,x.2.2) u.2) *
    algebraMap R A (B.sign h (B.proj u.1) * D.sign h (D.proj u.2)) *
    (B.post u.1 (y.1.1,y.2.1) * D.post u.2 (y.1.2,y.2.2))) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

variable [Fintype C] [Fintype I]

/-- The bound n is the cost per copy and unit of width. -/
def Ok (n W : ℕ) : Prop :=
  Fintype.card B.U ≤ Fintype.card C * W ∧
  B.pre.Efficient R (n*(Fintype.card C*W)) ∧ B.post.Efficient R (n*(Fintype.card C*W))

variable {B}

theorem Ok.mono (h : B.Ok n W) (hn : n ≤ m) (hw : W ≤ V) : B.Ok m V :=
  ⟨h.1.trans (by gcongr),h.2.1.mono (by gcongr),h.2.2.mono (by gcongr)⟩

variable [Fintype I']

theorem Ok.relabel (h : B.Ok n W) (k : H' → H) (e : I' ≃ I) (d : J' ≃ J) :
    (B.relabel k e d).Ok n W :=
  ⟨h.1,h.2.1.relabel _ _,h.2.2.relabel _ _⟩

theorem Ok.tensor [Fintype J] [Fintype C'] {D : Term R A C' H I' J'}
    (h : B.Ok n W) (g : D.Ok m V) (hj : Fintype.card J ≤ W) (hi : Fintype.card I' ≤ V) :
    (B.tensor D).Ok (n+m) (W*V) := by
  have hc := Nat.mul_le_mul h.1 g.1
  refine ⟨?_,(h.2.1.tensor g.2.1).relabel cross (Equiv.refl _) |>.mono ?_,
    (h.2.2.tensor g.2.2).relabel (Equiv.refl _) cross |>.mono ?_⟩
  · change Fintype.card (B.U × D.U) ≤ _
    rw [Fintype.card_prod,Fintype.card_prod]
    exact hc.trans (le_of_eq (by ring))
  · rw [Fintype.card_prod,Fintype.card_prod]
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi))
      (Nat.mul_le_mul_right _ h.1)).trans (le_of_eq (by ring))
  · rw [Fintype.card_prod,Fintype.card_prod]
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ g.1)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj))).trans (le_of_eq (by ring))

end Term
end CDComplexity.Local

import CDComplexity.Local.Neighbors

/-!
# Pairings and the cost of a centered sum

The variable combination of maps is evaluated once at each vertex.
In a terminal expression we apply one variable map per edge to data
already restricted to smaller index sets.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open MachineProofs.LoopAlgebras Set
universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {H T I J : Type} [Fintype H] [Fintype T] [Fintype I] [Fintype J]
  {S : Set A} {c d L p q r W V P K Z : ℕ}

def dot (x y : T → J → A) := ∑ z : T × J, x z.1 z.2 * y z.1 z.2

def pairing (M : I → J → Prop) (x : I → A) (y : J → A) := ∑ j, op A M x j * y j

def centered (M : Family H I J) (N : Family (Fin L) I J)
    (a : Index L → H → A) (x y : Arrays A L T I) :=
  ∑ v, dot (parallel M (a v) (x v)) (neighbors N y v)

theorem dot_eq (M : Family H I J) (a : H → A) (x : T → I → A) (y : T → J → A) :
    dot (parallel M a x) y = ∑ h, a h * ∑ t, pairing (M h) (x t) (y t) := by
  rw [dot,Fintype.sum_prod_type]
  simp only [parallel,applyFamily,pairing,op_apply,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem centered_eq (M : Family H I J) (N : Family (Fin L) I J)
    (a : Index L → H → A) (x y : Arrays A L T I) :
    centered M N a x y = ∑ v, ∑ i, ∑ h, a v h * ∑ t,
      pairing (M h) (x v t) (op A (N i) (y (toggle v i) t)) := by
  simp only [centered,dot_eq]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm (f := fun i h => a v h * ∑ t,
    pairing (M h) (x v t) (op A (N i) (y (toggle v i) t)))]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.mul_sum,Finset.sum_comm (f := fun i t =>
    pairing (M h) (x v t) (op A (N i) (y (toggle v i) t)))]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [pairing,neighbors,←op_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem dot_steps {x y : T → J → A} (hx : Steps R S c (values x)) (hy : Steps R S d (values y)) :
    Steps R S (c+d+Fintype.card T*Fintype.card J*2) {dot x y} := by
  rw [← Fintype.card_prod]
  refine (hx.join hy).thenDo (Steps.sumOf _ fun z => ?_)
  exact Steps.mul (Or.inl (in_values x z.1 z.2)) (Or.inr (in_values y z.1 z.2))

def edgeCost (P r K Z : ℕ) := budget P r K Z + Z*2
def centerCost (L P r K Z : ℕ) :=
  2^L*budget P r K Z + (2^L*budget P r L Z + Z*(2*walshCost L+2^L)) + 2^L*(Z*2+1)

theorem edge_steps {M : Family H I J} (hm : Fast.{u} r p W M) (h2 : IsUnit (2:R))
    (hp : p ≤ P) (hc : 2^(P*r) ∣ Fintype.card T)
    (hk : Fintype.card H ≤ K) (hw : Fintype.card T * W ≤ Z)
    (a : H → A) (ha : ∀ h, Steps R S 0 {a h}) (x : T → I → A) (y : T → J → A)
    (hx : ∀ t i, x t i ∈ S) (hy : ∀ t j, y t j ∈ S) :
    Steps R S (edgeCost P r K Z) {dot (parallel M a x) y} := by
  have h₁ := hm.run h2 ((pow_dvd_pow _ (Nat.mul_le_mul_right r hp)).trans hc) a ha x hx
  have h₂ : Steps R S 0 (values y) := .read (by rintro _ ⟨⟨t,j⟩,rfl⟩;exact hy _ _)
  apply (dot_steps h₁ h₂).mono
  rw [add_zero]
  exact Nat.add_le_add (budget_mono hp hk hw)
    (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hm.output).trans hw))

theorem center_steps {M : Family H I J} {N : Family (Fin L) I J}
    (hm : Fast.{u} r p W M) (hn : Fast.{u} r q V N) (h2 : IsUnit (2:R))
    (hp : p ≤ P) (hq : q ≤ P) (hc : 2^(P*r) ∣ Fintype.card T)
    (hk : Fintype.card H ≤ K) (hw : Fintype.card T * W ≤ Z) (hv : Fintype.card T * V ≤ Z)
    (a : Index L → H → A) (ha : ∀ v h, Steps R S 0 {a v h}) (x y : Arrays A L T I)
    (hx : ∀ v t i, x v t i ∈ S) (hy : ∀ v t i, y v t i ∈ S) :
    Steps R S (centerCost L P r K Z) {centered M N a x y} := by
  have h₁ := Steps.gather (fun v => values (parallel M (a v) (x v)))
    (fun v => hm.run h2 ((pow_dvd_pow _ (Nat.mul_le_mul_right r hp)).trans hc)
      (a v) (ha v) (x v) (hx v))
  have h₂ := hn.neighbors h2 ((pow_dvd_pow _ (Nat.mul_le_mul_right r hq)).trans hc) y hy
  have h₃ := h₁.join h₂
  have h : Fintype.card (Index L) = 2^L := by simp [Index]
  rw [h] at h₃
  refine (h₃.thenDo (Steps.sumOf (fun v => dot (parallel M (a v) (x v)) (neighbors N y v))
    (c := Fintype.card T*Fintype.card J*2) ?_)).mono ?_
  · intro v
    rw [dot,← Fintype.card_prod]
    exact Steps.sumOf _ fun z => .mul (Or.inl (mem_iUnion.mpr ⟨v,in_values _ _ _⟩))
      (Or.inr (in_wires _ v z.1 z.2))
  · rw [h,neighborCost,centerCost]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (budget_mono hp hk hw))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (budget_mono hq le_rfl hv)) (Nat.mul_le_mul_right _ hv)))
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left _ hm.output).trans hw)) _))

end CDComplexity.Local

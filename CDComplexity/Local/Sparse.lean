import CDComplexity.Local.Maps
import CDComplexity.RankReduction

/-!
# Cost of the fixed Clifford maps

For the application algorithm a unique source for each output is enough.
An empty row produces zero at no cost. The signs and the factor of
one half are scalars from the base ring.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open Set Classical MachineProofs.LoopAlgebras Clifford

variable {I J : Type} {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {S : Set A} {r W : ℕ}

def Sparse (M : I → J → Prop) := ∀ j i i', M i j → M i' j → i = i'

theorem map_bit (b : Bool) : algebraMap R A (bitSign R b) = bitSign A b := by
  cases b <;> simp [bitSign]

theorem map_before (s : Index r) (i : Fin r) :
    algebraMap R A (before R s i) = before A s i := by
  simp only [before,map_prod,map_bit]

variable [Fintype I]

def op (A : Type*) [CommRing A] (M : I → J → Prop) : (I → A) →ₗ[A] (J → A) where
  toFun x j := ∑ i, flag A (M i j) * x i
  map_add' x y := by funext j; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext j
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem op_apply (M : I → J → Prop) (x : I → A) (j : J) :
    op A M x j = ∑ i, flag A (M i j) * x i := rfl

theorem op_delta {C : Type} (M : I → J → Prop) (s t : C) (i : I) (j : J) :
    op A M (delta A (s,i) t) j = flag A (s = t ∧ M i j) := by
  rw [op_apply,Fintype.sum_eq_single i]
  · simp [delta,flag_and,mul_comm,eq_comm]
  · intro k hk; simp [delta,hk]

theorem Sparse.free {M : I → J → Prop} (hm : Sparse M) (x : I → A)
    (hx : ∀ i, x i ∈ S) (j : J) : Steps R S 0 {op A M x j} := by
  rw [op_apply]
  by_cases h : ∃ i, M i j
  · obtain ⟨i,hi⟩ := h
    rw [Fintype.sum_eq_single i]
    · rw [flag_yes hi,one_mul]
      exact .use (hx i)
    · intro k hk
      rw [flag_no (show ¬ M k j from fun e => hk (hm j k i e hi)),zero_mul]
  · push Not at h
    simpa [h] using (Steps.zero (R := R) (S := S))

theorem cost_Q (a : R) (r : ℕ) (hw : Fintype.card I ≤ W) :
    Cost R (Q (algebraMap R A a) (I → A) r) (2*r*(Fintype.card (Index r)*W)) := by
  intro S x hx
  apply Steps.mono (c := Fintype.card (Index r × I) * (r * (1+1)))
  · unfold values
    apply Steps.tabulate
    rintro ⟨s,j⟩
    simp only [Function.uncurry,Q_apply,Pi.smul_apply,Finset.sum_apply,J_apply,Z_apply,
      smul_eq_mul,Finset.mul_sum]
    rw (occs := .pos [1]) [← Fintype.card_fin r]
    apply Steps.sumOf
    intro i
    have h := (Steps.use (R := R) (hx (toggle s i) j)).scale
      (a * before R s i * bitSign R (toggle s i i))
    simpa only [map_mul,map_before,map_bit,mul_assoc] using h
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)).trans (le_of_eq (by ring))

variable [Fintype J]

theorem cost_U (M : Family (Fin r) I J) (hm : ∀ l, Sparse (M l))
    (hw : Fintype.card J ≤ W) :
    Cost R (U (fun l => op A (M l))) (2*r*(Fintype.card (Index r)*W)) := by
  intro S x hx
  apply Steps.mono (c := Fintype.card (Index r × J) * (r * (1+1)))
  · unfold values
    apply Steps.tabulate
    rintro ⟨s,j⟩
    simp only [Function.uncurry,U_apply,Finset.sum_apply]
    rw (occs := .pos [1]) [← Fintype.card_fin r]
    apply Steps.sumOf
    intro i
    change Steps R S 1 {op A (M i) (before A s i • x (toggle s i)) j}
    rw [map_smul,Pi.smul_apply,smul_eq_mul,←map_before (R := R)]
    exact ((hm i).free _ (hx (toggle s i)) j).scale _
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)).trans (le_of_eq (by ring))

end CDComplexity.Local

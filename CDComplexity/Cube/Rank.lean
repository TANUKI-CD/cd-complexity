import CDComplexity.Cube.Shift
import CDComplexity.Cut

/-! # From the coefficient matrices to rank of the weighted cube -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Set MachineProofs.LoopAlgebras

variable {R : Type*} [CommRing R] {J K B : Type} [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype B] {L : ℕ}

theorem cube_atomic (w : Weights R L) (f h : Data R L J) :
    cube w f h = ∑ z : Weight L, w z * ∑ x, f x * ∑ y, atomic R J z y x * h y := by
  rw [cube,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single ξ]
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Fintype.sum_eq_single (toggle ξ i,j)]
    · simp [atomic]
    · rintro ⟨η,k⟩ hn
      simp [atomic,show ¬ (η=toggle ξ i ∧ k=j) from fun p => hn (Prod.ext p.1 p.2)]
  · intro η hn
    simp [atomic,hn]

theorem Factored.cube_rank (h : Factored (atomic R J (L := L)) 1 B) :
    TriRankLE (cube (R := R) (L := L) (I := J)) (Fintype.card B) := by
  obtain ⟨p,q,r,he⟩ := h
  simp only [one_mul] at he
  refine TriRankLE.of_sum (fun b => row (fun w => p w b)) (fun b => row (fun x => r x b))
    (fun b => row (fun y => q y b)) ?_
  intro w f g
  rw [cube_atomic]
  conv_rhs =>
    simp only [row_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [he,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [Fintype J] [Fintype K] in
/-- Independent blocks of columns and a final restriction. An injection
can leave arbitrary columns unused. -/
theorem Factored.pad (h : Factored (atomic R J (L := L)) 1 B)
    (d : ℕ) (e : K ↪ Fin d × J) :
    Factored (atomic R K (L := L)) 1 (Fin d × B) := by
  obtain ⟨p,q,r,he⟩ := h
  simp only [one_mul] at he
  refine ⟨fun w b => p w b.2,
    fun y b => if b.1 = (e y.2).1 then q (y.1,(e y.2).2) b.2 else 0,
    fun x b => if b.1 = (e x.2).1 then r (x.1,(e x.2).2) b.2 else 0,?_⟩
  rintro w ⟨η,k⟩ ⟨ξ,j⟩
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single (e k).1]
  · simp only [one_mul,eq_self,ite_true]
    by_cases h : (e k).1=(e j).1
    · simp only [h,ite_true,eq_self,← he,atomic, Matrix.of_apply]
      have hk : (e k).2 = (e j).2 ↔ k=j :=
        ⟨fun h' => e.injective (Prod.ext h h'), fun he => by rw [he]⟩
      simp only [hk]
    · have hn : k ≠ j := fun he => h (by rw [he])
      simp [atomic,h,hn]
  · intro i hi; simp [hi]

theorem Factored.grouping (h : Factored (atomic R J (L := L)) 1 B)
    (hJ : 0 < Fintype.card J) (hK : Fintype.card J ≤ Fintype.card K)
    {C : ℕ} (hb : Fintype.card B ≤ C * 2^L * Fintype.card J) :
    TriRankLE (cube (R := R) (L := L) (I := K)) (2*C*2^L*Fintype.card K) := by
  let d := Fintype.card K / Fintype.card J + 1
  have hd : Fintype.card K ≤ d * Fintype.card J :=
    (Nat.lt_mul_div_succ _ hJ).le.trans (by rw [Nat.mul_comm])
  let e : K ↪ Fin d × J := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_prod,Fintype.card_fin]; exact hd) |>.some
  have hd' : d * Fintype.card J ≤ 2*Fintype.card K := by
    unfold d
    rw [Nat.add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hK
  refine (h.pad d e).cube_rank.mono ?_
  rw [Fintype.card_prod,Fintype.card_fin]
  calc
    _ ≤ d*(C*2^L*Fintype.card J) := Nat.mul_le_mul_left d hb
    _ = C*2^L*(d*Fintype.card J) := by ring
    _ ≤ C*2^L*(2*Fintype.card K) := Nat.mul_le_mul_left _ hd'
    _ = _ := by ring

end CDComplexity.Cube

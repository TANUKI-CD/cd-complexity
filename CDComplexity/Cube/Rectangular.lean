import CDComplexity.Cube.SecondShift

/-!
# Shared rectangular matrices

The weights are chosen once for the entire matrix argument. A
factorization of the Kronecker products with an identity on K columns
therefore gives a bilinear algorithm in the two arguments (w,X).
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Matrix MachineProofs.Arithmetic MachineProofs.Arithmetic.Proofs
open scoped Kronecker

variable {R : Type*} [CommRing R] {I X Y J K B : Type}
  [Fintype I] [Fintype Y] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype B] {M : I → Matrix X Y R}

/-- The map of Proposition 7.5. -/
def rectangular (M : I → Matrix X Y R) (w : I → R) (A : Matrix Y K R) : Matrix X K R :=
  (∑ i, w i • M i) * A

theorem rectangular_entry (w : I → R) (A : Matrix Y K R) (x : X) (k : K) :
    rectangular M w A x k =
      ∑ i, w i * ∑ y : Y × K, (M i ⊗ₖ (1 : Matrix K K R)) (x,k) y * A y.1 y.2 := by
  rw [rectangular, Matrix.sum_mul]
  simp only [Matrix.smul_mul]
  simp [Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]

def readMatrix (r : Y × K → R) : Matrix Y K R →ₗ[R] R where
  toFun A := ∑ y, r y * A y.1 y.2
  map_add' A B := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c A := by simp [Finset.mul_sum, mul_left_comm]

omit [DecidableEq K] in
theorem readMatrix_apply (r : Y × K → R) (A : Matrix Y K R) :
    readMatrix r A = ∑ y, r y * A y.1 y.2 := rfl

theorem Factored.rectangular_rank
    (h : Factored (fun i => M i ⊗ₖ (1 : Matrix K K R)) 1 B) :
    HasBilinearRankAtMost (R := R) (rectangular (K := K) M) (Fintype.card B) := by
  obtain ⟨p,q,r,he⟩ := h
  simp only [one_mul] at he
  refine finite_indexed_bilinear_rank B _ (fun b => row fun i => p i b)
    (fun b => readMatrix fun y => r y b) (fun b => Matrix.of fun x k => q (x,k) b) ?_
  intro w A
  ext x k
  rw [rectangular_entry]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, row_apply, readMatrix_apply,
    smul_eq_mul, he, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [Fintype I] [Fintype Y] [Fintype J] [Fintype K] in
theorem Factored.rectangular_pad
    (h : Factored (fun i => M i ⊗ₖ (1 : Matrix J J R)) 1 B)
    (d : ℕ) (e : K ↪ Fin d × J) :
    Factored (fun i => M i ⊗ₖ (1 : Matrix K K R)) 1 (Fin d × B) := by
  obtain ⟨p,q,r,he⟩ := h
  simp only [one_mul] at he
  refine ⟨fun i b => p i b.2,
    fun x b => if b.1 = (e x.2).1 then q (x.1,(e x.2).2) b.2 else 0,
    fun y b => if b.1 = (e y.2).1 then r (y.1,(e y.2).2) b.2 else 0,?_⟩
  rintro i ⟨x,k⟩ ⟨y,l⟩
  simp only [Fintype.sum_prod_type, one_mul, kronecker_apply]
  rw [Fintype.sum_eq_single (e k).1]
  · by_cases hg : (e k).1 = (e l).1
    · have heq : (e k).2 = (e l).2 ↔ k = l :=
        ⟨fun hh => e.injective (Prod.ext hg hh), fun h => by rw [h]⟩
      simp only [hg, eq_self, ite_true, ← he]
      simp [Matrix.one_apply, heq]
    · have hne : k ≠ l := fun h => hg (by rw [h])
      simp [hg, hne]
  · intro j hj; simp [hj]

theorem Factored.rectangular_group
    (h : Factored (fun i => M i ⊗ₖ (1 : Matrix J J R)) 1 B)
    (hj : 0 < Fintype.card J) (hk : Fintype.card J ≤ Fintype.card K)
    {C : ℕ} (hb : Fintype.card B ≤ C * Fintype.card J) :
    HasBilinearRankAtMost (R := R) (rectangular (K := K) M) (2*C*Fintype.card K) := by
  let d := Fintype.card K / Fintype.card J + 1
  have hd : Fintype.card K ≤ d * Fintype.card J :=
    (Nat.lt_mul_div_succ _ hj).le.trans (by rw [Nat.mul_comm])
  let e : K ↪ Fin d × J := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_prod,Fintype.card_fin]; exact hd) |>.some
  have hd' : d * Fintype.card J ≤ 2*Fintype.card K := by
    unfold d
    rw [Nat.add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hk
  refine bilinear_rank_monotone _ _ _ ?_ (h.rectangular_pad d e).rectangular_rank
  rw [Fintype.card_prod, Fintype.card_fin]
  calc
    _ ≤ d*(C*Fintype.card J) := Nat.mul_le_mul_left _ hb
    _ = C*(d*Fintype.card J) := by ring
    _ ≤ C*(2*Fintype.card K) := Nat.mul_le_mul_left _ hd'
    _ = _ := by ring

end CDComplexity.Cube

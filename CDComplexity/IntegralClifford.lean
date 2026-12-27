import CDComplexity.Clifford

/-!
# A four-term identity without division

For the rank argument, the diagonal operators can project onto the
copies with bit j set. Write Cⱼ = Jⱼ Pⱼ. Flipping that bit exchanges the
two complementary projections, so Jᵢ Cⱼ + Cⱼ Jᵢ = [i=j] I. Moreover
[∑ Cᵢ, Pⱼ] = Cⱼ. This removes both divisions by two in the argument
with signs and permits the auxiliary rings in Section 7 to be arbitrary.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Clifford
open MachineProofs.LoopAlgebras

variable {d : ℕ} {R X Y : Type*} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

def mask (R : Type*) [CommRing R] (b : Bool) : R := if b then 1 else 0

def P (R X : Type*) [CommRing R] [AddCommGroup X] [Module R X] (j : Fin d) :
    Module.End R (Copies X d) :=
  LinearMap.pi fun s => mask R (s j) • LinearMap.proj s

theorem P_apply (i : Fin d) (x : Copies X d) (s : Index d) :
    P R X i x s = mask R (s i) • x s := rfl

def contract (R X : Type*) [CommRing R] [AddCommGroup X] [Module R X] (j : Fin d) :
    Module.End R (Copies X d) :=
  (J R X j).comp (P R X j)

theorem contract_apply (j : Fin d) (x : Copies X d) :
    contract R X j x = J R X j (P R X j x) := rfl

theorem P_J (i j : Fin d) (h : i ≠ j) (x : Copies X d) :
    P R X j (J R X i x) = J R X i (P R X j x) := by
  funext s
  simp [P_apply, J_apply, toggle, Ne.symm h, smul_smul, mul_comm]

theorem J_contract (i j : Fin d) (x : Copies X d) :
    J R X i (contract R X j x) + contract R X j (J R X i x) =
      if i = j then x else 0 := by
  simp only [contract_apply]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, J_sq]
    funext s
    cases e : s i <;> simp [P_apply, J_apply, before_toggle, e, mask, smul_smul, before_sq]
  · rw [ite_eq_right h, P_J _ _ h, J_anti i j h, neg_add_cancel]

theorem contract_P (i j : Fin d) (x : Copies X d) :
    contract R X i (P R X j x) - P R X j (contract R X i x) =
      if i = j then contract R X j x else 0 := by
  by_cases h : i = j
  · subst j
    funext s
    cases e : s i <;> simp [contract_apply, J_apply, P_apply, mask, e]
  · rw [ite_eq_right h, contract_apply, contract_apply, P_J i j h]
    have hcomm : P R X i (P R X j x) = P R X j (P R X i x) := by
      funext s
      rw [P_apply, P_apply, P_apply, P_apply, smul_comm]
    rw [hcomm, sub_self]

def down (R X : Type*) [CommRing R] [AddCommGroup X] [Module R X] (d : ℕ) :
    Module.End R (Copies X d) := ∑ i, contract R X i

theorem down_P (j : Fin d) (x : Copies X d) :
    down R X d (P R X j x) - P R X j (down R X d x) = contract R X j x := by
  simp only [down, LinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib, contract_P]
  simp

theorem lift_contract (A : X →ₗ[R] Y) (i : Fin d) (x : Copies X d) :
    lift d A (contract R X i x) = contract R Y i (lift d A x) := by
  funext s
  change A (contract R X i x s) = _
  rw [contract_apply, contract_apply, J_apply, J_apply, P_apply, P_apply, map_smul, map_smul]
  rfl

theorem extract_one (A : Fin d → X →ₗ[R] Y) (j : Fin d) (x : Copies X d) :
    U A (contract R X j x) + contract R Y j (U A x) = lift d (A j) x := by
  simp only [U_apply, map_sum, ← lift_contract, ← Finset.sum_add_distrib, ← map_add, J_contract]
  simp [apply_ite (lift d _)]

theorem four_projections (A : Fin d → X →ₗ[R] Y) (j : Fin d) (x : Copies X d) :
    lift d (A j) x =
      U A (down R X d (P R X j x)) - U A (P R X j (down R X d x)) +
      (down R Y d (P R Y j (U A x)) - P R Y j (down R Y d (U A x))) := by
  rw [← map_sub, down_P, down_P, extract_one]

end CDComplexity.Clifford

import CDComplexity.Paths
import CDComplexity.Trilinear

/-!
# Clifford operators on a family of copies (Section 6)

The copy index is a binary word. The data in each copy may belong to
any module. This lets us apply the same identities to basis multiplication
maps as to the partial permutations of Lemma 6.1.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Clifford
open MachineProofs.LoopAlgebras
variable {d : ℕ} {R X Y : Type*} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

abbrev Copies (X : Type*) (d : ℕ) := Index d → X

def before (R : Type*) [CommRing R] (s : Index d) (j : Fin d) : R :=
  ∏ l ∈ Finset.Iio j, bitSign R (s l)

theorem before_sq (s : Index d) (j : Fin d) : before R s j * before R s j = 1 := by
  simp [before, ← Finset.prod_mul_distrib]

theorem before_toggle (s : Index d) (i j : Fin d) :
    before R (toggle s i) j = (if i < j then -1 else 1) * before R s j := by
  have h (k : Fin d) : bitSign R (toggle s i k) =
      (if k = i then -1 else 1) * bitSign R (s k) := by
    by_cases e : k = i <;> simp [toggle, e]
  simp only [before, h, Finset.prod_mul_distrib]
  simp

/-- The diagonal sign operator. -/
def Z (R X : Type*) [CommRing R] [AddCommGroup X] [Module R X] (j : Fin d) :
    Module.End R (Copies X d) :=
  LinearMap.pi fun s => bitSign R (s j) • LinearMap.proj s

/-- The signed shift on the j-th bit. -/
def J (R X : Type*) [CommRing R] [AddCommGroup X] [Module R X] (j : Fin d) :
    Module.End R (Copies X d) :=
  LinearMap.pi fun s => before R s j • LinearMap.proj (toggle s j)

theorem Z_apply (i : Fin d) (x : Copies X d) (s : Index d) :
    Z R X i x s = bitSign R (s i) • x s := rfl

theorem J_apply (i : Fin d) (x : Copies X d) (s : Index d) :
    J R X i x s = before R s i • x (toggle s i) := rfl

theorem J_sq (i : Fin d) (x : Copies X d) : J R X i (J R X i x) = x := by
  funext s
  simp [J_apply, before_toggle, smul_smul, before_sq]

theorem J_anti (i j : Fin d) (h : i ≠ j) (x : Copies X d) :
    J R X i (J R X j x) = -J R X j (J R X i x) := by
  funext s
  simp only [J_apply, Pi.neg_apply, smul_smul, before_toggle, toggle_comm s i j]
  rcases h.lt_or_gt with h' | h'
  · simp [h', h'.not_gt, mul_comm]
  · simp [h', h'.not_gt, mul_comm]

theorem anticommutator (i j : Fin d) (x : Copies X d) :
    J R X i (J R X j x) + J R X j (J R X i x) = if i = j then (2:R) • x else 0 := by
  by_cases h : i = j
  · subst i; simp [J_sq, two_smul R]
  · rw [J_anti i j h, neg_add_cancel, ite_eq_right h]

theorem JZ (i j : Fin d) (x : Copies X d) :
    J R X i (Z R X j x) = if i = j then -(Z R X j (J R X i x)) else Z R X j (J R X i x) := by
  by_cases h : i = j
  · subst i
    funext s
    simp [J_apply, Z_apply, smul_smul, mul_comm]
  · funext s
    simp [h, J_apply, Z_apply, toggle, Ne.symm h, smul_smul, mul_comm]

def Q (half : R) (X : Type*) [AddCommGroup X] [Module R X] (d : ℕ) : Module.End R (Copies X d) :=
  half • ∑ i : Fin d, (J R X i).comp (Z R X i)

theorem Q_apply (half : R) (x : Copies X d) :
    Q half X d x = half • ∑ i, J R X i (Z R X i x) := by
  simp [Q, LinearMap.sum_apply]

theorem Z_sq (i : Fin d) (x : Copies X d) : Z R X i (Z R X i x) = x := by
  funext s
  simp only [Z_apply, smul_smul, bitSign_sq, one_smul]

theorem Z_comm (i j : Fin d) (x : Copies X d) :
    Z R X i (Z R X j x) = Z R X j (Z R X i x) := by
  funext s
  simp only [Z_apply, smul_smul, mul_comm]

/-- [Q,Zⱼ] = Jⱼ. -/
theorem commutator (half : R) (hh : half*2 = 1) (j : Fin d) (x : Copies X d) :
    Q half X d (Z R X j x) - Z R X j (Q half X d x) = J R X j x := by
  simp only [Q_apply, map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [Fintype.sum_eq_single j]
  · have h : Z R X j (J R X j (Z R X j x)) = -J R X j x := by
      have h' := JZ (R := R) j j (Z R X j x)
      rw [ite_eq_left rfl, Z_sq] at h'
      exact neg_eq_iff_eq_neg.mp h'.symm
    rw [h, Z_sq, sub_neg_eq_add, ← two_smul R, smul_smul, hh, one_smul]
  · intro i hij
    rw [Z_comm i j, JZ i j, ite_eq_right hij, sub_self]

/-- A fixed map on the data, independently in each copy. -/
def lift (d : ℕ) (A : X →ₗ[R] Y) : Copies X d →ₗ[R] Copies Y d :=
  LinearMap.pi fun s => A.comp (LinearMap.proj s)

theorem lift_J (A : X →ₗ[R] Y) (i : Fin d) (x : Copies X d) :
    lift d A (J R X i x) = J R Y i (lift d A x) := by
  funext s
  change A (J R X i x s) = before R s i • A (x (toggle s i))
  rw [J_apply, map_smul]

def U (A : Fin d → X →ₗ[R] Y) : Copies X d →ₗ[R] Copies Y d :=
  ∑ i, (lift d (A i)).comp (J R X i)

theorem U_apply (A : Fin d → X →ₗ[R] Y) (x : Copies X d) :
    U A x = ∑ i, lift d (A i) (J R X i x) := by
  simp [U, LinearMap.sum_apply]

theorem extract (A : Fin d → X →ₗ[R] Y) (j : Fin d) (x : Copies X d) :
    U A (J R X j x) + J R Y j (U A x) = (2:R) • lift d (A j) x := by
  simp only [U_apply, map_sum, ← lift_J, ← Finset.sum_add_distrib, ← map_add, anticommutator]
  simp [apply_ite (lift d _), map_smul]

/-- Equation (6.3). The only j-dependent operation on the right is Zⱼ. -/
theorem four_terms (half : R) (hh : half*2 = 1) (A : Fin d → X →ₗ[R] Y)
    (j : Fin d) (x : Copies X d) :
    lift d (A j) x = half •
      (U A (Q half X d (Z R X j x)) - U A (Z R X j (Q half X d x)) +
      (Q half Y d (Z R Y j (U A x)) - Z R Y j (Q half Y d (U A x)))) := by
  rw [← map_sub, commutator half hh, commutator half hh, extract, smul_smul, hh, one_smul]

end CDComplexity.Clifford

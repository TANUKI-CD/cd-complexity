import CDComplexity.Ranks
import CDComplexity.Descent
import CDComplexity.WalshCircuit

/-!
# Costs of the pieces of the two rank reductions

The scalar terms and the diagonal correction are paid for directly over
the ground ring. Only the alternating remainder and the corrected mirror
pairings are transferred through an extension.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.CayleyDickson
open MachineProofs.LoopAlgebras MachineProofs.LoopAlgebras.Proofs

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def hadamardL (n : ℕ) : Coordinates R n →ₗ[R] Coordinates R n where
  toFun := hadamard n
  map_add' := hadamard_add n
  map_smul' := hadamard_smul n

def psiL (ι : R) (n : ℕ) : Coordinates R n →ₗ[R] Coordinates R n :=
  (hadamardL n).comp (LinearMap.pi fun p => phase (-ι) p • LinearMap.proj p)

def unpsiL (ι half : R) (n : ℕ) : Coordinates R n →ₗ[R] Coordinates R n :=
  (LinearMap.pi fun p => phase ι p • (half^n • LinearMap.proj p)).comp (hadamardL n)

def tagL (ι half : R) (t : Index 2) (n : ℕ) :
    Coordinates R n →ₗ[R] Coordinates R (n+2) :=
  (unpsiL ι half (n+2)).comp
    ({ toFun := atTag t
       map_add' := by intros; funext i; simp [atTag]; split <;> simp
       map_smul' := by intros; funext i; simp [atTag, mul_ite] } : Coordinates R n →ₗ[R] Coordinates R (n+2))

def deltaL (p : Node n) : Coordinates R n →ₗ[R] R where
  toFun := delta p
  map_add' x y := by simp only [← form_wave, form_add]
  map_smul' c x := by simp only [← form_wave, form_scale, RingHom.id_apply, smul_eq_mul]

def haarL (n : ℕ) : Coordinates R n →ₗ[R] (Node n → R) :=
  LinearMap.pi (fun p => (2 : R)^p.depth • deltaL p)

/-- Each coordinate comes with its own scalar product in the first term. -/
theorem rank_real_form (R : Type*) [CommRing R] (n : ℕ) :
    TriRankLE (fun x y z : Coordinates R n => realPart x * form y z) (2^n) := by
  rw [← show Fintype.card (Index n) = 2^n by simp [Index]]
  apply TriRankLE.of_sum (fun _ : Index n => LinearMap.proj (fun _ => false))
    (fun i => LinearMap.proj i) (fun i => LinearMap.proj i)
  intro x y z
  simp only [form_sum, Finset.mul_sum, mul_assoc]
  rfl

theorem rank_scalarTerms (R : Type*) [CommRing R] (n : ℕ) :
    TriRankLE (scalarTerms (R := R) (n := n)) (3*2^n) := by
  have h := rank_real_form R n
  rw [show 3 * 2^n = 2^n + 2^n + 2^n by omega]
  exact (h.add h.swap).sub h.rotate

theorem tree_as_omega (x y z : Coordinates R n) :
    treeSum x y z = omegaForm (haarWeight z) x y + omegaForm (haarWeight x) y z +
      omegaForm (haarWeight y) z x := by
  simp only [treeSum, omegaForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [theta, omega_skew p z x]
  unfold haarWeight
  ring

theorem rank_tree (R : Type*) [CommRing R] (n : ℕ) :
    TriRankLE (treeSum (R := R) (n := n)) (3 * omegaRank R n) := by
  have h := (omegaRank_tri (R := R) (n := n)).mp le_rfl
  have h' := h.comp (haarL n) LinearMap.id LinearMap.id
  rw [show 3 * omegaRank R n = omegaRank R n + omegaRank R n + omegaRank R n by omega]
  refine ((h'.rotate.add h').add h'.rotate.rotate).congr ?_
  intro x y z
  rw [tree_as_omega]
  rfl

theorem rank_remainder_split (ι half : R) (hi : ι^2 = -1) (hh : half * 2 = 1) (n : ℕ) :
    TriRankLE (remainderForm (R := R) (n := n)) (3 * omegaRank R n) := by
  have h4 : (half^2) * 4 = 1 := by
    rw [show (4:R) = 2^2 by norm_num, ← mul_pow, hh, one_pow]
  refine (((rank_tree R n).comp (psiL ι n) (psiL ι n) (psiL ι n)).scale
    (-((half^2)^n))).congr ?_
  intro x y z
  change -((half^2)^n) * treeSum (psi ι x) (psi ι y) (psi ι z) = _
  rw [neg_mul, ← mul_neg, ← tree_identity ι hi, ← mul_assoc, ← mul_pow, h4,
    one_pow, one_mul]

theorem map_remainder (φ : R →+* S) (x y z : Coordinates R n) :
    φ (remainderForm x y z) = remainderForm (φ ∘ x) (φ ∘ y) (φ ∘ z) := by
  simp [remainderForm, triple, scalarTerms, form_sum, map_product, map_sum, MachineProofs.CayleyDickson.realPart]

theorem map_delta (φ : R →+* S) (p : Node n) (x : Coordinates R n) :
    φ (delta p x) = delta p (φ ∘ x) := by
  induction p with
  | root => simp [delta, total, left, right, map_sum]
  | down _ _ ih => exact ih _

def diagonalForm (x y : Coordinates R n) (w : Node n → R) : R :=
  ∑ p, w p * delta p (x*y)

def correctedForm (x y : Coordinates R n) (w : Node n → R) : R :=
  omegaForm w x y + diagonalForm x y w

theorem map_corrected (φ : R →+* S) (x y : Coordinates R n) (w : Node n → R) :
    φ (correctedForm x y w) = correctedForm (φ ∘ x) (φ ∘ y) (φ ∘ w) := by
  have h : φ ∘ (x*y) = (φ ∘ x) * (φ ∘ y) := by funext i; simp
  simp only [correctedForm, omegaForm, diagonalForm, map_add, map_sum, map_mul, map_delta,
    h, map_omega, Function.comp_apply]

theorem rank_diagonal (R : Type*) [CommRing R] (n : ℕ) :
    TriRankLE (diagonalForm (R := R) (n := n)) (2^n) := by
  rw [← show Fintype.card (Index n) = 2^n by simp [Index]]
  apply TriRankLE.of_sum (fun i : Index n => LinearMap.proj i) (fun i => LinearMap.proj i)
    (fun i => row (fun p : Node n => wave p i))
  intro x y w
  simp only [diagonalForm, ← form_wave, form_sum, row_apply, Pi.mul_apply, Finset.mul_sum,
    LinearMap.proj_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_left_comm]

/-- The last argument runs over all Haar test vectors at once. -/
def testL (ι half : R) (n : ℕ) : (Node n → R) →ₗ[R] Coordinates R (n+2) :=
  LinearMap.pi fun i => row (fun p : Node n => taggedInput ι half t1 (wave p) i)

theorem rank_corrected_split (ι half : R) (hi : ι^2 = -1) (hh : half * 2 = 1) (n : ℕ) :
    TriRankLE (correctedForm (R := R) (n := n)) (cdRank R (n+2)) := by
  have h := (cdRank_tri (R := R) (n := n+2)).mp le_rfl
  refine ((h.comp (tagL ι half t0 n) (tagL ι half t3 n) (testL ι half n)).scale
    (-(half^n) * 4^(n+2))).congr ?_
  intro x y w
  change -(half^n) * 4^(n+2) * triple (taggedInput ι half t0 x) (taggedInput ι half t3 y)
    (testL ι half n w) = _
  simp only [triple, form_sum, testL, LinearMap.pi_apply, row_apply, Finset.mul_sum,
    correctedForm, omegaForm, diagonalForm, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have he := tagged_wave ι half hi hh x y p
  rw [triple, form_sum] at he
  simp only [← mul_assoc, ← Finset.sum_mul]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc (4^(n+2)), he, ← mul_assoc, ← mul_assoc, neg_mul_neg, ← mul_pow, hh, one_pow]
  ring

end CDComplexity

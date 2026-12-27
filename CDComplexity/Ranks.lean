import CDComplexity.Trilinear
import CDComplexity.Recovery
import proofs.«2609.11588».TensorRank

/-!
# The multiplication and mirror tensors in the two rank conventions

The output index of the mirror tensor ranges over internal nodes.
A change of the coefficient ring uses the same enumeration on both sides.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.CayleyDickson MachineProofs.CayleyDickson.Proofs
open MachineProofs.LoopAlgebras MachineProofs.Arithmetic OpenTanuki
variable {n r : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def cdRank (R : Type*) [CommRing R] (n : ℕ) := tensorRank (Tensor.cayleyDickson R n)

theorem cdRank_iff :
    cdRank R n ≤ r ↔ HasBilinearRankAtMost (R := R) (product (R := R) n) r :=
  tensorRank_iff_bilinear _ (enumWord n) (enumWord n) (enumWord n) _ cdTensor_eval

theorem cdRank_eq (R : Type*) [CommRing R] (n : ℕ) :
    cdRank R n = bilinearTensorRank (multiplicationTensor (fun _ => (-1 : R)) n) := by
  apply le_antisymm
  · exact cdRank_iff.mpr ((multiplication_tensor_rank_iff _ _ _).mp le_rfl)
  · exact (multiplication_tensor_rank_iff _ _ _).mpr (cdRank_iff.mp le_rfl)

theorem cdRank_tri :
    cdRank R n ≤ r ↔ TriRankLE (triple (R := R) (n := n)) r := by
  rw [cdRank_iff, ← triRank_iff_bilinear]
  unfold triple
  simp only [row_apply, form_sum]

theorem cdRank_map (φ : R →+* S) (n : ℕ) : cdRank S n ≤ cdRank R n := by
  have h := tensorRank_map_le φ (Tensor.cayleyDickson R n)
  simpa only [cdRank, Tensor.cayleyDickson, apply_ite φ, map_intCast, _root_.map_zero] using! h

def omegaMap (x y : Coordinates R n) (p : Node n) : R := omegaAt p x y

theorem omega_add (p : Node n) (x y z : Coordinates R n) :
    omegaAt p (x+y) z = omegaAt p x z + omegaAt p y z := by
  induction p with
  | root =>
    simp only [omegaAt, mirror, left, right, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  | down b p ih => exact ih _ _ _

theorem omega_scale (p : Node n) (c : R) (x y : Coordinates R n) :
    omegaAt p (c • x) y = c * omegaAt p x y := by
  induction p with
  | root =>
    simp only [omegaAt, mirror, left, right, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.mul_sum, mul_assoc]
  | down b p ih => exact ih _ _

def omegaLeft (y : Coordinates R n) (p : Node n) : Coordinates R n →ₗ[R] R where
  toFun x := omegaAt p x y
  map_add' x z := omega_add p x z y
  map_smul' c x := omega_scale p c x y

def enumNode (n : ℕ) : Node n ≃ Fin (2^n-1) := Fintype.equivFinOfCardEq (Node.card n)

def omegaTensor (R : Type*) [CommRing R] (n : ℕ) : Tensor (2^n) (2^n) (2^n-1) R :=
  fun i j o => omegaAt ((enumNode n).symm o) (Pi.single ((enumWord n).symm i) 1)
    (Pi.single ((enumWord n).symm j) 1)

theorem omegaTensor_eval (x y : Vec (2^n) R) (p : Node n) :
    (omegaTensor R n).eval x y (enumNode n p) = omegaMap (x ∘ enumWord n) (y ∘ enumWord n) p :=
  eval_coordinates _ _ _ _ omegaMap omegaLeft (fun x q => -omegaLeft x q)
    (by intros; rfl) (fun x y q => (omega_skew q x y).symm)
    (by simp [omegaTensor, omegaMap]) x y p

def omegaRank (R : Type*) [CommRing R] (n : ℕ) := tensorRank (omegaTensor R n)

theorem omegaRank_iff :
    omegaRank R n ≤ r ↔ HasBilinearRankAtMost (R := R) (omegaMap (R := R) (n := n)) r :=
  tensorRank_iff_bilinear _ (enumWord n) (enumWord n) (enumNode n) _ omegaTensor_eval

theorem omegaRank_tri :
    omegaRank R n ≤ r ↔ TriRankLE (omegaForm (R := R) (n := n)) r := by
  rw [omegaRank_iff, ← triRank_iff_bilinear]
  have h (x y : Coordinates R n) (w : Node n → R) :
      row (omegaMap x y) w = omegaForm w x y := by
    simp only [row_apply, omegaMap, omegaForm, mul_comm]
  simp only [h]
  exact ⟨fun h => h.rotate.rotate, fun h => h.rotate⟩

theorem map_omega (φ : R →+* S) (p : Node n) (x y : Coordinates R n) :
    φ (omegaAt p x y) = omegaAt p (φ ∘ x) (φ ∘ y) := by
  induction p with
  | root => simp [omegaAt, mirror, left, right, map_sum]
  | down _ _ ih => exact ih _ _

theorem map_single {I : Type*} [DecidableEq I] (φ : R →+* S) (i : I) :
    φ ∘ Pi.single i 1 = Pi.single i 1 := by
  funext j
  simp [Pi.single_apply]

theorem omegaRank_map (φ : R →+* S) (n : ℕ) : omegaRank S n ≤ omegaRank R n := by
  simpa only [omegaRank, omegaTensor, map_omega, map_single] using!
    tensorRank_map_le φ (omegaTensor R n)

end CDComplexity

import CDComplexity.Halving
import CDComplexity.Mirror
import proofs.LoopAlgebras.Hadamard

/-!
# The phase-weighted Walsh transform

We use the existing butterfly transform. Its input diagonal multiplies
by one copy of -ι for each set bit. The proof of the mirror pairing law
uses the two child blocks and does not use a Hermitian inner product.
-/

set_option autoImplicit false
namespace CDComplexity

open MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
open MachineProofs.CayleyDickson.Proofs MachineProofs.LoopAlgebras.Proofs

variable {n : ℕ} {R : Type*} [CommRing R]

def phase (z : R) (p : Index n) : R := ∏ i, if p i then z else 1

@[simp] theorem phase_cons (z : R) (b : Bool) (p : Index n) :
    phase z (Fin.cons b p) = (if b then z else 1) * phase z p := by
  simp [phase, Fin.prod_univ_succ]

theorem phase_cancel (ι : R) (hi : ι^2 = -1) (p : Index n) :
    phase (-ι) p * phase ι p = 1 := by
  unfold phase
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split <;> simp [← sq, hi]

/-- Equation (2.10), with the Hadamard matrix evaluated by butterflies. -/
def psi (ι : R) (x : Coordinates R n) : Coordinates R n :=
  hadamard n fun p => phase (-ι) p * x p

def unpsi (ι half : R) (x : Coordinates R n) : Coordinates R n :=
  fun p => phase ι p * (half^n * hadamard n x p)

theorem psi_unpsi (ι half : R) (hi : ι^2 = -1) (hh : half * 2 = 1) (x : Coordinates R n) :
    psi ι (unpsi ι half x) = x := by
  have h : (fun p => phase (-ι) p * unpsi ι half x p) = (half^n) • hadamard n x := by
    funext p
    rw [unpsi, ← mul_assoc, phase_cancel ι hi, one_mul]
    rfl
  rw [psi, h, hadamard_smul, hadamard_square, ← mul_smul, ← mul_pow, hh, one_pow, one_smul]

theorem unpsi_psi (ι half : R) (hi : ι^2 = -1) (hh : half * 2 = 1) (x : Coordinates R n) :
    unpsi ι half (psi ι x) = x := by
  funext p
  rw [unpsi, psi, hadamard_square, Pi.smul_apply, smul_eq_mul, ← mul_assoc (half^n),
    ← mul_pow, hh, one_pow, one_mul, ← mul_assoc, mul_comm (phase ι p), phase_cancel ι hi, one_mul]

theorem psi_pair (ι : R) (x : Coordinates R (n+1)) :
    psi ι x = pair (psi ι (child (-ι) x)) (psi ι (child ι x)) := by
  unfold psi
  rw [hadamard]
  congr 2 <;> funext p <;> simp [left, right, child] <;> ring

@[simp] theorem psi_left (ι : R) (x : Coordinates R (n+1)) :
    left (psi ι x) = psi ι (child (-ι) x) := by rw [psi_pair, left_pair]

@[simp] theorem psi_right (ι : R) (x : Coordinates R (n+1)) :
    right (psi ι x) = psi ι (child ι x) := by rw [psi_pair, right_pair]

@[simp] theorem psi_zero_depth (ι : R) (x : Coordinates R 0) : psi ι x = x := by
  simp [psi, hadamard, phase]

/-- The block at a prefix given by a list of leading digits. -/
def block : (l : List Bool) → Coordinates R (n + l.length) → Coordinates R n
  | [], x => x
  | b::l, x => block l (part b x)

def descendant (ι : R) : (l : List Bool) → Coordinates R (n + l.length) → Coordinates R n
  | [], x => x
  | b::l, x => descendant ι l (child (if b then ι else -ι) x)

/-- Lemma 4.2(2), including empty and full prefixes. -/
theorem block_psi (ι : R) (l : List Bool) (x : Coordinates R (n + l.length)) :
    block l (psi ι x) = psi ι (descendant ι l x) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [block, descendant]
    cases b
    · change block l (left (psi ι x)) = _
      rw [psi_left, ih]; rfl
    · change block l (right (psi ι x)) = _
      rw [psi_right, ih]; rfl

/-- The sum of the transformed entries reads only the scalar coordinate. -/
theorem total_psi (ι : R) (x : Coordinates R n) :
    total (psi ι x) = 2^n * realPart x := by
  induction n with
  | zero =>
    rw [psi_zero_depth, total_zero_depth, pow_zero, one_mul]
    exact congrArg x (Subsingleton.elim _ _)
  | succ n ih =>
    rw [total_split, psi_left, psi_right, ih, ih, real_child, real_child,
      real_part_left, pow_succ]
    ring

/-- Lemma 4.2(1), the bilinear mirror pairing law. -/
theorem mirror_psi (ι : R) (hi : ι^2 = -1) (x y : Coordinates R n) :
    mirror (psi ι x) (psi ι y) = 2^n * form x y := by
  induction n with
  | zero => simp [form, pairing]
  | succ n ih =>
    rw [mirror_split, psi_left, psi_right, psi_right, psi_left, ih, ih,
      form_children, form_children, form_doubled x y, pow_succ]
    ring_nf
    rw [hi]
    ring

theorem delta_psi (ι : R) (x : Coordinates R (n+1)) :
    delta .root (psi ι x) = -2 * ι * 2^n * realPart (right x) := by
  rw [delta, psi_left, psi_right, total_psi, total_psi, real_child, real_child]
  ring

theorem omegaAt_psi (ι : R) (hi : ι^2 = -1) (x y : Coordinates R (n+1)) :
    omegaAt .root (psi ι x) (psi ι y) =
      2 * ι * 2^n * (form (left x) (right y) - form (right x) (left y)) := by
  rw [omegaAt, psi_left, psi_right, psi_right, psi_left, mirror_psi ι hi, mirror_psi ι hi,
    form_children, form_children]
  ring

end CDComplexity

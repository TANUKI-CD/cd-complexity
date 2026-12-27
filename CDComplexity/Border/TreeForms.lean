import CDComplexity.Border.Edges
import CDComplexity.Recovery

/-!
# Tree forms of Lemma 8.1

We index g by the raw word before the Gray permutation. In these indices
the dagger involution is full complementation. The pairing formula is
proved on the full space by retaining the scalar coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Border
open MachineProofs.CayleyDickson MachineProofs.CayleyDickson.Proofs

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def step (ι : R) (b : Bool) (x : Coordinates R (n+1)) : Coordinates R n :=
  child (if b then ι else -ι) x

def g (ι : R) : {n : ℕ} → Node n → Coordinates R n → R
  | _, .root, x => realPart (right x)
  | _, .down b p, x => g ι p (step ι b x)

theorem g_add (ι : R) (p : Node n) (x y : Coordinates R n) : g ι p (x+y) = g ι p x + g ι p y := by
  induction p with
  | root => rfl
  | down b p ih =>
    have h : step ι b (x+y) = step ι b x + step ι b y := by
      simp only [step, child, left_add, right_add, smul_add]
      abel
    rw [g, h, ih, g, g]

theorem g_scale (ι : R) (p : Node n) (c : R) (x : Coordinates R n) :
    g ι p (c • x) = c * g ι p x := by
  induction p with
  | root => rfl
  | down b p ih =>
    have h : step ι b (c • x) = c • step ι b x := by
      simp only [step, child, left_smul, right_smul, smul_add, smul_comm c]
    rw [g, h, ih, g]

def gL (ι : R) (p : Node n) : Coordinates R n →ₗ[R] R where
  toFun := g ι p
  map_add' := g_add ι p
  map_smul' c x := g_scale ι p c x

@[simp] theorem g_scalar (ι : R) (p : Node n) (a : R) : g ι p (scalar n a) = 0 := by
  induction p with
  | root => simp [g, scalar, MachineProofs.CayleyDickson.realPart]
  | down b p ih => simp [g, step, child, scalar, ih]

theorem g_imaginary (ι : R) (p : Node n) (x : Coordinates R n) :
    g ι p (imaginaryPart x) = g ι p x := by
  change gL ι p (x - scalar n (realPart x)) = _
  rw [map_sub]
  simp [gL]

theorem delta_g (ι : R) (p : Node n) (x : Coordinates R n) :
    delta p (psi ι x) = -ι * 2^(n - p.depth) * g ι p x := by
  induction p with
  | root => rw [delta_psi]; simp only [Node.depth, Nat.sub_zero, g, pow_succ]; ring
  | down b p ih =>
    cases b <;> simp [delta, part_false, part_true, g, step, Node.depth, ih]

theorem map_step (φ : R →+* S) (ι : R) (b : Bool) (x : Coordinates R (n+1)) :
    φ ∘ step ι b x = step (φ ι) b (φ ∘ x) := by
  funext i
  cases b <;> simp [step, child, left, right]

theorem map_g (φ : R →+* S) (ι : R) (p : Node n) (x : Coordinates R n) :
    φ (g ι p x) = g (φ ι) p (φ ∘ x) := by
  induction p with
  | root => rfl
  | down b p ih => rw [g, ih, map_step, g]

theorem neg_g (ι : R) (p : Node n) (x : Coordinates R n) :
    g (-ι) p x = g ι p.opp x := by
  induction p with
  | root => rfl
  | down b p ih => cases b <;> simp [g, Node.opp, step, ih]

theorem conjugate_g (φ : R →+* S) (ι : R) (j : S) (hj : φ ι = -j)
    (p : Node n) (x : Coordinates R n) :
    φ (g ι p x) = g j p.opp (φ ∘ x) := by rw [map_g, hj, neg_g]

def pairTree (ι half : R) (x y : Coordinates R n) : R :=
  ∑ p : Node n, half^p.depth * g ι p x * g ι p.opp y

theorem pairTree_step (ι half : R) (x y : Coordinates R (n+1)) :
    pairTree ι half x y = realPart (right x) * realPart (right y) + half *
      (pairTree ι half (child (-ι) x) (child ι y) +
       pairTree ι half (child ι x) (child (-ι) y)) := by
  unfold pairTree
  rw [Node.sum]
  simp only [Node.depth, pow_zero, one_mul, Node.opp, g, step, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, pow_succ', mul_assoc, mul_add, Finset.mul_sum]

theorem pair_tree (ι half : R) (hi : ι^2 = -1) (hh : half*2 = 1) (x y : Coordinates R n) :
    pairTree ι half x y = form x y - realPart x * realPart y := by
  induction n with
  | zero =>
    simp only [pairTree, Finset.univ_eq_empty, Finset.sum_empty, form, pairing,
      MachineProofs.CayleyDickson.realPart, Subsingleton.elim (fun _ : Fin 0 => false) Fin.elim0,
      sub_self]
  | succ n ih =>
    rw [pairTree_step, ih, ih, form_doubled x y]
    simp only [form_children, real_child, real_part_left]
    ring_nf
    rw [hi]
    linear_combination
      (form (left x) (left y) + form (right x) (right y) - realPart x * realPart y -
        realPart (right x) * realPart (right y)) * hh

end CDComplexity.Border

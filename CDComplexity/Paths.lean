import CDComplexity.Gray

/-!
# Sum the mirror pairings along root-to-leaf paths

A prefix of length i, zero-indexed, is an internal node. At this node
the partner of a leaf is obtained by complementing the suffix from i.
-/

set_option autoImplicit false
namespace CDComplexity
open MachineProofs.LoopAlgebras MachineProofs.LoopAlgebras.Proofs
open MachineProofs.CayleyDickson

variable {n L m : ℕ} {R : Type*} [CommRing R]

def pathNode : {n : ℕ} → Index n → Fin n → Node n
  | 0, _, i => Fin.elim0 i
  | n+1, x, i => Fin.cases .root
      (fun j : Fin n => .down (x 0) (pathNode (Fin.tail x) j)) i

@[simp] theorem path_zero (x : Index (n+1)) : pathNode x 0 = .root := by simp [pathNode]

@[simp] theorem path_succ (b : Bool) (x : Index n) (i : Fin n) :
    pathNode (Fin.cons b x) i.succ = .down b (pathNode x i) := by simp [pathNode]

@[simp] theorem path_depth (x : Index n) (i : Fin n) : (pathNode x i).depth = i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases <;> simp [pathNode, Node.depth, ih]

/-- Extend a node of the top tree by enlarging the height below it. -/
def raiseNode (m : ℕ) : {L : ℕ} → Node L → Node (m+L)
  | _, .root => .root
  | _, .down b p => .down b (raiseNode m p)

/-- Attach a node of a lower tree at the end of a given prefix. -/
def under : {L : ℕ} → Index L → Node m → Node (m+L)
  | 0, _, p => p
  | _+1, x, p => .down (x 0) (under (Fin.tail x) p)

theorem path_front (x : Index L) (y : Index m) (i : Fin L) :
    pathNode (joinWord x y) (front m i) = raiseNode m (pathNode x i) := by
  induction L with
  | zero => exact Fin.elim0 i
  | succ L ih =>
    obtain ⟨b,x,rfl⟩ : ∃ b q, x = Fin.cons b q := ⟨_,_,(Fin.cons_self_tail x).symm⟩
    cases i using Fin.cases <;> simp [raiseNode, ih]

theorem path_back (x : Index L) (y : Index m) (j : Fin m) :
    pathNode (joinWord x y) (back L j) = under x (pathNode y j) := by
  induction L with
  | zero => rfl
  | succ L ih => rw [joinWord, back, path_succ, ih, under]

def bitSign (R : Type*) [CommRing R] (b : Bool) : R := if b then -1 else 1

@[simp] theorem bitSign_sq (b : Bool) : bitSign R b * bitSign R b = 1 := by
  cases b <;> simp [bitSign]

@[simp] theorem bitSign_not (b : Bool) : bitSign R (!b) = -bitSign R b := by
  cases b <;> simp [bitSign]

theorem bitSign_xor (a b : Bool) : bitSign R (a ^^ b) = bitSign R a * bitSign R b := by
  cases a <;> cases b <;> simp [bitSign]

/-- Contributions of one leaf and the ancestors on its path. -/
def pathTerm (z : Node n → R) (a b : Coordinates R n) (u : Index n) (i : Fin n) :=
  bitSign R (u i) * z (pathNode u i) * a u * b (suffixFlip u i)

theorem omega_split (z : Node (n+1) → R) (a b : Coordinates R (n+1)) :
    omegaForm z a b = z .root * omegaAt .root a b +
      (omegaForm (z ∘ Node.down false) (left a) (left b) +
       omegaForm (z ∘ Node.down true) (right a) (right b)) := by
  unfold omegaForm
  rw [Node.sum]
  simp only [omegaAt, Function.comp_apply]
  rfl

theorem path_step (z : Node (n+1) → R) (a b : Coordinates R (n+1))
    (c : Bool) (u : Index n) :
    ∑ i, pathTerm z a b (Fin.cons c u) i =
      bitSign R c * z .root * part c a u * part (!c) b (flipWord u) +
      ∑ j, pathTerm (z ∘ Node.down c) (part c a) (part c b) u j := by
  rw [Fin.sum_univ_succ]
  simp only [pathTerm, Fin.cons_zero, path_zero, suffixFlip_zero, flip_cons, part,
    Fin.cons_succ, path_succ, suffixFlip_succ, Function.comp_apply]

/-- Each of the n levels contributes exactly one signed product per leaf. -/
theorem omega_paths (z : Node n → R) (a b : Coordinates R n) :
    omegaForm z a b = ∑ u, ∑ i, pathTerm z a b u i := by
  induction n with
  | zero => simp [omegaForm]
  | succ n ih =>
    rw [omega_split, bit_sum]
    simp only [path_step, Finset.sum_add_distrib, ← ih, bitSign, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, one_mul, neg_one_mul,
      omegaAt, mirror]
    have h (s : R) (x y : Coordinates R n) :
        ∑ u, s * x u * y (flipWord u) = s * ∑ u, x u * y (flipWord u) := by
      simp only [Finset.mul_sum, mul_assoc]
    rw [h, h]
    change z .root * ((∑ u, left a u * right b (flipWord u)) -
      ∑ u, right a u * left b (flipWord u)) + _ =
      z .root * (∑ u, left a u * right b (flipWord u)) +
        omegaForm (z ∘ Node.down false) (left a) (left b) +
        (-(z .root) * (∑ u, right a u * left b (flipWord u)) +
        omegaForm (z ∘ Node.down true) (right a) (right b))
    ring

end CDComplexity

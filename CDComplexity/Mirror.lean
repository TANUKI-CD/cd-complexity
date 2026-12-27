import CDComplexity.Coordinates
import Mathlib.Data.Fintype.Option

/-!
# Mirror pairings on the binary tree (Definition 4.1)

A node is a word of length strictly below the height of its tree.
Keeping the height in the type lets us split every sum into the root and
the two child trees without arithmetic casts. Leaves use the same coordinates
as the multiplication in the tower.
-/

set_option autoImplicit false
namespace CDComplexity

open MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
open MachineProofs.LoopAlgebras.Proofs

inductive Node : ℕ → Type
  | root {n : ℕ} : Node (n+1)
  | down {n : ℕ} (bit : Bool) (p : Node n) : Node (n+1)
  deriving DecidableEq

variable {n : ℕ} {R : Type*} [CommRing R]

namespace Node
instance : IsEmpty (Node 0) := ⟨fun p => nomatch p⟩

def split (n : ℕ) : Option (Bool × Node n) ≃ Node (n+1) where
  toFun
    | none => root
    | some (b,p) => down b p
  invFun
    | root => none
    | down b p => some (b,p)
  left_inv := by rintro (_|⟨_,_⟩) <;> rfl
  right_inv := by rintro (_|⟨_,_⟩) <;> rfl

instance finiteNodes : (n : ℕ) → Fintype (Node n)
  | 0 => Fintype.ofIsEmpty
  | n+1 =>
    let _ := finiteNodes n
    Fintype.ofEquiv _ (split n)

@[simp] theorem card_add_one (n : ℕ) : Fintype.card (Node n) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Fintype.card_congr (split n), Fintype.card_option, Fintype.card_prod,
      Fintype.card_bool, pow_succ]
    omega

theorem card (n : ℕ) : Fintype.card (Node n) = 2^n - 1 := by
  have h := card_add_one n
  omega

theorem sum {A : Type*} [AddCommMonoid A] (f : Node (n+1) → A) :
    ∑ p, f p = f root + ((∑ p, f (down false p)) + ∑ p, f (down true p)) := by
  rw [← Equiv.sum_comp (split n), Fintype.sum_option, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm (∑ p, f (split n (some (true,p)))) _]
  rfl

def depth : {n : ℕ} → Node n → ℕ
  | _, root => 0
  | _, down _ p => p.depth + 1

theorem depth_lt (p : Node n) : p.depth < n := by
  induction p with
  | root => exact Nat.zero_lt_succ _
  | down _ _ ih => exact Nat.succ_lt_succ ih

end Node

/-- Select the child with leading digit b. -/
def part (b : Bool) (x : Coordinates R (n+1)) : Coordinates R n := fun i => x (Fin.cons b i)

def flipWord (p : Index n) : Index n := fun i => !(p i)

@[simp] theorem flip_flip (p : Index n) : flipWord (flipWord p) = p := by
  funext i
  simp [flipWord]

@[simp] theorem flip_cons (b : Bool) (p : Index n) :
    flipWord (Fin.cons b p) = Fin.cons (!b) (flipWord p) := by
  funext i
  cases i using Fin.cases <;> simp [flipWord]

def total (x : Coordinates R n) : R := ∑ t, x t

/-- The pairing P with the second array in mirror order. -/
def mirror (x y : Coordinates R n) : R := ∑ t, x t * y (flipWord t)

theorem total_split (x : Coordinates R (n+1)) : total x = total (left x) + total (right x) :=
  bit_sum n x

theorem mirror_split (x y : Coordinates R (n+1)) :
    mirror x y = mirror (left x) (right y) + mirror (right x) (left y) := by
  unfold mirror
  rw [bit_sum]
  simp only [flip_cons]
  rfl

theorem mirror_symm (x y : Coordinates R n) : mirror x y = mirror y x := by
  let e : Index n ≃ Index n := ⟨flipWord, flipWord, flip_flip, flip_flip⟩
  unfold mirror
  rw [← Equiv.sum_comp e]
  simp [e, mul_comm]

@[simp] theorem total_zero_depth (x : Coordinates R 0) : total x = x Fin.elim0 := by
  exact Fintype.sum_eq_single Fin.elim0 fun i h => (h (Subsingleton.elim _ _)).elim

@[simp] theorem mirror_zero_depth (x y : Coordinates R 0) :
    mirror x y = x Fin.elim0 * y Fin.elim0 := by
  unfold mirror
  rw [Fintype.sum_eq_single Fin.elim0 (fun i h => (h (Subsingleton.elim _ _)).elim),
    show flipWord (n := 0) Fin.elim0 = Fin.elim0 by exact Subsingleton.elim _ _]

/-- The Haar contrast Δ at a node. -/
def delta : {n : ℕ} → Node n → Coordinates R n → R
  | _, .root, x => total (left x) - total (right x)
  | _, .down b p, x => delta p (part b x)

/-- The signed dyadic mirror pairing ω at a node. -/
def omegaAt : {n : ℕ} → Node n → Coordinates R n → Coordinates R n → R
  | _, .root, x, y => mirror (left x) (right y) - mirror (right x) (left y)
  | _, .down b p, x, y => omegaAt p (part b x) (part b y)

def theta (p : Node n) (x y z : Coordinates R n) : R :=
  delta p z * omegaAt p x y - delta p y * omegaAt p x z + delta p x * omegaAt p y z

/-- The trilinear form Ω of all mirror pairings. -/
def omegaForm (w : Node n → R) (x y : Coordinates R n) : R := ∑ p, w p * omegaAt p x y

def treeSum (x y z : Coordinates R n) : R := ∑ p : Node n, 2^p.depth * theta p x y z

theorem theta_down (b : Bool) (p : Node n) (x y z : Coordinates R (n+1)) :
    theta (.down b p) x y z = theta p (part b x) (part b y) (part b z) := by
  simp only [theta, delta, omegaAt]

theorem treeSum_split (x y z : Coordinates R (n+1)) :
    treeSum x y z = theta .root x y z +
      2 * (treeSum (left x) (left y) (left z) + treeSum (right x) (right y) (right z)) := by
  unfold treeSum
  rw [Node.sum]
  simp only [Node.depth, pow_zero, one_mul, theta_down, pow_succ', mul_assoc, mul_add,
    Finset.mul_sum]
  rfl

theorem omega_skew (p : Node n) (x y : Coordinates R n) : omegaAt p x y = -omegaAt p y x := by
  induction p with
  | root =>
    rw [omegaAt, omegaAt, mirror_symm (left y), mirror_symm (right y), neg_sub]
  | down b p ih => exact ih (part b x) (part b y)

theorem omega_self (p : Node n) (x : Coordinates R n) : omegaAt p x x = 0 := by
  induction p with
  | root => rw [omegaAt, mirror_symm, sub_self]
  | down b p ih => exact ih (part b x)

/-- The equal-argument cases of Lemma 4.3. -/
theorem theta_alternating (p : Node n) (x y : Coordinates R n) :
    theta p x x y = 0 ∧ theta p x y x = 0 ∧ theta p y x x = 0 := by
  simp only [theta, omega_self, omega_skew p y x]
  constructor
  · ring
  constructor <;> ring

theorem theta_bottom (p : Node n) (hp : p.depth + 1 = n) (x y z : Coordinates R n) :
    theta p x y z = 0 := by
  induction p with
  | @root n =>
    have : n = 0 := by simp [Node.depth] at hp; omega
    subst n
    simp only [theta, delta, omegaAt, total_zero_depth, mirror_zero_depth]
    ring
  | down b p ih =>
    rw [theta_down]
    exact ih (Nat.succ.inj hp) _ _ _

/-- Omitting the bottom row gives the paper's sum through depth n-2,
including the empty sums for n = 0, 1. -/
theorem treeSum_trim (x y z : Coordinates R n) :
    treeSum x y z = ∑ p : Node n with p.depth + 1 < n, 2^p.depth * theta p x y z := by
  apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro p hp h
  have hd := p.depth_lt
  simp at h
  rw [theta_bottom p (by omega), mul_zero]

end CDComplexity

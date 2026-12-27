import CDComplexity.WalshHaar
import CDComplexity.Restriction

/-!
# The three tags of Proposition 4.8

The tag 00 carries the first input, 11 the second, and 01 the test
vector. The last two tree levels leave exactly a coordinatewise triple
product. No term from the scalar part of the product is dropped.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.CayleyDickson MachineProofs.CayleyDickson.Proofs
open MachineProofs.LoopAlgebras MachineProofs.LoopAlgebras.Proofs
variable {n : ℕ} {R : Type*} [CommRing R]

def atTag (t : Index 2) (x : Coordinates R n) : Coordinates R (n+2) :=
  fun w => if ((tagEquiv n).symm w).2 = t then x ((tagEquiv n).symm w).1 else 0

@[simp] theorem atTag_apply (s t : Index 2) (x : Coordinates R n) (p : Index n) :
    atTag t x (tag p s) = if s = t then x p else 0 := by simp [atTag]

@[simp] theorem atTag_left (t : Index 2) (x : Coordinates R (n+1)) :
    left (atTag t x) = atTag t (left x) := by
  funext w
  obtain ⟨⟨p,s⟩,rfl⟩ := (tagEquiv n).surjective w
  change atTag t x (Fin.cons false (tag p s)) = atTag t (left x) (tag p s)
  rw [← tag_cons, atTag_apply, atTag_apply]
  rfl

@[simp] theorem atTag_right (t : Index 2) (x : Coordinates R (n+1)) :
    right (atTag t x) = atTag t (right x) := by
  funext w
  obtain ⟨⟨p,s⟩,rfl⟩ := (tagEquiv n).surjective w
  change atTag t x (Fin.cons true (tag p s)) = atTag t (right x) (tag p s)
  rw [← tag_cons, atTag_apply, atTag_apply]
  rfl

theorem flip_tag (p : Index n) (t : Index 2) :
    flipWord (tag p t) = tag (flipWord p) (flipWord t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tag, flip_cons, ih, tag]; rfl

theorem total_tag (t : Index 2) (x : Coordinates R n) : total (atTag t x) = total x := by
  rw [total, ← Equiv.sum_comp (tagEquiv n), Fintype.sum_prod_type]
  simp [atTag, total]

theorem mirror_tag (s t : Index 2) (x y : Coordinates R n) :
    mirror (atTag s x) (atTag t y) = if flipWord s = t then mirror x y else 0 := by
  rw [mirror, ← Equiv.sum_comp (tagEquiv n), Fintype.sum_prod_type]
  change (∑ p : Index n, ∑ u : Index 2, atTag s x (tag p u) *
    atTag t y (flipWord (tag p u))) = _
  simp only [flip_tag, atTag_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  split <;> simp_all [mirror]

@[simp] theorem mirror_XY (x y : Coordinates R n) :
    mirror (atTag t0 x) (atTag t3 y) = mirror x y := by
  rw [mirror_tag, ite_eq_left (by decide)]

@[simp] theorem mirror_XZ (x y : Coordinates R n) :
    mirror (atTag t0 x) (atTag t1 y) = 0 := by rw [mirror_tag, ite_eq_right (by decide)]

@[simp] theorem mirror_YZ (x y : Coordinates R n) :
    mirror (atTag t3 x) (atTag t1 y) = 0 := by rw [mirror_tag, ite_eq_right (by decide)]

def haarWeight (z : Coordinates R n) (p : Node n) := 2^p.depth * delta p z

theorem weighted_split (x y z : Coordinates R (n+1)) :
    omegaForm (haarWeight z) x y =
      delta .root z * omegaAt .root x y +
      2 * (omegaForm (haarWeight (left z)) (left x) (left y) +
        omegaForm (haarWeight (right z)) (right x) (right y)) := by
  unfold omegaForm haarWeight
  rw [Node.sum]
  simp only [Node.depth, pow_zero, one_mul, delta, omegaAt, pow_succ', mul_assoc,
    mul_add, Finset.mul_sum]
  rfl

private theorem theta_tags_zero (x y z : Coordinates R 0) :
    theta .root (atTag t0 x) (atTag t3 y) (atTag t1 z) =
      x Fin.elim0 * y Fin.elim0 * z Fin.elim0 := by
  have h (t : Index 2) (v : Coordinates R 0) (w : Index 2) :
      atTag t v w = if w = t then v Fin.elim0 else 0 :=
    atTag_apply w t v Fin.elim0
  simp only [theta, delta, omegaAt, mirror_split, total_split, total_zero_depth, mirror_zero_depth,
    left, right, h]
  norm_num [t0,t1,t3, show ∀ a b : Index 2, a = b ↔ a 0 = b 0 ∧ a 1 = b 1 by
    intro a b; rw [funext_iff]; simp [Fin.forall_fin_succ]]
  ring

theorem treeSum_tags (x y z : Coordinates R n) :
    treeSum (atTag t0 x) (atTag t3 y) (atTag t1 z) =
      omegaForm (haarWeight z) x y + 2^n * form (x*y) z := by
  induction n with
  | zero =>
    rw [treeSum_split, theta_tags_zero]
    have h (a b c : Coordinates R 1) : treeSum a b c = 0 :=
      Finset.sum_eq_zero fun p _ => by
        have hlt := p.depth_lt
        rw [theta_bottom p (by omega), mul_zero]
    simp [h, omegaForm, form, pairing]
  | succ n ih =>
    rw [treeSum_split, weighted_split, form_doubled (x*y) z, pow_succ]
    simp only [atTag_left, atTag_right, ih]
    have hl : left (x*y) = left x * left y := rfl
    have hr : right (x*y) = right x * right y := rfl
    simp only [theta, delta, omegaAt, atTag_left, atTag_right, total_tag,
      mirror_XY, mirror_XZ, mirror_YZ, hl, hr]
    ring

def taggedInput (ι half : R) (t : Index 2) (x : Coordinates R n) :=
  unpsi ι half (atTag t x)

/-- Equation (4.13). -/
theorem tagged_identity (ι half : R) (hi : ι^2 = -1) (hh : half * 2 = 1)
    (a b z : Coordinates R n) :
    4^(n+2) * triple (taggedInput ι half t0 a) (taggedInput ι half t3 b)
      (taggedInput ι half t1 z) =
      -total z * mirror a b - omegaForm (haarWeight z) a b - 2^n * form (a*b) z := by
  rw [triple, walsh_haar ι hi, ← treeSum_trim]
  simp only [taggedInput, psi_unpsi ι half hi hh, treeSum_tags,
    mirror_XY, mirror_XZ, mirror_YZ, total_tag]
  ring

end CDComplexity

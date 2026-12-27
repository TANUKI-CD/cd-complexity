import CDComplexity.Border.TreeForms

/-!
# The tree identity of Lemma 8.2

We keep the two orientations of each edge in the sum. Opposite
orientations have opposite signs. This is the penultimate display in
the proof of the lemma, before collecting the two orientations into Alt.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Border
open MachineProofs.CayleyDickson MachineProofs.CayleyDickson.Proofs

variable {n : ℕ} {R : Type*} [CommRing R]

def edgeTree (ι half : R) (x y z : Coordinates R n) : R :=
  ∑ e : Edge n, half^e.src.depth * bitSign R e.digit *
    g ι e.src x * g ι e.dst y * g ι e.tip z

def cycTree (ι half : R) (x y z : Coordinates R n) : R :=
  edgeTree ι half x y z + edgeTree ι half y z x + edgeTree ι half z x y

def forkTerm (ι half : R) (x y z : Coordinates R (n+1)) : R :=
  (pairTree ι half (child (-ι) x) (child ι y) -
    pairTree ι half (child ι x) (child (-ι) y)) * realPart (right z)

theorem edgeTree_step (ι half : R) (x y z : Coordinates R (n+1)) :
    edgeTree ι half x y z = half * (forkTerm ι half x y z +
      (edgeTree ι half (child (-ι) x) (child (-ι) y) (child (-ι) z) +
       edgeTree ι half (child ι x) (child ι y) (child ι z))) := by
  unfold edgeTree
  rw [Edge.sum]
  simp only [forkTerm, pairTree, Edge.src, Edge.dst, Edge.tip, Edge.digit,
    Node.depth, g, bitSign, step, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, pow_succ', mul_one, mul_neg, neg_mul, sub_eq_add_neg, add_mul,
    mul_add, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rfl

theorem fork_cyclic (ι half : R) (hi : ι^2 = -1) (hh : half*2 = 1)
    (x y z : Coordinates R (n+1)) :
    forkTerm ι half x y z + forkTerm ι half y z x + forkTerm ι half z x y =
      2 * ι * rootTerm x y z := by
  simp only [forkTerm, pair_tree ι half hi hh, form_children, real_child, rootTerm,
    form_symm (left z) (right x), form_symm (right z) (left x)]
  ring

theorem cycTree_step (ι half : R) (hi : ι^2 = -1) (hh : half*2 = 1)
    (x y z : Coordinates R (n+1)) :
    ι * cycTree ι half x y z = half *
      (ι * cycTree ι half (child (-ι) x) (child (-ι) y) (child (-ι) z) +
       ι * cycTree ι half (child ι x) (child ι y) (child ι z) - 2 * rootTerm x y z) := by
  have hf := fork_cyclic ι half hi hh x y z
  unfold cycTree
  rw [edgeTree_step ι half x, edgeTree_step ι half y, edgeTree_step ι half z]
  linear_combination ι * half * hf + 2 * half * rootTerm x y z * hi

/-- Ordered, cyclic form of the alternating term of (8.2). -/
theorem edge_remainder (ι half : R) (hi : ι^2 = -1) (hh : half*2 = 1)
    (x y z : Coordinates R n) :
    ι * cycTree ι half x y z = remainderForm x y z := by
  induction n with
  | zero =>
    have h := tree_identity ι hi x y z
    simpa [cycTree, edgeTree, treeSum] using h.symm
  | succ n ih =>
    rw [cycTree_step ι half hi hh, ih, ih, ← remainder_halving ι hi, ← mul_assoc, hh, one_mul]

theorem form_conj (x y : Coordinates R n) :
    form x (conjugate n y) = 2 * realPart x * realPart y - form x y := by
  rw [form_symm, conjugate_eq, form_add, form_scalar, form_neg, form_symm y x]
  ring

theorem remainder_conj (half : R) (hh : half*2 = 1) (x y z : Coordinates R n) :
    remainderForm x y (conjugate n z) = -remainderForm x y z := by
  have hz : imaginaryPart (conjugate n z) = -imaginaryPart z := by
    unfold MachineProofs.CayleyDickson.imaginaryPart
    rw [real_part_conjugate, conjugate_eq, two_mul, scalar_add]
    abel
  rw [remainder_cross half hh, remainder_cross half hh, hz, form_symm, form_neg,
    form_symm (imaginaryPart z)]

/-- Normal form for T, with the conjugation on the last slot made explicit. -/
def treeTensor (ι half : R) (x y z : Coordinates R n) : R :=
  realPart x * realPart y * realPart z -
    (pairTree ι half x y * realPart z + pairTree ι half y z * realPart x +
      pairTree ι half z x * realPart y) - ι * cycTree ι half x y z

theorem border_tree (ι half : R) (hi : ι^2 = -1) (hh : half*2 = 1)
    (x y z : Coordinates R n) :
    treeTensor ι half x y z = triple x y (conjugate n z) := by
  rw [treeTensor, edge_remainder ι half hi hh, ← neg_neg (remainderForm x y z),
    ← remainder_conj half hh]
  simp only [pair_tree ι half hi hh, remainderForm, scalarTerms, form_conj, real_part_conjugate,
    form_symm z x]
  ring

theorem tree_product (ι half : R) (hi : ι^2 = -1) (hh : half*2 = 1)
    (x y z : Coordinates R n) :
    treeTensor ι half x y (conjugate n z) = triple x y z := by
  rw [border_tree ι half hi hh, conjugate_conjugate]

end CDComplexity.Border

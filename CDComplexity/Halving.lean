import CDComplexity.Coordinates
import proofs.«2609.11588».StandardBasisGeometry

/-!
# The trilinear product and halving (Sections 2 and 4)

We polarize the existing quadratic identities without dividing by two.
We also clear the factor of one half from the halving recurrence. Both
identities then hold over arbitrary commutative rings.
-/

set_option autoImplicit false
namespace CDComplexity
open MachineProofs.CayleyDickson MachineProofs.CayleyDickson.Proofs
open MachineProofs.LoopAlgebras

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The standard, bilinear coordinate pairing, also over a quadratic extension. -/
abbrev form (x y : Coordinates R n) := pairing (fun _ => (-1 : R)) n x y

theorem form_sum (x y : Coordinates R n) : form x y = ∑ i, x i * y i := by
  rw [form, pairing_weight_formula, standard_pairing_weights]
  simp

theorem form_symm (x y : Coordinates R n) : form x y = form y x :=
  pairing_symmetric _ n x y

theorem form_doubled (x y : Coordinates R (n+1)) :
    form x y = form (left x) (left y) + form (right x) (right y) := by
  simp only [form, pairing, neg_mul, one_mul, sub_neg_eq_add]

theorem form_scalar (r : R) (x : Coordinates R n) : form (scalar n r) x = r * realPart x := by
  simp [form_sum, scalar_coordinate_formula, MachineProofs.CayleyDickson.realPart]

theorem form_add (x y z : Coordinates R n) : form (x+y) z = form x z + form y z :=
  (pairing_additive _ _).1 _ _ _
theorem form_add_right (x y z : Coordinates R n) : form x (y+z) = form x y + form x z :=
  (pairing_additive _ _).2 _ _ _
theorem form_scale (a : R) (x y : Coordinates R n) : form (a • x) y = a * form x y :=
  (pairing_homogeneous _ _).1 _ _ _
theorem form_scale_right (a : R) (x y : Coordinates R n) : form x (a • y) = a * form x y :=
  (pairing_homogeneous _ _).2 _ _ _
theorem form_neg (x y : Coordinates R n) : form (-x) y = -form x y := by
  simp [form_sum]

theorem conjugate_eq (x : Coordinates R n) :
    conjugate n x = scalar n (2 * realPart x) + -x := by
  rw [← trace_identity]
  abel

/-- Lemma 2.4 for arbitrary parameters. -/
theorem anticommutator (μ : ℕ → R) (x y : Coordinates R n) :
    multiply μ n x y + multiply μ n y x =
      (2 * realPart x) • y + (2 * realPart y) • x - scalar n (2 * pairing μ n x y) := by
  have h := (quadratic_identity μ n (x+y)).1
  rw [conjugate_add, add_multiply, multiply_add, multiply_add,
    (quadratic_identity μ n x).1, (quadratic_identity μ n y).1, quadratic_add,
    scalar_add, scalar_add, conjugate_eq x, conjugate_eq y, multiply_add, multiply_add,
    (scalar_multiplication μ n).2, (scalar_multiplication μ n).2,
    multiply_neg, multiply_neg] at h
  linear_combination -h

/-- Pair the anticommutator with the third argument. -/
theorem form_swap (x y z : Coordinates R n) :
    form (product n y x) z =
      2 * realPart x * form y z + 2 * realPart y * form x z -
      2 * form x y * realPart z - form (product n x y) z := by
  have h := congrArg (fun t => form t z) (anticommutator (fun _ => (-1 : R)) x y)
  simp only [sub_eq_add_neg, form_add, form_scale, form_neg, form_scalar] at h
  rw [eq_sub_iff_add_eq, add_comm, sub_eq_add_neg]
  exact h

/-- A child with coefficient z. The two rows of the phase transform
use z = -ι and z = ι respectively. -/
def child (z : R) (x : Coordinates R (n+1)) := left x + z • right x

theorem real_child (z : R) (x : Coordinates R (n+1)) :
    realPart (child z x) = realPart (left x) + z * realPart (right x) := rfl

theorem form_children (z w : R) (x y : Coordinates R (n+1)) :
    form (child z x) (child w y) =
      form (left x) (left y) + w * form (left x) (right y) +
      z * form (right x) (left y) + z*w * form (right x) (right y) := by
  simp only [child, form_add, form_scale, form_add_right, form_scale_right]
  ring

/-- Evaluation against the third argument of the multiplication tensor. -/
def triple (x y z : Coordinates R n) := form (product n x y) z

theorem triple_child (ι : R) (hi : ι^2 = -1) (x y z : Coordinates R (n+1)) :
    triple (child ι x) (child ι y) (child ι z) =
      triple (left x) (left y) (left z) - triple (right x) (right y) (left z)
      - triple (left x) (right y) (right z) - triple (right x) (left y) (right z)
      + ι * (triple (left x) (left y) (right z) - triple (right x) (right y) (right z)
        + triple (left x) (right y) (left z) + triple (right x) (left y) (left z)) := by
  simp only [triple, child, product, add_multiply, multiply_add, smul_multiply,
    multiply_smul, form_add, form_add_right, form_scale, form_scale_right]
  ring_nf
  rw [show ι^3 = -ι by rw [pow_succ, hi, neg_one_mul], hi]
  ring

/-- The six scalar-pairing correction terms in Lemma 4.4. -/
def correction (x y z : Coordinates R (n+1)) : R :=
  realPart (right x) * form (right y) (left z) -
  realPart (left z) * form (right x) (right y) +
  realPart (left x) * form (right y) (right z) +
  realPart (right y) * form (left x) (right z) -
  realPart (right z) * form (left x) (right y) +
  realPart (left y) * form (right x) (right z)

/-- Real-coordinate version before averaging the two children. -/
theorem triple_doubled (x y z : Coordinates R (n+1)) :
    triple x y z = triple (left x) (left y) (left z) - triple (right x) (right y) (left z) -
      triple (left x) (right y) (right z) - triple (right x) (left y) (right z)
      + 2 * correction x y z := by
  unfold triple correction
  rw [form_doubled, product, multiply, left_pair, right_pair,
      conjugate_eq, conjugate_eq, add_multiply, multiply_add,
      (scalar_multiplication _ _).1, (scalar_multiplication _ _).2, neg_multiply, multiply_neg]
  simp only [form_add, form_scale, form_neg]
  rw [form_swap (right x) (right y) (left z), form_swap (left x) (right y) (right z)]
  unfold product
  ring

/-- Lemma 4.4, multiplied by two. -/
theorem halving (ι : R) (hi : ι^2 = -1) (x y z : Coordinates R (n+1)) :
    2 * triple x y z =
      triple (child (-ι) x) (child (-ι) y) (child (-ι) z) +
      triple (child ι x) (child ι y) (child ι z) + 4 * correction x y z := by
  rw [triple_doubled, triple_child ι hi, triple_child (-ι) (by rw [neg_sq, hi])]
  ring

end CDComplexity

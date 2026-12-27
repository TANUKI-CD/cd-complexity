import CDComplexity.Transform

/-!
# The Walsh–Haar identity (Proposition 4.5)

Subtract the three scalar terms from the trilinear form. The remainder
satisfies a two-child recurrence whose root term is a Haar contrast
times a signed mirror pairing, summed cyclically. This proves the identity
first without division, then in its normalized alternating form.
-/

set_option autoImplicit false

namespace CDComplexity
open MachineProofs.CayleyDickson MachineProofs.CayleyDickson.Proofs
variable {n : ℕ} {R : Type*} [CommRing R]

def scalarTerms (x y z : Coordinates R n) : R :=
  realPart x * form y z + realPart y * form x z - realPart z * form x y

def remainderForm (x y z : Coordinates R n) : R :=
  triple x y z - scalarTerms x y z

def rootTerm (x y z : Coordinates R (n+1)) : R :=
  realPart (right z) * (form (left x) (right y) - form (right x) (left y)) -
  realPart (right y) * (form (left x) (right z) - form (right x) (left z)) +
  realPart (right x) * (form (left y) (right z) - form (right y) (left z))

theorem theta_root (ι : R) (hi : ι^2 = -1) (x y z : Coordinates R (n+1)) :
    theta .root (psi ι x) (psi ι y) (psi ι z) = 4^(n+1) * rootTerm x y z := by
  have h : (2 : R)^n * 2^n = 4^n := by rw [← mul_pow]; norm_num
  simp only [theta, delta_psi, omegaAt_psi ι hi, rootTerm, pow_succ]
  rw [← h]
  ring_nf
  rw [hi]
  ring

/-- The scalar correction cancels the six terms of the halving formula
except for the root contribution. -/
theorem remainder_halving (ι : R) (hi : ι^2 = -1) (x y z : Coordinates R (n+1)) :
    2 * remainderForm x y z =
      remainderForm (child (-ι) x) (child (-ι) y) (child (-ι) z) +
      remainderForm (child ι x) (child ι y) (child ι z) - 2 * rootTerm x y z := by
  unfold remainderForm
  rw [mul_sub, halving ι hi]
  simp only [correction, rootTerm, scalarTerms, real_child, form_children,
    form_doubled x y, form_doubled y z, form_doubled x z,
    ← real_part_left (x := x), ← real_part_left (x := y), ← real_part_left (x := z)]
  ring_nf
  rw [hi]
  ring

theorem tree_identity (ι : R) (hi : ι^2 = -1) (x y z : Coordinates R n) :
    4^n * remainderForm x y z = -treeSum (psi ι x) (psi ι y) (psi ι z) := by
  induction n with
  | zero =>
    simp only [treeSum, Finset.univ_eq_empty, Finset.sum_empty, neg_zero, pow_zero, one_mul,
      remainderForm, triple, scalarTerms, product, multiply, form, pairing,
      MachineProofs.CayleyDickson.realPart,
      show (fun _ : Fin 0 => false) = Fin.elim0 by exact Subsingleton.elim _ _]
    ring
  | succ n ih =>
    rw [treeSum_split, psi_left, psi_left, psi_left, psi_right, psi_right, psi_right,
      theta_root ι hi, pow_succ]
    have h0 := ih (child (-ι) x) (child (-ι) y) (child (-ι) z)
    have h1 := ih (child ι x) (child ι y) (child ι z)
    linear_combination 2 * (4 : R)^n * remainder_halving ι hi x y z + 2 * h0 + 2 * h1

theorem scalarTerms_psi (ι : R) (hi : ι^2 = -1) (x y z : Coordinates R n) :
    4^n * scalarTerms x y z =
      total (psi ι x) * mirror (psi ι y) (psi ι z) +
      total (psi ι y) * mirror (psi ι x) (psi ι z) -
      total (psi ι z) * mirror (psi ι x) (psi ι y) := by
  have h : (4 : R)^n = 2^n * 2^n := by rw [← mul_pow]; norm_num
  simp only [scalarTerms, h, total_psi, mirror_psi ι hi]
  ring

/-- Proposition 4.5, with the sum written exactly through depth n-2. -/
theorem walsh_haar (ι : R) (hi : ι^2 = -1) (x y z : Coordinates R n) :
    4^n * form (product n x y) z =
      total (psi ι x) * mirror (psi ι y) (psi ι z) +
      total (psi ι y) * mirror (psi ι x) (psi ι z) -
      total (psi ι z) * mirror (psi ι x) (psi ι y) -
      ∑ p : Node n with p.depth + 1 < n, 2^p.depth * theta p (psi ι x) (psi ι y) (psi ι z) := by
  have h := tree_identity ι hi x y z
  rw [remainderForm, triple, mul_sub, scalarTerms_psi ι hi, treeSum_trim] at h
  linear_combination h

theorem form_imaginary (x y : Coordinates R n) :
    form (imaginaryPart x) y = form x y - realPart x * realPart y := by
  rw [MachineProofs.CayleyDickson.imaginaryPart, sub_eq_add_neg, form_add, form_neg, form_scalar, sub_eq_add_neg]

theorem real_imaginary (x : Coordinates R n) : realPart (imaginaryPart x) = 0 := by
  rw [MachineProofs.CayleyDickson.imaginaryPart, sub_eq_add_neg, (real_part_linear n).1, (real_part_linear n).2.2,
    real_part_scalar, add_neg_cancel]

/-- Interpretation of the remainder as the existing alternating product. -/
theorem remainder_cross (half : R) (hh : half * 2 = 1) (x y z : Coordinates R n) :
    remainderForm x y z =
      form (alternating (fun _ => (-1 : R)) half n (imaginaryPart x) (imaginaryPart y))
        (imaginaryPart z) := by
  let μ := fun _ : ℕ => (-1 : R)
  have hm := scalar_imaginary_product μ half hh n (realPart x) (realPart y) _ _
    (imaginary_part_is_imaginary n x) (imaginary_part_is_imaginary n y)
  rw [← scalar_imaginary_split, ← scalar_imaginary_split] at hm
  have ha := (imaginary_iff half hh n _).mp (alternating_is_imaginary μ half n _ _
    (imaginary_part_is_imaginary n x) (imaginary_part_is_imaginary n y))
  have hxy : pairing μ n (imaginaryPart x) (imaginaryPart y) =
      form x y - realPart x * realPart y := by
    change form _ _ = _
    rw [form_imaginary, real_imaginary, form_symm, form_imaginary, form_symm y x]
    ring
  rw [remainderForm, triple, product, hm, hxy, form_add, form_add, form_add, form_scalar,
    form_scale, form_scale, form_imaginary, form_imaginary, form_symm _ (imaginaryPart z),
    form_imaginary, ha, form_symm z]
  unfold scalarTerms μ
  ring

/-- Equation (4.7), including the normalization by 4⁻ⁿ. -/
theorem cross_identity (ι half : R) (hi : ι^2 = -1) (hh : half * 2 = 1)
    (x y z : Coordinates R n) :
    form (alternating (fun _ => (-1 : R)) half n (imaginaryPart x) (imaginaryPart y))
        (imaginaryPart z) = -(half^2)^n * treeSum (psi ι x) (psi ι y) (psi ι z) := by
  have h := congrArg ((half^2)^n * ·) (tree_identity ι hi x y z)
  have h4 : half^2 * 4 = 1 := by
    rw [show (4 : R) = 2^2 by norm_num, ← mul_pow, hh, one_pow]
  simpa only [← mul_assoc, ← mul_pow, h4, one_pow, one_mul, mul_neg, neg_mul,
    remainder_cross half hh] using h

end CDComplexity

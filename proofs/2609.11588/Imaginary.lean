module

public import specs.«2609.11588».Imaginary
public import proofs.«2609.11588».Basic

/-! Proofs of the propositions in `specs/2609.11588/Imaginary.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem imaginary_coordinate_formula : Statements.ImaginaryCoordinateFormula (R := R) := by
  intro n x i
  change x i - scalar n (realPart x) i = _
  rw [scalar_coordinate_formula]
  by_cases hi : i = (fun _ => false) <;> simp [hi, realPart]

omit [CommRing R] in
@[simp] theorem real_part_pair : Statements.RealPartPair (R := R) := by
  intro n a b
  rfl

omit [CommRing R] in
@[simp] theorem real_part_left : Statements.RealPartLeft (R := R) := by
  intro n x
  rw [← real_part_pair n (left x) (right x), pair_halves]

@[simp] theorem real_part_scalar : Statements.RealPartScalar (R := R) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih => intro r; simpa [scalar] using ih r

theorem real_part_linear : Statements.RealPartLinear (R := R) := by
  intro n
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem trace_identity : Statements.TraceIdentity (R := R) := by
  intro n
  induction n with
  | zero =>
    intro x
    funext i
    simp only [conjugate, Pi.add_apply, scalar, realPart,
      Subsingleton.elim i (fun _ : Fin 0 => false)]
    ring
  | succ n ih =>
    intro x
    apply halves_ext n
    · simpa [conjugate, scalar] using ih (left x)
    · simp [conjugate, scalar]

@[simp] theorem real_part_conjugate : Statements.RealPartConjugate (R := R) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih => intro x; simp [conjugate, ih]

theorem imaginary_iff (half : R) : Statements.ImaginaryIff half := by
  intro hh n x
  constructor
  · intro hx
    have he : realPart x = -realPart x := by
      calc
        realPart x = realPart (conjugate n x) := (real_part_conjugate n x).symm
        _ = realPart (-x) := congrArg realPart hx
        _ = -realPart x := rfl
    have hz : (2 : R) * realPart x = 0 := by linear_combination he
    calc
      realPart x = (half * 2) * realPart x := by rw [hh, one_mul]
      _ = half * (2 * realPart x) := mul_assoc _ _ _
      _ = 0 := by rw [hz, mul_zero]
  · intro hx
    have ht := trace_identity n x
    simp only [hx, mul_zero, scalar_zero] at ht
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using ht)

theorem imaginary_trace_zero (half : R) : Statements.ImaginaryTraceZero half := by
  intro hh n x
  rw [imaginary_iff half hh n x]
  constructor
  · intro hx
    rw [hx, mul_zero]
  · intro hx
    have h := congrArg (fun t : R => half * t) hx
    simpa only [← mul_assoc, hh, one_mul, mul_zero] using h

theorem imaginary_add : Statements.ImaginaryAdd (R := R) := by
  intro n x y hx hy
  simp [IsImaginary, hx, hy, add_comm]

theorem imaginary_smul : Statements.ImaginarySMul (R := R) := by
  intro n r x hx
  simp [IsImaginary, hx]

theorem scalar_imaginary_split : Statements.ScalarImaginarySplit (R := R) := by
  intro n x
  simp [imaginaryPart]

theorem imaginary_part_is_imaginary : Statements.ImaginaryPartIsImaginary (R := R) := by
  intro n x
  have ht := trace_identity n x
  rw [scalar_smul, two_smul R] at ht
  change conjugate n (x - scalar n (realPart x)) = -(x - scalar n (realPart x))
  simp only [sub_eq_add_neg, conjugate_add, conjugate_neg, conjugate_scalar]
  linear_combination ht

theorem imaginary_square (μ : ℕ → R) : Statements.ImaginarySquare μ := by
  intro n x hx
  have hq := (quadratic_identity μ n x).1
  rw [hx, multiply_neg] at hq
  exact neg_eq_iff_eq_neg.mp hq

theorem imaginary_anticommutator (μ : ℕ → R) : Statements.ImaginaryAnticommutator μ := by
  intro n x y hx hy
  have hs := imaginary_square μ n (x + y) (imaginary_add n x y hx hy)
  rw [add_multiply, multiply_add, multiply_add,
    imaginary_square μ n x hx, imaginary_square μ n y hy,
    quadratic_add, scalar_add, scalar_add, scalar_smul, two_smul R] at hs
  rw [scalar_smul, two_smul R]
  linear_combination hs

theorem imaginary_product (μ : ℕ → R) (half : R) : Statements.ImaginaryProduct μ half := by
  intro hh n x y hx hy
  have ha := imaginary_anticommutator μ n x y hx hy
  have hm : half • (multiply μ n x y + multiply μ n y x) = -scalar n (pairing μ n x y) := by
    rw [ha, scalar_smul, smul_neg, ← mul_smul, hh, one_smul]
  have hadd : half + half = (1 : R) := by linear_combination hh
  change multiply μ n x y = -scalar n (pairing μ n x y) +
    half • (multiply μ n x y - multiply μ n y x)
  calc
    multiply μ n x y = (half + half) • multiply μ n x y := by rw [hadd, one_smul]
    _ = half • (multiply μ n x y + multiply μ n y x) +
        half • (multiply μ n x y - multiply μ n y x) := by module
    _ = _ := by rw [hm]

theorem alternating_is_imaginary (μ : ℕ → R) (half : R) :
    Statements.AlternatingIsImaginary μ half := by
  intro n x y hx hy
  simp only [IsImaginary, alternating, sub_eq_add_neg, conjugate_smul,
    conjugate_add, conjugate_neg, conjugate_multiply, hx, hy,
    neg_multiply, multiply_neg, neg_neg]
  module

theorem alternating_bilinear (μ : ℕ → R) (half : R) : Statements.AlternatingBilinear μ half := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    simp only [alternating, add_multiply, multiply_add]
    module
  · intro x y z
    simp only [alternating, add_multiply, multiply_add]
    module
  · intro r x y
    simp only [alternating, smul_multiply, multiply_smul]
    module
  · intro r x y
    simp only [alternating, smul_multiply, multiply_smul]
    module

theorem alternating_alternating (μ : ℕ → R) (half : R) : Statements.AlternatingAlternating μ half := by
  intro n
  constructor
  · intro x; simp [alternating]
  · intro x y
    simp only [alternating]
    module

theorem alternating_commutator_normalization (μ : ℕ → R) (half : R) :
    Statements.AlternatingCommutatorNormalization μ half := by
  intro hh n x y
  rw [alternating, smul_smul, mul_comm (2 : R) half, hh, one_smul]

theorem imaginary_trace_pairing (μ : ℕ → R) (half : R) :
    Statements.ImaginaryTracePairing μ half := by
  intro hh n x y hx hy
  have hzero : realPart (alternating μ half n x y) = 0 :=
    (imaginary_iff half hh n _).mp (alternating_is_imaginary μ half n x y hx hy)
  rw [imaginary_product μ half hh n x y hx hy, (real_part_linear n).1,
    (real_part_linear n).2.2, real_part_scalar, hzero, add_zero]
  ring

theorem scalar_imaginary_product (μ : ℕ → R) (half : R) :
    Statements.ScalarImaginaryProduct μ half := by
  intro hh n α β x y hx hy
  rw [add_multiply, multiply_add, multiply_add]
  simp only [(scalar_multiplication μ n).1, (scalar_multiplication μ n).2]
  rw [imaginary_product μ half hh n x y hx hy, ← scalar_smul]
  simp only [sub_eq_add_neg, scalar_add, scalar_neg]
  abel

end MachineProofs.CayleyDickson.Proofs

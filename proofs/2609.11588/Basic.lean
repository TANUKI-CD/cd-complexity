module

public import specs.«2609.11588».Basic
public import Mathlib.Tactic

/-! Proofs of the propositions stated in `specs/2609.11588/Basic.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u
variable {R : Type u} [CommRing R]

theorem zero_index_cons : Statements.ZeroIndexCons := by
  intro n
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem scalar_coordinate_formula : Statements.ScalarCoordinateFormula (R := R) := by
  intro n
  induction n with
  | zero =>
    intro r i
    have hi : i = (fun _ : Fin 0 => false) := Subsingleton.elim _ _
    simp [scalar, hi]
  | succ n ih =>
    intro r i
    rcases (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective i with ⟨⟨side, j⟩, rfl⟩
    cases side
    · change pair (scalar n r) 0 (Fin.cons false j) =
        if Fin.cons false j = (fun _ : Fin (n + 1) => false) then r else 0
      rw [zero_index_cons n]
      simpa only [pair, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false,
        Fin.cons_inj, true_and] using ih r j
    · change pair (scalar n r) 0 (Fin.cons true j) =
        if Fin.cons true j = (fun _ : Fin (n + 1) => false) then r else 0
      rw [zero_index_cons n]
      simp [pair, Fin.cons_inj]

omit [CommRing R] in
@[simp] theorem left_pair : Statements.LeftPair (R := R) := by
  intro n a b
  funext i
  simp [left, pair]

omit [CommRing R] in
@[simp] theorem right_pair : Statements.RightPair (R := R) := by
  intro n a b
  funext i
  simp [right, pair]

omit [CommRing R] in
theorem pair_halves : Statements.PairHalves (R := R) := by
  intro n x
  funext i
  simp only [pair, left, right]
  split <;> rename_i h
  · have hi : i 0 = true := h
    rw [← hi, Fin.cons_self_tail]
  · have hi : i 0 = false := Bool.eq_false_iff.mpr h
    rw [← hi, Fin.cons_self_tail]

omit [CommRing R] in
theorem halves_ext : Statements.HalvesExt (R := R) := by
  intro n x y hl hr
  rw [← pair_halves n x, ← pair_halves n y, hl, hr]

theorem cayley_dickson_pair_product (μ : ℕ → R) : Statements.CayleyDicksonPairProduct μ := by
  intro n a b c d
  simp only [multiply, left_pair, right_pair]

theorem cayley_dickson_pair_conjugate : Statements.CayleyDicksonPairConjugate (R := R) := by
  intro n a b
  simp only [conjugate, left_pair, right_pair]

theorem cayley_dickson_pair_norm (μ : ℕ → R) : Statements.CayleyDicksonPairNorm μ := by
  intro n a b
  simp only [quadratic, pairing, left_pair, right_pair]

@[simp] theorem left_add : Statements.LeftAdd (R := R) := by
  intro n x y; rfl

@[simp] theorem right_add : Statements.RightAdd (R := R) := by
  intro n x y; rfl

@[simp] theorem left_zero : Statements.LeftZero (R := R) := by
  intro n; rfl

@[simp] theorem right_zero : Statements.RightZero (R := R) := by
  intro n; rfl

@[simp] theorem left_neg : Statements.LeftNeg (R := R) := by
  intro n x; rfl

@[simp] theorem right_neg : Statements.RightNeg (R := R) := by
  intro n x; rfl

@[simp] theorem left_smul : Statements.LeftSMul (R := R) := by
  intro n r x; rfl

@[simp] theorem right_smul : Statements.RightSMul (R := R) := by
  intro n r x; rfl

@[simp] theorem conjugate_zero : Statements.ConjugateZero (R := R) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    apply halves_ext n
    · simpa [conjugate] using ih
    · simp [conjugate]

@[simp] theorem conjugate_add : Statements.ConjugateAdd (R := R) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x y
    apply halves_ext n
    · simpa [conjugate] using ih (left x) (left y)
    · simp [conjugate, add_comm]

@[simp] theorem conjugate_neg : Statements.ConjugateNeg (R := R) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x
    apply halves_ext n
    · simpa [conjugate] using ih (left x)
    · simp [conjugate]

@[simp] theorem conjugate_smul : Statements.ConjugateSMul (R := R) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro r x
    apply halves_ext n
    · simpa [conjugate] using ih r (left x)
    · simp [conjugate, smul_neg]

@[simp] theorem conjugate_conjugate : Statements.ConjugateConjugate (R := R) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x
    apply halves_ext n
    · simpa [conjugate] using ih (left x)
    · simp [conjugate]

theorem multiplication_additive (μ : ℕ → R) : Statements.MultiplicationAdditive μ := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro x y z
      funext i
      exact add_mul (x i) (y i) (z i)
    · intro x y z
      funext i
      exact mul_add (x i) (y i) (z i)
  | succ n ih =>
    constructor <;> intro x y z <;> apply halves_ext n
    · simp [multiply, ih.1, ih.2, smul_add]
      abel
    · simp [multiply, ih.1, ih.2]
      abel
    · simp [multiply, ih.1, ih.2, smul_add, conjugate_add]
      abel
    · simp [multiply, ih.1, ih.2]
      abel

theorem add_multiply (μ : ℕ → R) : Statements.AddMultiply μ := by
  intro n
  exact (multiplication_additive μ n).1

theorem multiply_add (μ : ℕ → R) : Statements.MultiplyAdd μ := by
  intro n
  exact (multiplication_additive μ n).2

theorem multiplication_homogeneous (μ : ℕ → R) : Statements.MultiplicationHomogeneous μ := by
  intro n
  induction n with
  | zero =>
    constructor <;> intro r x y <;> funext i
    · exact mul_assoc r (x i) (y i)
    · change x i * (r * y i) = r * (x i * y i)
      ring
  | succ n ih =>
    constructor <;> intro r x y <;> apply halves_ext n
    · simp [multiply, ih.1, ih.2, smul_add]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp [multiply, ih.1, ih.2, smul_add]
    · simp [multiply, ih.1, ih.2, smul_add]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp [multiply, ih.1, ih.2, conjugate_smul, smul_add]

theorem smul_multiply (μ : ℕ → R) : Statements.SMulMultiply μ := by
  intro n
  exact (multiplication_homogeneous μ n).1

theorem multiply_smul (μ : ℕ → R) : Statements.MultiplySMul μ := by
  intro n
  exact (multiplication_homogeneous μ n).2

@[simp] theorem zero_multiply (μ : ℕ → R) : Statements.ZeroMultiply μ := by
  intro n x
  simpa using smul_multiply μ n 0 x x

@[simp] theorem multiply_zero (μ : ℕ → R) : Statements.MultiplyZero μ := by
  intro n x
  simpa using multiply_smul μ n 0 x x

@[simp] theorem neg_multiply (μ : ℕ → R) : Statements.NegMultiply μ := by
  intro n x y
  simpa using smul_multiply μ n (-1) x y

@[simp] theorem multiply_neg (μ : ℕ → R) : Statements.MultiplyNeg μ := by
  intro n x y
  simpa using multiply_smul μ n (-1) x y

@[simp] theorem scalar_zero : Statements.ScalarZero (R := R) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    apply halves_ext n
    · simpa [scalar] using ih
    · simp [scalar]

theorem scalar_add : Statements.ScalarAdd (R := R) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro r s
    apply halves_ext n
    · simpa [scalar] using ih r s
    · simp [scalar]

theorem scalar_smul : Statements.ScalarSMul (R := R) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro r s
    apply halves_ext n
    · simpa [scalar] using ih r s
    · simp [scalar]

@[simp] theorem scalar_neg : Statements.ScalarNeg (R := R) := by
  intro n r
  simpa using scalar_smul (R := R) n (-1) r

theorem scalar_as_smul : Statements.ScalarAsSMul (R := R) := by
  intro n r
  simpa [unitVector] using scalar_smul (R := R) n r 1

@[simp] theorem conjugate_scalar : Statements.ConjugateScalar (R := R) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro r
    apply halves_ext n <;> simp [scalar, conjugate, ih]

theorem scalar_multiplication (μ : ℕ → R) : Statements.ScalarMultiplication μ := by
  intro n
  induction n with
  | zero =>
    constructor <;> intro r x <;> funext i
    · rfl
    · exact mul_comm (x i) r
  | succ n ih =>
    constructor <;> intro r x <;> apply halves_ext n <;>
      simp [multiply, scalar, ih.1, ih.2]

theorem pairing_symmetric (μ : ℕ → R) : Statements.PairingSymmetric μ := by
  intro n
  induction n with
  | zero => intro x y; exact mul_comm _ _
  | succ n ih => intro x y; simp [pairing, ih]

theorem scalar_multiply_scalar (μ : ℕ → R) : Statements.ScalarMultiplyScalar μ := by
  intro n r s
  rw [(scalar_multiplication μ n).1, scalar_smul]

theorem pairing_additive (μ : ℕ → R) : Statements.PairingAdditive μ := by
  intro n
  induction n with
  | zero =>
    constructor <;> intro x y z
    · exact add_mul _ _ _
    · exact mul_add _ _ _
  | succ n ih =>
    constructor <;> intro x y z <;> simp [pairing, ih.1, ih.2] <;> ring

theorem pairing_homogeneous (μ : ℕ → R) : Statements.PairingHomogeneous μ := by
  intro n
  induction n with
  | zero =>
    constructor <;> intro r x y <;>
      simp only [pairing, Pi.smul_apply, smul_eq_mul] <;> ring
  | succ n ih =>
    constructor <;> intro r x y <;> simp [pairing, ih.1, ih.2] <;> ring

theorem quadratic_add (μ : ℕ → R) : Statements.QuadraticAdd μ := by
  intro n x y
  simp only [quadratic, (pairing_additive μ n).1, (pairing_additive μ n).2]
  rw [pairing_symmetric μ n y x]
  ring

theorem conjugate_multiply (μ : ℕ → R) : Statements.ConjugateMultiply μ := by
  intro n
  induction n with
  | zero =>
    intro x y
    funext i
    exact mul_comm (x i) (y i)
  | succ n ih =>
    intro x y
    apply halves_ext n
    · simp [multiply, conjugate, ih]
    · simp [multiply, conjugate, ih, add_comm]

theorem quadratic_identity (μ : ℕ → R) : Statements.QuadraticIdentity μ := by
  intro n
  induction n with
  | zero =>
    intro x
    constructor <;> funext i <;>
      simp [multiply, conjugate, scalar, quadratic, pairing,
        Subsingleton.elim i (Fin.elim0 : Fin 0 → Bool)]
  | succ n ih =>
    intro x
    have ha := ih (left x)
    have hb := ih (right x)
    constructor
    · apply halves_ext n
      · simp [multiply, conjugate, quadratic, pairing, scalar,
          ha.1, hb.2, sub_eq_add_neg, scalar_add, scalar_smul]
      · simp [multiply, conjugate, scalar]
    · apply halves_ext n
      · simp [multiply, conjugate, quadratic, pairing, scalar,
          ha.2, hb.2, sub_eq_add_neg, scalar_add, scalar_smul]
      · simp [multiply, conjugate, scalar]

end MachineProofs.CayleyDickson.Proofs

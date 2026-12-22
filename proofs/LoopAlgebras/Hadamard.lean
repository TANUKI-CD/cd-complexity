module

public import specs.LoopAlgebras.Main
public import proofs.«2609.11588».Basic
public import proofs.LoopAlgebras.Convolution

/-! Proofs of the Hadamard transform statements in
`specs/LoopAlgebras/Main.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs
universe u
variable {R : Type u} [CommRing R]

open CayleyDickson
open CayleyDickson.Proofs

theorem hadamard_add : Statements.HadamardAdd (R := R) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x y
    apply halves_ext n
    · simp only [hadamard, left_pair, left_add, right_add]
      rw [show left x + left y + (right x + right y) =
        (left x + right x) + (left y + right y) by abel, ih]
    · simp only [hadamard, right_pair, left_add, right_add]
      rw [show left x + left y - (right x + right y) =
        (left x - right x) + (left y - right y) by abel, ih]

theorem hadamard_smul : Statements.HadamardSMul (R := R) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro r x
    apply halves_ext n <;> simp [hadamard, ← smul_add, ← smul_sub, ih]

theorem hadamard_sub : Statements.HadamardSub (R := R) := by
  intro n x y
  have hn : hadamard n (-y) = -hadamard n y := by
    simpa using hadamard_smul n (-1 : R) y
  simp only [sub_eq_add_neg, hadamard_add, hn]

theorem hadamard_square : Statements.HadamardSquare (R := R) := by
  intro n
  induction n with
  | zero => intro x; simp [hadamard]
  | succ n ih =>
    intro x
    apply halves_ext n <;>
      simp only [hadamard, left_pair, right_pair, left_smul, right_smul,
        hadamard_add, hadamard_sub, ih, pow_succ] <;> module

theorem hadamard_convolution : Statements.HadamardConvolution (R := R) := by
  intro n
  induction n with
  | zero =>
    intro x y
    funext i
    simp [hadamard, xor_product_single, coordinateProduct,
      Subsingleton.elim i (Fin.elim0 : Fin 0 → Bool)]
    exact congrArg₂ (· * ·) (congrArg x (Subsingleton.elim _ _))
      (congrArg y (Subsingleton.elim _ _))
  | succ n ih =>
    intro x y
    apply halves_ext n <;> funext i
    all_goals
      simp only [hadamard, xor_product_doubling, left_pair, right_pair,
        hadamard_add, hadamard_sub, ih]
      simp [coordinateProduct, left, right, pair]
      ring

theorem hadamard_product_correct (half : R) : Statements.HadamardProductCorrect half := by
  intro hh n x y
  rw [hadamardProduct, ← hadamard_convolution n x y, hadamard_square, smul_smul,
    ← mul_pow, hh, one_pow, one_smul]

end MachineProofs.LoopAlgebras.Proofs

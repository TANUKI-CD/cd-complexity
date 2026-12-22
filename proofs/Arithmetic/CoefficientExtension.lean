module

public import specs.Arithmetic.CoefficientExtension
public import proofs.Arithmetic.Bilinear
public import Mathlib.Tactic

/-! Ordered coefficient extension and execution invariants for the scalar
schedule in the loop paper's Lemma `lem:coefficient-extension`. -/

set_option autoImplicit false

public section
namespace MachineProofs.Arithmetic.Proofs
universe u v w z t
variable {R : Type u} [CommRing R] {I : Type v} [Fintype I] [DecidableEq I]
variable {B : Type t} [AddCommGroup B] [Module R B]

theorem coefficient_extension_identity : Statements.CoefficientExtensionIdentity (R := R) (I := I) (B := B) := by
  intro β O K _ f L M weights hf U V o
  simp only [extendBilinear, hf, Finset.sum_smul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [extendLinear, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

theorem extend_register_left : Statements.ExtendRegisterLeft (R := R) (I := I) (B := B) := by
  intro β U V L
  simp [extendRegister, pairEvaluation, extendLinear]

theorem extend_register_right : Statements.ExtendRegisterRight (R := R) (I := I) (B := B) := by
  intro β U V M
  simp [extendRegister, pairEvaluation, extendLinear]

theorem extend_register_product : Statements.ExtendRegisterProduct (R := R) (I := I) (B := B) := by
  intro β U V L M
  simp [extendRegister, pairEvaluation, extendLinear, map_sum, Finset.smul_sum,
    map_smul, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem coefficient_instruction_correct {S : Type w} {K : Type z} [DecidableEq S] :
    Statements.CoefficientInstructionCorrect (R := R) (I := I) (B := B) (S := S) (K := K) := by
  intro constants β U V states op hop r
  cases op with
  | constant d c =>
    by_cases hr : r = .inr d
    · subst r
      simp [Instruction.step, Instruction.coefficientStep, extendRegister, pairEvaluation]
    · simp [Instruction.step, Instruction.coefficientStep, hr]
  | copy d a =>
    by_cases hr : r = .inr d <;>
      simp [Instruction.step, Instruction.coefficientStep, hr]
  | add d a b =>
    by_cases hr : r = .inr d
    · subst r
      simpa only [Instruction.step, Instruction.coefficientStep, Function.update_self, Pi.add_def, Pi.sub_def, Pi.smul_def] using
        (extendRegister β U V).map_add (states a) (states b)
    · simp [Instruction.step, Instruction.coefficientStep, hr]
  | subtract d a b =>
    by_cases hr : r = .inr d
    · subst r
      simpa only [Instruction.step, Instruction.coefficientStep, Function.update_self, Pi.add_def, Pi.sub_def, Pi.smul_def] using
        (extendRegister β U V).map_sub (states a) (states b)
    · simp [Instruction.step, Instruction.coefficientStep, hr]
  | scale d c a =>
    by_cases hr : r = .inr d
    · subst r
      simpa only [Instruction.step, Instruction.coefficientStep, Function.update_self,
        Pi.smul_apply, Pi.smul_def, smul_eq_mul] using (extendRegister β U V).map_smul (constants c) (states a)
    · simp [Instruction.step, Instruction.coefficientStep, hr]
  | multiply d a b =>
    obtain ⟨L, M, ha, hb⟩ := hop d a b rfl
    by_cases hr : r = .inr d
    · subst r
      simp only [Instruction.step, Instruction.coefficientStep, Function.update_self, ha, hb]
      rw [extend_register_left, extend_register_right, extend_register_product]
    · simp [Instruction.step, Instruction.coefficientStep, hr]

theorem coefficient_prefix_correct {O : Type w} [DecidableEq O] :
    Statements.CoefficientPrefixCorrect (R := R) (I := I) (B := B) (O := O) := by
  intro p hp β U V k hk
  induction k with
  | zero =>
    intro r
    cases r with
    | inl j =>
      rcases j with ⟨b,i⟩
      cases b <;> simp [Schedule.coefficientExecute, Program.registerFunction, Program.prefixState,
        pairedInput, extendRegister, pairEvaluation, Pi.single_apply]
    | inr r =>
      simp [Schedule.coefficientExecute, Program.registerFunction, Program.prefixState,
        extendRegister, pairEvaluation]
  | succ k ih =>
    have hlt : k < p.code.length := by omega
    have ih := ih (by omega)
    intro r
    rw [List.take_succ_eq_append_getElem hlt]
    simp only [Schedule.coefficientExecute, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have he : (List.foldl (Instruction.coefficientStep p.constants β)
        (Sum.elim (fun j => if j.1 then V j.2 else U j.2) (fun _ => 0)) (p.code.take k)) =
        (fun a => extendRegister β U V (p.registerFunction k a)) := funext ih
    rw [he]
    symm
    have hs : p.registerFunction (k+1) r = fun x y =>
        Instruction.step p.constants (fun a => p.registerFunction k a x y) p.code[k] r := by
      funext x y
      exact congrFun (program_prefix_successor p k hlt (pairedInput x y)) r
    rw [hs]
    apply coefficient_instruction_correct
    intro d a b hop
    obtain ⟨L,M,h⟩ := hp k d a b (by rw [List.getElem?_eq_getElem hlt, hop])
    exact ⟨L,M,by funext x y; exact (h x y).1,by funext x y; exact (h x y).2⟩

theorem coefficient_program_correct {O : Type w} [DecidableEq O] :
    Statements.CoefficientProgramCorrect (R := R) (I := I) (B := B) (O := O) := by
  intro p hp f hf β U V
  have invariant := coefficient_prefix_correct p hp β U V
  funext o
  have he : p.registerFunction p.code.length (.inr (.inl o)) = fun x y => f x y o := by
    funext x y
    simpa [Program.registerFunction, Program.run, pairedInput] using congrFun (hf (pairedInput x y)) o
  unfold Program.coefficientRun
  have hi := invariant p.code.length (le_refl _) (.inr (.inl o))
  rw [List.take_length, he] at hi
  rw [hi]
  simp [extendRegister, pairEvaluation, extendBilinear]

end MachineProofs.Arithmetic.Proofs

module

public import specs.CayleyDicksonOperations.Programs
public import proofs.CayleyDicksonOperations.Basic
public import proofs.Arithmetic.Composition
public import proofs.Arithmetic.Joins
public import proofs.Arithmetic.Ports
public import proofs.Arithmetic.Tabulation
public import proofs.Arithmetic.CopySums
public import proofs.Arithmetic.FineCounts
public import proofs.Arithmetic.FineFrames
public import proofs.Arithmetic.FineJoins
public import proofs.Arithmetic.FinePorts
public import proofs.Arithmetic.FineTabulation
public import proofs.«2609.11588».PackedCoordinates
public import proofs.«2609.11588».PackedNonrecursive
public import Mathlib.Tactic

/-! Proofs of the propositions stated in `specs/CayleyDicksonOperations/Programs.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDicksonOperations.Proofs

open Arithmetic Arithmetic.Proofs CayleyDickson CayleyDickson.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem indicator_sum : Statements.IndicatorSum := by
  intro α _ _ a
  have h : ∀ i : α, (if i = a then 0 else 1 : ℕ) = 1 - (if i = a then 1 else 0) := by
    intro i
    split_ifs <;> rfl
  have hle : ∀ i ∈ (Finset.univ : Finset α), (if i = a then 1 else 0 : ℕ) ≤ 1 := by
    intro i _
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_tsub_distrib _ hle]
  simp

theorem pair_input_program_counts : Statements.PairInputProgramCounts (R := R) := by
  intro ι _ _
  constructor
  · intro input
    rw [pairInputProgram, tabulate_program_correct _ _ _ input]
    beta_reduce
    funext j
    rcases j with ⟨b, i⟩
    cases b <;> rfl
  · rw [pairInputProgram, (fine_tabulate_program_counts _ _ _).2]
    simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
      Instruction.additions, Instruction.fineFixedScalarProducts]

theorem binary_call_counts : Statements.BinaryCallCounts (R := R) := by
  intro κ ι ο _ _ _ _ _ p a b
  constructor
  · intro input
    have h1 := compose_program_correct (joinProgram a b)
      (composeProgram (pairInputProgram (R := R) ι) p) input
    have h2 := compose_program_correct (pairInputProgram (R := R) ι) p
      ((joinProgram a b).run input)
    have h3 := join_program_correct a b input
    have h4 := (pair_input_program_counts (R := R) ι).1 ((joinProgram a b).run input)
    rw [binaryCall, h1]
    beta_reduce
    rw [h2]
    beta_reduce
    rw [h4]
    beta_reduce
    rw [h3]
    beta_reduce
    simp only [Sum.elim_inl, Sum.elim_inr]
  · rw [binaryCall, (fine_compose_program_counts _ _).1, (fine_join_program_counts _ _).1,
      (fine_compose_program_counts _ _).1, (pair_input_program_counts (R := R) ι).2]
    omega

theorem select_array_program_counts : Statements.SelectArrayProgramCounts (R := R) := by
  intro α _ j ι _ _
  constructor
  · intro input
    rw [selectArrayProgram, tabulate_program_correct _ _ _ input]
    beta_reduce
    rfl
  · rw [selectArrayProgram, (fine_tabulate_program_counts _ _ _).2]
    simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
      Instruction.additions, Instruction.fineFixedScalarProducts]

theorem imaginary_array_program_counts : Statements.ImaginaryArrayProgramCounts (R := R) := by
  intro α _ j n
  constructor
  · intro input
    rw [imaginaryArrayProgram, tabulate_program_correct _ _ _ input]
    beta_reduce
    funext i
    rw [imaginary_coordinate_formula]
    by_cases hi : i = (fun _ => false) <;> simp [hi, InputOperation.eval]
  · rw [imaginaryArrayProgram, (fine_tabulate_program_counts _ _ _).2]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = (fun _ => false) <;>
      simp [hi, InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
        Instruction.additions, Instruction.fineFixedScalarProducts]

theorem double_imaginary_program_counts : Statements.DoubleImaginaryProgramCounts (R := R) := by
  intro n
  constructor
  · intro z
    rw [doubleImaginaryProgram, tabulate_program_correct _ _ _ z]
    beta_reduce
    funext i
    rw [Pi.smul_apply, imaginary_coordinate_formula]
    by_cases hi : i = (fun _ => false) <;> simp [hi, InputOperation.eval, two_mul]
  · rw [doubleImaginaryProgram, (fine_tabulate_program_counts _ _ _).2]
    have h : ∀ i : Fin n → Bool,
        ((if i = (fun _ => false) then (InputOperation.constant 0 : InputOperation (Fin n → Bool) (Fin 1))
          else .add i i).emit (.inl i : (Fin n → Bool) ⊕ Fin 0)).fineCost (fun _ => (0 : R)) =
          if i = (fun _ => false) then 0 else 1 := by
      intro i
      by_cases hi : i = (fun _ => false) <;>
        simp [hi, InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
          Instruction.additions, Instruction.fineFixedScalarProducts]
    rw [Finset.sum_congr rfl (fun i _ => h i), indicator_sum]
    simp

theorem double_insert_program_counts : Statements.DoubleInsertProgramCounts (R := R) := by
  intro n
  constructor
  · intro z
    rw [doubleInsertProgram, tabulate_program_correct _ _ _ z]
    beta_reduce
    funext i
    by_cases hi : i = (fun _ => false) <;> simp [hi, InputOperation.eval, insertNonunit, two_mul]
  · rw [doubleInsertProgram, (fine_tabulate_program_counts _ _ _).2]
    have h : ∀ i : Fin n → Bool,
        ((if h : i = (fun _ => false) then (InputOperation.constant 0 : InputOperation (NonunitIndex n) (Fin 1))
          else .add ⟨i, h⟩ ⟨i, h⟩).emit (.inl i : (Fin n → Bool) ⊕ Fin 0)).fineCost (fun _ => (0 : R)) =
          if i = (fun _ => false) then 0 else 1 := by
      intro i
      by_cases hi : i = (fun _ => false) <;>
        simp [hi, InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
          Instruction.additions, Instruction.fineFixedScalarProducts]
    rw [Finset.sum_congr rfl (fun i _ => h i), indicator_sum]
    simp

theorem conjugation_program_counts : Statements.ConjugationProgramCounts (R := R) := by
  intro n
  constructor
  · intro x
    rw [conjugationProgram, tabulate_program_correct _ _ _ x]
    beta_reduce
    funext i
    rw [conjugate_coordinates]
    by_cases hi : i = (fun _ => false) <;> simp [hi, InputOperation.eval]
  · rw [conjugationProgram, (fine_tabulate_program_counts _ _ _).2]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = (fun _ => false) <;>
      simp [hi, InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
        Instruction.additions, Instruction.fineFixedScalarProducts,
        (fine_scalar_values (R := R)).2.2.1]

theorem norm_program_counts : Statements.NormProgramCounts (R := R) := by
  intro n
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := (by simp)
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_⟩
  · intro x
    funext o
    rw [normProgram, compose_program_correct _ _ x]
    beta_reduce
    rw [copy_sum_program_correct _ _, tabulate_program_correct _ _ _ x, norm_sum_squares]
    beta_reduce
    simp [InputOperation.eval, Finset.sum_map_toList]
  · rw [normProgram, (compose_program_counts _ _).2.1, (copy_sum_program_counts _).1,
      (tabulate_program_counts _ _ _).2.1]
    simp [InputOperation.variableProducts, hcard]
  · rw [normProgram, (fine_compose_program_counts _ _).1, (copy_sum_program_counts _).2.2.2.1,
      (fine_tabulate_program_counts _ _ _).2]
    simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
      Instruction.additions, Instruction.fineFixedScalarProducts, hcard]
    omega

theorem squaring_program_counts : Statements.SquaringProgramCounts (R := R) := by
  intro n
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := (by simp)
  have hnon : Fintype.card (NonunitIndex n) = 2 ^ n - 1 := nonunit_index_card n
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  constructor
  · intro x
    have hA : (squaringSignProgram (R := R) n).run x = fun j =>
        if j.1 = true ∧ j.2 ≠ (fun _ => false) then -x j.2 else x j.2 := by
      rw [squaringSignProgram, tabulate_program_correct _ _ _ x]
      beta_reduce
      funext j
      by_cases h : j.1 = true ∧ j.2 ≠ (fun _ => false) <;> simp [h, InputOperation.eval]
    have hB : ∀ u, (squaringProductProgram (R := R) n).run u = fun o => match o with
        | .inl i => u (false, i) * u (true, i)
        | .inr (.inl _) => u (false, fun _ => false) + u (false, fun _ => false)
        | .inr (.inr i) => u (false, i) := by
      intro u
      rw [squaringProductProgram, tabulate_program_correct _ _ _ u]
      beta_reduce
      funext o
      rcases o with i | _ | i <;> rfl
    have hC : ∀ v, (squaringCombineProgram (R := R) n).run v = Sum.elim
        (fun _ => ∑ i, v (.inl i)) (fun i => v (.inr (.inl ())) * v (.inr (.inr i.val))) := by
      intro v
      rw [squaringCombineProgram, join_program_correct _ _ v]
      beta_reduce
      rw [copy_sum_program_correct _ v, tabulate_program_correct _ _ _ v]
      beta_reduce
      congr 1
      funext _
      simp [Finset.sum_map_toList]
    have hD : ∀ w, (squaringOutputProgram (R := R) n).run w = fun i =>
        if h : i = (fun _ => false) then w (.inl ()) else w (.inr ⟨i, h⟩) := by
      intro w
      rw [squaringOutputProgram, tabulate_program_correct _ _ _ w]
      beta_reduce
      funext i
      by_cases h : i = (fun _ => false) <;> simp [h, InputOperation.eval]
    rw [squaringProgram, compose_program_correct _ _ x]
    beta_reduce
    rw [compose_program_correct _ _ x]
    beta_reduce
    rw [compose_program_correct _ _ x]
    beta_reduce
    rw [hA, hB, hC, hD, square_formula]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, scalar_coordinate_formula, norm_sum_squares]
    by_cases hi : i = (fun _ => false)
    · subst hi
      simp only [dite_true, ite_true, Sum.elim_inl, CayleyDickson.realPart, Bool.false_eq_true,
        false_and, ite_false, true_and]
      rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.sum_eq_single (fun _ => false)]
      · simp only [ne_eq, not_true_eq_false, ite_false]
        ring
      · intro j _ hj
        simp [hj]
      · simp
    · simp only [hi, dite_false, ite_false, Sum.elim_inr, CayleyDickson.realPart, Bool.false_eq_true,
        false_and, sub_zero]
      ring
  · have hA : (squaringSignProgram (R := R) n).fineCost = 0 := by
      rw [squaringSignProgram, (fine_tabulate_program_counts _ _ _).2]
      apply Finset.sum_eq_zero
      rintro ⟨b, i⟩ _
      by_cases h : b = true ∧ i ≠ (fun _ => false) <;>
        simp [h, InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
          Instruction.additions, Instruction.fineFixedScalarProducts,
          (fine_scalar_values (R := R)).2.2.1]
    have hB : (squaringProductProgram (R := R) n).fineCost = 2 ^ n + 1 := by
      rw [squaringProductProgram, (fine_tabulate_program_counts _ _ _).2, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
        Instruction.additions, Instruction.fineFixedScalarProducts, hcard]
    have hC : (squaringCombineProgram (R := R) n).fineCost = 2 * (2 ^ n - 1) := by
      rw [squaringCombineProgram, (fine_join_program_counts _ _).1,
        (copy_sum_program_counts _).2.2.2.1, (fine_tabulate_program_counts _ _ _).2]
      simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
        Instruction.additions, Instruction.fineFixedScalarProducts, hcard, hnon]
      omega
    have hD : (squaringOutputProgram (R := R) n).fineCost = 0 := by
      rw [squaringOutputProgram, (fine_tabulate_program_counts _ _ _).2]
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : i = (fun _ => false) <;>
        simp [h, InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
          Instruction.additions, Instruction.fineFixedScalarProducts]
    rw [squaringProgram, (fine_compose_program_counts _ _).1, (fine_compose_program_counts _ _).1,
      (fine_compose_program_counts _ _).1, hA, hB, hC, hD]
    omega

theorem commutator_program_counts : Statements.CommutatorProgramCounts (R := R) := by
  intro n p hp
  constructor
  · intro input
    have hx := (imaginary_array_program_counts (R := R) false n).1 input
    have hy := (imaginary_array_program_counts (R := R) true n).1 input
    rw [commutatorProgram, compose_program_correct _ _ input]
    beta_reduce
    rw [(binary_call_counts p _ _).1 input, (double_imaginary_program_counts n).1 _, hp _]
    beta_reduce
    simp only [hx, hy, Bool.false_eq_true, ite_false, ite_true]
    rw [commutator_imaginary_product]
  · rw [commutatorProgram, (fine_compose_program_counts _ _).1, (binary_call_counts p _ _).2,
      (imaginary_array_program_counts (R := R) false n).2,
      (imaginary_array_program_counts (R := R) true n).2,
      (double_imaginary_program_counts (R := R) n).2]
    omega

theorem kernel_commutator_program_counts (half : R) :
    Statements.KernelCommutatorProgramCounts half := by
  intro hhalf n k hk
  constructor
  · intro input
    have hrun : (selectProgram k Subtype.val id).run input =
        k.run (fun j => input (j.1, j.2.val)) := by
      funext o
      rw [select_program_correct k Subtype.val id input]
      rfl
    rw [kernelCommutatorProgram, compose_program_correct _ _ input]
    beta_reduce
    rw [(double_insert_program_counts n).1 _]
    beta_reduce
    rw [hrun, hk, commutator_alternating half hhalf]
    rfl
  · rw [kernelCommutatorProgram, (fine_compose_program_counts _ _).1,
      (fine_select_program_counts k Subtype.val id).1, (double_insert_program_counts (R := R) n).2]

theorem associator_program_counts : Statements.AssociatorProgramCounts (R := R) := by
  intro n p hp
  have hsel : ∀ (j : Fin 3) (input : Fin 3 × (Fin n → Bool) → R),
      (selectArrayProgram (R := R) j (Fin n → Bool)).run input = fun i => input (j, i) :=
    fun j input => (select_array_program_counts j _).1 input
  have hsub : ∀ u : Bool × (Fin n → Bool) → R,
      (pointwiseSubtractProgram R (Fin n → Bool)).run u = fun i => u (false, i) - u (true, i) :=
    fun u => (pointwise_programs (R := R) (ι := Fin n → Bool)).2.1 u
  constructor
  · intro input
    have e := fun (a b : Program R (Fin 3 × (Fin n → Bool)) (Fin n → Bool)) =>
      (binary_call_counts (R := R) p a b).1 input
    have es := fun (a b : Program R (Fin 3 × (Fin n → Bool)) (Fin n → Bool)) =>
      (binary_call_counts (R := R) (pointwiseSubtractProgram R (Fin n → Bool)) a b).1 input
    rw [associatorProgram, es, e, e, e, e, hsub, hp, hp, hp, hp]
    simp only [hsel, Bool.false_eq_true, ite_false, ite_true]
    rfl
  · have f := fun (q : Program R (Bool × (Fin n → Bool)) (Fin n → Bool))
        (a b : Program R (Fin 3 × (Fin n → Bool)) (Fin n → Bool)) =>
      (binary_call_counts (R := R) q a b).2
    have hs : ∀ j : Fin 3, (selectArrayProgram (R := R) j (Fin n → Bool)).fineCost = 0 :=
      fun j => (select_array_program_counts j _).2
    have hsubc : (pointwiseSubtractProgram R (Fin n → Bool)).fineCost = 2 ^ n := by
      rw [pointwiseSubtractProgram, (fine_tabulate_program_counts _ _ _).2]
      simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
        Instruction.additions, Instruction.fineFixedScalarProducts]
    rw [associatorProgram, f, f, f, f, f, hsubc]
    simp only [hs]
    ring

end MachineProofs.CayleyDicksonOperations.Proofs

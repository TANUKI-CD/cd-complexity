module

public import specs.CayleyDicksonOperations.Loop
public import proofs.CayleyDicksonOperations.Operations
public import proofs.CayleyDicksonOperations.Ranks
public import proofs.LoopAlgebras.AlgorithmResources
public import proofs.LoopAlgebras.BilinearComplexity
public import proofs.LoopAlgebras.HadamardSchedule
public import proofs.LoopAlgebras.Hadamard
public import proofs.LoopAlgebras.Kernel
public import proofs.LoopAlgebras.Basic
public import proofs.LoopAlgebras.Decomposition
public import proofs.LoopAlgebras.BasisAlgebra
public import proofs.LoopAlgebras.SignedBasis
public import Mathlib.Tactic

/-! Proofs of the propositions stated in `specs/CayleyDicksonOperations/Loop.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDicksonOperations.Proofs

open Arithmetic Arithmetic.Proofs CayleyDickson CayleyDickson.Proofs LoopAlgebras
universe u
variable {R : Type u} [CommRing R]

theorem xor_product_commutative : Statements.XorProductCommutative (R := R) := by
  intro n x y
  funext k
  simp only [xorProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [LoopAlgebras.Proofs.xor_commutative n b a, mul_comm]

theorem xor_product_associative (half : R) : Statements.XorProductAssociative half := by
  intro hhalf n x y z
  have hinj : ∀ w w' : Coordinates R n, hadamard n w = hadamard n w' → w = w' := by
    intro w w' h
    have h2 := congrArg (hadamard n) h
    rw [LoopAlgebras.Proofs.hadamard_square, LoopAlgebras.Proofs.hadamard_square] at h2
    have h3 := congrArg (fun v => (half ^ n) • v) h2
    simp only [smul_smul, ← mul_pow, hhalf, one_pow, one_smul] at h3
    exact h3
  apply hinj
  rw [LoopAlgebras.Proofs.hadamard_convolution, LoopAlgebras.Proofs.hadamard_convolution,
    LoopAlgebras.Proofs.hadamard_convolution, LoopAlgebras.Proofs.hadamard_convolution]
  funext i
  simp only [coordinateProduct, mul_assoc]

theorem loop_commutator_decomposition (half : R) : Statements.LoopCommutatorDecomposition half := by
  intro hhalf n x y
  have h1 := LoopAlgebras.Proofs.decomposition_multiplicative (R := R) n x y
  have h2 := LoopAlgebras.Proofs.decomposition_multiplicative (R := R) n y x
  have hq : quotientCoordinates (loopCommutator n x y) = 0 := by
    have hsub : quotientCoordinates (loopCommutator n x y) =
        quotientCoordinates (loopProduct n x y) - quotientCoordinates (loopProduct n y x) := by
      funext p; simp only [quotientCoordinates, loopCommutator, Pi.sub_apply]; ring
    rw [hsub, h1.1, h2.1, xor_product_commutative n (quotientCoordinates y), sub_self]
  have he : evaluationCoordinates (loopCommutator n x y) =
      cdCommutator n (evaluationCoordinates x) (evaluationCoordinates y) := by
    have hsub : evaluationCoordinates (loopCommutator n x y) =
        evaluationCoordinates (loopProduct n x y) - evaluationCoordinates (loopProduct n y x) := by
      funext p; simp only [evaluationCoordinates, loopCommutator, Pi.sub_apply]; ring
    rw [hsub, h1.2, h2.2]
    rfl
  rw [← (LoopAlgebras.Proofs.decomposition_inverse half hhalf n).1 (loopCommutator n x y), hq, he]

theorem loop_associator_decomposition (half : R) : Statements.LoopAssociatorDecomposition half := by
  intro hhalf n x y z
  have hxy := LoopAlgebras.Proofs.decomposition_multiplicative (R := R) n x y
  have hyz := LoopAlgebras.Proofs.decomposition_multiplicative (R := R) n y z
  have hl := LoopAlgebras.Proofs.decomposition_multiplicative (R := R) n (loopProduct n x y) z
  have hr := LoopAlgebras.Proofs.decomposition_multiplicative (R := R) n x (loopProduct n y z)
  have hq : quotientCoordinates (loopAssociator n x y z) = 0 := by
    have hsub : quotientCoordinates (loopAssociator n x y z) =
        quotientCoordinates (loopProduct n (loopProduct n x y) z) -
          quotientCoordinates (loopProduct n x (loopProduct n y z)) := by
      funext p; simp only [quotientCoordinates, loopAssociator, Pi.sub_apply]; ring
    rw [hsub, hl.1, hr.1, hxy.1, hyz.1, xor_product_associative half hhalf, sub_self]
  have he : evaluationCoordinates (loopAssociator n x y z) =
      cdAssociator n (evaluationCoordinates x) (evaluationCoordinates y) (evaluationCoordinates z) := by
    have hsub : evaluationCoordinates (loopAssociator n x y z) =
        evaluationCoordinates (loopProduct n (loopProduct n x y) z) -
          evaluationCoordinates (loopProduct n x (loopProduct n y z)) := by
      funext p; simp only [evaluationCoordinates, loopAssociator, Pi.sub_apply]; ring
    rw [hsub, hl.2, hr.2, hxy.2, hyz.2]
    rfl
  rw [← (LoopAlgebras.Proofs.decomposition_inverse half hhalf n).1 (loopAssociator n x y z), hq, he]

theorem loop_square_decomposition (half : R) : Statements.LoopSquareDecomposition half := by
  intro hhalf n x
  have h := LoopAlgebras.Proofs.decomposition_multiplicative (R := R) n x x
  rw [← (LoopAlgebras.Proofs.decomposition_inverse half hhalf n).1 (loopSquare n x)]
  simp only [loopSquare, h.1, h.2]
  rfl

theorem loop_commutator_program_counts (half : R) : Statements.LoopCommutatorProgramCounts half := by
  intro hhalf n p hp
  have hE : ∀ input : Bool × SignedIndex n → R, (loopImaginaryDifferenceProgram (R := R) n).run input =
      fun j => imaginaryPart (evaluationCoordinates (fun a => input (j.1, a))) j.2 := by
    intro input
    rw [loopImaginaryDifferenceProgram, tabulate_program_correct _ _ _ input]
    beta_reduce
    funext j
    rw [imaginary_coordinate_formula]
    by_cases h : j.2 = (fun _ => false) <;> simp [h, InputOperation.eval, evaluationCoordinates]
  have hS : ∀ w : (Fin n → Bool) → R, (loopSpreadProgram (R := R) n).run w =
      fun j => if j.1 then -imaginaryPart w j.2 else imaginaryPart w j.2 := by
    intro w
    rw [loopSpreadProgram, tabulate_program_correct _ _ _ w]
    beta_reduce
    funext j
    rcases j with ⟨s, q⟩
    rw [imaginary_coordinate_formula]
    by_cases h : q = (fun _ => false) <;> cases s <;> simp [h, InputOperation.eval]
  have hjoin : ∀ v : Coordinates R n,
      joinCoordinates half 0 ((2 : R) • v) = fun j => if j.1 then -v j.2 else v j.2 := by
    intro v
    funext j
    rcases j with ⟨s, q⟩
    cases s
    · show half * (0 + 2 * v q) = v q
      linear_combination (v q) * hhalf
    · show half * (0 - 2 * v q) = -v q
      linear_combination (-(v q)) * hhalf
  constructor
  · intro input
    rw [loopCommutatorProgram, compose_program_correct _ _ input]
    beta_reduce
    rw [compose_program_correct _ _ input]
    beta_reduce
    rw [hS, hp _, hE, loop_commutator_decomposition half hhalf, commutator_imaginary_product, hjoin]
  · have hEc : (loopImaginaryDifferenceProgram (R := R) n).fineCost = 2 * (2 ^ n - 1) := by
      rw [loopImaginaryDifferenceProgram, (fine_tabulate_program_counts _ _ _).2,
        Fintype.sum_prod_type]
      have h : ∀ (b : Bool) (q : Fin n → Bool),
          ((if q = (fun _ => false) then (InputOperation.constant 0 :
              InputOperation (Bool × SignedIndex n) (Fin 1))
            else .subtract (b, (false, q)) (b, (true, q))).emit
            (.inl (b, q) : (Bool × (Fin n → Bool)) ⊕ Fin 0)).fineCost (fun _ => (0 : R)) =
          if q = (fun _ => false) then 0 else 1 := by
        intro b q
        by_cases hq : q = (fun _ => false) <;>
          simp [hq, InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
            Instruction.additions, Instruction.fineFixedScalarProducts]
      simp only [h, indicator_sum, Fintype.sum_bool]
      simp
      ring
    have hSc : (loopSpreadProgram (R := R) n).fineCost = 0 := by
      rw [loopSpreadProgram, (fine_tabulate_program_counts _ _ _).2]
      apply Finset.sum_eq_zero
      rintro ⟨s, q⟩ _
      by_cases hq : q = (fun _ => false) <;> cases s <;>
        simp [hq, InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
          Instruction.additions, Instruction.fineFixedScalarProducts,
          (fine_scalar_values (R := R)).2.2.1]
    rw [loopCommutatorProgram, (fine_compose_program_counts _ _).1,
      (fine_compose_program_counts _ _).1, hEc, hSc]
    ring

theorem loop_kernel_commutator_program_counts (half : R) :
    Statements.LoopKernelCommutatorProgramCounts half := by
  intro hhalf n k hk
  have hE : ∀ input : Bool × SignedIndex n → R, (loopNonunitDifferenceProgram (R := R) n).run input =
      fun j => evaluationCoordinates (fun a => input (j.1, a)) j.2.val := by
    intro input
    rw [loopNonunitDifferenceProgram, tabulate_program_correct _ _ _ input]
    beta_reduce
    funext j
    simp [InputOperation.eval, evaluationCoordinates]
  have hS : ∀ z : NonunitIndex n → R, (loopNonunitSpreadProgram (R := R) n).run z =
      fun j => if j.1 then -insertNonunit n z j.2 else insertNonunit n z j.2 := by
    intro z
    rw [loopNonunitSpreadProgram, tabulate_program_correct _ _ _ z]
    beta_reduce
    funext j
    rcases j with ⟨s, q⟩
    by_cases h : q = (fun _ => false) <;> cases s <;> simp [h, InputOperation.eval, insertNonunit]
  have hjoin : ∀ v : Coordinates R n,
      joinCoordinates half 0 ((2 : R) • v) = fun j => if j.1 then -v j.2 else v j.2 := by
    intro v
    funext j
    rcases j with ⟨s, q⟩
    cases s
    · show half * (0 + 2 * v q) = v q
      linear_combination (v q) * hhalf
    · show half * (0 - 2 * v q) = -v q
      linear_combination (-(v q)) * hhalf
  have hval : ∀ input, insertNonunit n (k.run ((loopNonunitDifferenceProgram (R := R) n).run input)) =
      alternating (fun _ => (-1 : R)) half n
        (insertNonunit n (restrictNonunit n (evaluationCoordinates (fun a => input (false, a)))))
        (insertNonunit n (restrictNonunit n (evaluationCoordinates (fun a => input (true, a))))) := by
    intro input
    rw [hk, hE]
    rfl
  constructor
  · intro input
    rw [loopKernelCommutatorProgram, compose_program_correct _ _ input]
    beta_reduce
    rw [compose_program_correct _ _ input]
    beta_reduce
    rw [hS, hval, loop_commutator_decomposition half hhalf, commutator_alternating half hhalf, hjoin]
  · have hEc : (loopNonunitDifferenceProgram (R := R) n).fineCost = 2 * (2 ^ n - 1) := by
      rw [loopNonunitDifferenceProgram, (fine_tabulate_program_counts _ _ _).2]
      simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
        Instruction.additions, Instruction.fineFixedScalarProducts]
    have hSc : (loopNonunitSpreadProgram (R := R) n).fineCost = 0 := by
      rw [loopNonunitSpreadProgram, (fine_tabulate_program_counts _ _ _).2]
      apply Finset.sum_eq_zero
      rintro ⟨s, q⟩ _
      by_cases hq : q = (fun _ => false) <;> cases s <;>
        simp [hq, InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
          Instruction.additions, Instruction.fineFixedScalarProducts,
          (fine_scalar_values (R := R)).2.2.1]
    rw [loopKernelCommutatorProgram, (fine_compose_program_counts _ _).1,
      (fine_compose_program_counts _ _).1, hEc, hSc]
    ring

theorem loop_associator_program_counts (half : R) : Statements.LoopAssociatorProgramCounts half := by
  intro hhalf n p hp
  have hE : ∀ input : Fin 3 × SignedIndex n → R, (loopTripleDifferenceProgram (R := R) n).run input =
      fun j => evaluationCoordinates (fun a => input (j.1, a)) j.2 := by
    intro input
    rw [loopTripleDifferenceProgram, tabulate_program_correct _ _ _ input]
    beta_reduce
    funext j
    simp [InputOperation.eval, evaluationCoordinates]
  have hscale : ∀ (c : R) (w : (Fin n → Bool) → R), (scaleProgram n c).run w = c • w := by
    intro c w
    rw [scaleProgram, tabulate_program_correct _ _ _ w]
    beta_reduce
    funext i
    simp [InputOperation.eval]
  have hS : ∀ w : (Fin n → Bool) → R, (loopFullSpreadProgram (R := R) n).run w =
      fun j => if j.1 then -w j.2 else w j.2 := by
    intro w
    rw [loopFullSpreadProgram, tabulate_program_correct _ _ _ w]
    beta_reduce
    funext j
    rcases j with ⟨s, q⟩
    cases s <;> simp [InputOperation.eval]
  have hjoin : ∀ v : Coordinates R n,
      joinCoordinates half 0 v = fun j => if j.1 then -(half • v) j.2 else (half • v) j.2 := by
    intro v
    funext j
    rcases j with ⟨s, q⟩
    cases s
    · show half * (0 + v q) = half * v q
      ring
    · show half * (0 - v q) = -(half * v q)
      ring
  have ha := associator_program_counts n p hp
  constructor
  · intro input
    rw [loopAssociatorProgram, compose_program_correct _ _ input]
    beta_reduce
    rw [compose_program_correct _ _ input]
    beta_reduce
    rw [compose_program_correct _ _ input]
    beta_reduce
    rw [hS, hscale, ha.1, hE, loop_associator_decomposition half hhalf, hjoin]
  · have hEc : (loopTripleDifferenceProgram (R := R) n).fineCost = 3 * 2 ^ n := by
      rw [loopTripleDifferenceProgram, (fine_tabulate_program_counts _ _ _).2]
      simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
        Instruction.additions, Instruction.fineFixedScalarProducts]
    have hsc : (scaleProgram (R := R) n half).fineCost = 2 ^ n * fineScalarCost half := by
      rw [scaleProgram, (fine_tabulate_program_counts _ _ _).2]
      simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
        Instruction.additions, Instruction.fineFixedScalarProducts]
    have hSc : (loopFullSpreadProgram (R := R) n).fineCost = 0 := by
      rw [loopFullSpreadProgram, (fine_tabulate_program_counts _ _ _).2]
      apply Finset.sum_eq_zero
      rintro ⟨s, q⟩ _
      cases s <;>
        simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
          Instruction.additions, Instruction.fineFixedScalarProducts,
          (fine_scalar_values (R := R)).2.2.1]
    rw [loopAssociatorProgram, (fine_compose_program_counts _ _).1,
      (fine_compose_program_counts _ _).1, (fine_compose_program_counts _ _).1, hEc, ha.2, hsc, hSc]
    ring

set_option maxHeartbeats 1000000 in
theorem loop_squaring_program_counts (half : R) : Statements.LoopSquaringProgramCounts half := by
  intro hhalf n
  have hscale : ∀ (c : R) (w : (Fin n → Bool) → R), (scaleProgram n c).run w = c • w := by
    intro c w
    rw [scaleProgram, tabulate_program_correct _ _ _ w]
    beta_reduce
    funext i
    simp [InputOperation.eval]
  have hpair : ∀ (side : Bool) (u : Bool × (Fin n → Bool) → R),
      (pairComponentProgram (R := R) side n).run u = fun i => u (side, i) := by
    intro side u
    rw [pairComponentProgram, tabulate_program_correct _ _ _ u]
    rfl
  have hsq : ∀ w : (Fin n → Bool) → R, (pointwiseSquareProgram (R := R) n).run w =
      coordinateProduct n w w := by
    intro w
    rw [pointwiseSquareProgram, tabulate_program_correct _ _ _ w]
    rfl
  have hhad : ∀ w : (Fin n → Bool) → R, (hadProgram R n).run w = hadamard n w :=
    fun w => (LoopAlgebras.Proofs.had_program_correct (R := R) n).1 w
  have hsplit : ∀ x : LoopCoordinates R n, (loopSplitProgram (R := R) n).run x =
      fun j => if j.1 then evaluationCoordinates x j.2 else quotientCoordinates x j.2 := by
    intro x
    rw [loopSplitProgram, tabulate_program_correct _ _ _ x]
    beta_reduce
    funext j
    rcases j with ⟨s, q⟩
    cases s <;> simp [InputOperation.eval, evaluationCoordinates, quotientCoordinates]
  have hG : ∀ u : Bool × (Fin n → Bool) → R, (loopGroupSquareProgram half n).run u =
      half • xorProduct n (fun i => u (false, i)) (fun i => u (false, i)) := by
    intro u
    rw [loopGroupSquareProgram, compose_program_correct _ _ u]
    beta_reduce
    rw [compose_program_correct _ _ u]
    beta_reduce
    rw [compose_program_correct _ _ u]
    beta_reduce
    rw [compose_program_correct _ _ u]
    beta_reduce
    rw [hscale, hhad, hsq, hhad, hpair,
      ← LoopAlgebras.Proofs.hadamard_product_correct half hhalf n, hadamardProduct, smul_smul,
      pow_succ, mul_comm]
  have hA : ∀ u : Bool × (Fin n → Bool) → R, (loopAlgebraSquareProgram half n).run u =
      half • cdSquare n (fun i => u (true, i)) := by
    intro u
    rw [loopAlgebraSquareProgram, compose_program_correct _ _ u]
    beta_reduce
    rw [compose_program_correct _ _ u]
    beta_reduce
    rw [hscale, (squaring_program_counts n).1, hpair]
  have hC : ∀ w : (Fin n → Bool) ⊕ (Fin n → Bool) → R, (loopCombineProgram (R := R) n).run w =
      fun j => if j.1 then w (.inl j.2) - w (.inr j.2) else w (.inl j.2) + w (.inr j.2) := by
    intro w
    rw [loopCombineProgram, tabulate_program_correct _ _ _ w]
    beta_reduce
    funext j
    rcases j with ⟨s, q⟩
    cases s <;> simp [InputOperation.eval]
  have hNpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  constructor
  · intro x
    rw [loopSquaringProgram, compose_program_correct _ _ x]
    beta_reduce
    rw [compose_program_correct _ _ x]
    beta_reduce
    rw [hC, join_program_correct _ _ _, hsplit, loop_square_decomposition half hhalf]
    beta_reduce
    rw [hG, hA]
    funext j
    rcases j with ⟨s, q⟩
    cases s
    · simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true,
        ite_false, ite_true, joinCoordinates]
      ring
    · simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true,
        ite_false, ite_true, joinCoordinates]
      ring
  · have hsplitc : (loopSplitProgram (R := R) n).fineCost = 2 * 2 ^ n := by
      rw [loopSplitProgram, (fine_tabulate_program_counts _ _ _).2]
      calc _ = ∑ _j : Bool × (Fin n → Bool), 1 := Finset.sum_congr rfl (fun j _ => by
            rcases j with ⟨s, q⟩
            cases s <;> simp [InputOperation.emit, Instruction.fineCost,
              Instruction.variableProducts, Instruction.additions,
              Instruction.fineFixedScalarProducts])
        _ = 2 * 2 ^ n := by simp
    have hpairc : ∀ side : Bool, (pairComponentProgram (R := R) side n).fineCost = 0 := by
      intro side
      rw [pairComponentProgram, (fine_tabulate_program_counts _ _ _).2]
      simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
        Instruction.additions, Instruction.fineFixedScalarProducts]
    have hsqc : (pointwiseSquareProgram (R := R) n).fineCost = 2 ^ n := by
      rw [pointwiseSquareProgram, (fine_tabulate_program_counts _ _ _).2]
      simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
        Instruction.additions, Instruction.fineFixedScalarProducts]
    have hscalec : ∀ c : R, (scaleProgram (R := R) n c).fineCost ≤ 2 ^ n := by
      intro c
      rw [scaleProgram, (fine_tabulate_program_counts _ _ _).2]
      simp only [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
        Instruction.additions, Instruction.fineFixedScalarProducts, zero_add]
      calc ∑ _i : Fin n → Bool, fineScalarCost c ≤ ∑ _i : Fin n → Bool, 1 :=
            Finset.sum_le_sum (fun _ _ => fine_scalar_cost_bound c)
        _ = 2 ^ n := by simp
    have hhadc : (hadProgram R n).fineCost ≤ n * 2 ^ n :=
      ((fine_program_counts (hadProgram R n)).2.2).trans
        (LoopAlgebras.Proofs.had_program_correct (R := R) n).2.1.le
    have hcombc : (loopCombineProgram (R := R) n).fineCost = 2 * 2 ^ n := by
      rw [loopCombineProgram, (fine_tabulate_program_counts _ _ _).2]
      calc _ = ∑ _j : Bool × (Fin n → Bool), 1 := Finset.sum_congr rfl (fun j _ => by
            rcases j with ⟨s, q⟩
            cases s <;> simp [InputOperation.emit, Instruction.fineCost,
              Instruction.variableProducts, Instruction.additions,
              Instruction.fineFixedScalarProducts])
        _ = 2 * 2 ^ n := by simp
    have hGc : (loopGroupSquareProgram half n).fineCost ≤ 2 * n * 2 ^ n + 2 * 2 ^ n := by
      rw [loopGroupSquareProgram, (fine_compose_program_counts _ _).1,
        (fine_compose_program_counts _ _).1, (fine_compose_program_counts _ _).1,
        (fine_compose_program_counts _ _).1, hpairc, hsqc]
      have := hscalec (half ^ (n + 1))
      nlinarith
    have hAc : (loopAlgebraSquareProgram half n).fineCost ≤ 4 * 2 ^ n - 1 := by
      rw [loopAlgebraSquareProgram, (fine_compose_program_counts _ _).1,
        (fine_compose_program_counts _ _).1, hpairc, (squaring_program_counts n).2]
      have := hscalec half
      omega
    rw [loopSquaringProgram, (fine_compose_program_counts _ _).1,
      (fine_compose_program_counts _ _).1, (fine_join_program_counts _ _).1, hsplitc, hcombc]
    have : (2 * n + 10) * 2 ^ n = 2 * n * 2 ^ n + 10 * 2 ^ n := by ring
    omega

theorem real_loop_commutator_operations : Statements.RealLoopCommutatorOperations := by
  obtain ⟨choices⟩ := standard_complex_kernel_choices_exist
  have hk : ∀ n : ℕ, ∀ input, insertNonunit n ((standardRealKernelProgram choices n).run input) =
      alternating (fun _ => (-1 : ℝ)) (1 / 2) n
        (insertNonunit n (fun i => input (false, i))) (insertNonunit n (fun i => input (true, i))) :=
    fun n input => standard_real_kernel_program_alternating choices n input
  have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  have hc := fun n => loop_kernel_commutator_program_counts (1 / 2 : ℝ) hhalf n
    (standardRealKernelProgram choices n) (hk n)
  have hs := standard_real_kernel_small_counts choices
  refine ⟨⟨_, (hc 2).1, ?_⟩, ⟨_, (hc 3).1, ?_⟩, fun n hn => ⟨_, (hc n).1, ?_⟩⟩
  · rw [(hc 2).2, hs.2.2.2.1]
    all_goals norm_num
  · rw [(hc 3).2, hs.2.2.2.2.2.2.2.2.1]
    all_goals norm_num
  · rw [(hc n).2, real_kernel_fine_cost choices n hn]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h2 : (2 : ℕ) ^ (m + 4) = 16 * 2 ^ m := by rw [pow_add]; ring
    have hsub1 : 240 * (m + 4) - 679 = 240 * m + 281 := Nat.sub_eq_of_eq_add (by ring)
    have hsub2 : 240 * (m + 4) - 647 = 240 * m + 313 := Nat.sub_eq_of_eq_add (by ring)
    rw [hsub1, hsub2, h2]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have : (240 * m + 281) * 2 ^ m + 45 + 2 * (16 * 2 ^ m - 1) =
        (240 * m + 313) * 2 ^ m + 43 := by
      zify [show 1 ≤ 16 * 2 ^ m by omega]
      ring
    exact this.le

theorem real_loop_associator_operations : Statements.RealLoopAssociatorOperations := by
  obtain ⟨choices⟩ := standard_complex_kernel_choices_exist
  have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  have hc := fun n => loop_associator_program_counts (1 / 2 : ℝ) hhalf n
    (standardMultiplicationProgram choices n) (standard_multiplication_correct choices n)
  have hs := standard_multiplication_small_counts choices
  have hf : fineScalarCost (1 / 2 : ℝ) ≤ 1 := fine_scalar_cost_bound _
  refine ⟨⟨_, (hc 3).1, ?_⟩, fun n hn => ⟨_, (hc n).1, ?_⟩⟩
  · rw [(hc 3).2, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    norm_num
    omega
  · rw [(hc n).2]
    have hm := (standard_multiplication_closed_counts choices n hn).2.2.2
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [Nat.add_sub_cancel] at hm ⊢
    have hsub : 960 * (m + 4) - 2252 = 960 * m + 1588 := Nat.sub_eq_of_eq_add (by ring)
    rw [hsub]
    have h2 : (2 : ℕ) ^ (m + 4) = 16 * 2 ^ m := by rw [pow_add]; ring
    rw [h2]
    have hm' : ((standardMultiplicationProgram choices (m + 4)).fineCost : ℤ) =
        (240 * m + 377) * 2 ^ m + 40 := by push_cast at hm ⊢; linear_combination hm
    have hle : 16 * 2 ^ m * fineScalarCost (1 / 2 : ℝ) ≤ 16 * 2 ^ m := by
      calc 16 * 2 ^ m * fineScalarCost (1 / 2 : ℝ) ≤ 16 * 2 ^ m * 1 := Nat.mul_le_mul_left _ hf
        _ = 16 * 2 ^ m := by ring
    have heq : ((4 * (standardMultiplicationProgram choices (m + 4)).fineCost + 4 * (16 * 2 ^ m) +
        16 * 2 ^ m : ℕ) : ℤ) = (((960 * m + 1588) * 2 ^ m + 160 : ℕ) : ℤ) := by
      push_cast
      rw [hm']
      ring
    have heq' := Nat.cast_inj.mp heq
    omega

theorem loop_operations_quasilinear : Statements.LoopOperationsQuasilinear (R := R) := by
  intro htwo
  obtain ⟨u, hu⟩ := htwo
  have hhalf : (↑u⁻¹ : R) * 2 = 1 := by rw [← hu]; exact u.inv_mul
  obtain ⟨C, _, h⟩ := LoopAlgebras.Proofs.standard_scalar_schedules (R := R) ⟨u, hu⟩
  refine ⟨4 * C + 5, fun n hn => ?_⟩
  obtain ⟨p, hp, _, hcost, _⟩ := h n hn
  have hfine := (fine_program_counts p).2.2
  have hpc : p.fineCost ≤ C * n * 2 ^ n := hfine.trans hcost
  have h1 : 2 ^ n ≤ n * 2 ^ n := Nat.le_mul_of_pos_left _ hn
  have hcomm := loop_commutator_program_counts (↑u⁻¹ : R) hhalf n p hp
  have hassoc := loop_associator_program_counts (↑u⁻¹ : R) hhalf n p hp
  have hf : fineScalarCost (↑u⁻¹ : R) ≤ 1 := fine_scalar_cost_bound _
  have hf' : 2 ^ n * fineScalarCost (↑u⁻¹ : R) ≤ 2 ^ n := by
    calc 2 ^ n * fineScalarCost (↑u⁻¹ : R) ≤ 2 ^ n * 1 := Nat.mul_le_mul_left _ hf
      _ = 2 ^ n := by ring
  have hC : (4 * C + 5) * n * 2 ^ n = 4 * (C * n * 2 ^ n) + 5 * (n * 2 ^ n) := by ring
  refine ⟨⟨_, hcomm.1, ?_⟩, ⟨_, hassoc.1, ?_⟩⟩
  · rw [hcomm.2, hC]
    have : C * n * 2 ^ n ≤ 4 * (C * n * 2 ^ n) := by omega
    omega
  · rw [hassoc.2, hC]
    omega

theorem loop_squaring_operations : Statements.LoopSquaringOperations (R := R) := by
  intro htwo n
  obtain ⟨u, hu⟩ := htwo
  have hhalf : (↑u⁻¹ : R) * 2 = 1 := by rw [← hu]; exact u.inv_mul
  have h := loop_squaring_program_counts (↑u⁻¹ : R) hhalf n
  exact ⟨_, h.1, h.2⟩

theorem loop_multiplication_tensor_rank_iff : Statements.LoopMultiplicationTensorRankIff (R := R) := by
  intro n r
  let f : LoopCoordinates R n →ₗ[R] LoopCoordinates R n →ₗ[R] LoopCoordinates R n :=
    LinearMap.mk₂ R (loopProduct n) (fun x y z => (LoopAlgebras.Proofs.loop_product_add n x y z).1)
      (fun c x y => (LoopAlgebras.Proofs.loop_product_smul n c x y).1)
      (fun x y z => (LoopAlgebras.Proofs.loop_product_add n x y z).2)
      (fun c x y => (LoopAlgebras.Proofs.loop_product_smul n c x y).2)
  have hfun : (fun x y => f x y) = loopProduct (R := R) n := rfl
  simpa only [loopMultiplicationTensor, hfun] using bilinear_tensor_rank_iff f r

theorem loop_commutator_tensor_rank_iff : Statements.LoopCommutatorTensorRankIff (R := R) := by
  intro n r
  let f : LoopCoordinates R n →ₗ[R] LoopCoordinates R n →ₗ[R] LoopCoordinates R n :=
    LinearMap.mk₂ R (loopProduct n) (fun x y z => (LoopAlgebras.Proofs.loop_product_add n x y z).1)
      (fun c x y => (LoopAlgebras.Proofs.loop_product_smul n c x y).1)
      (fun x y z => (LoopAlgebras.Proofs.loop_product_add n x y z).2)
      (fun c x y => (LoopAlgebras.Proofs.loop_product_smul n c x y).2)
  have hfun : (fun x y => (f - f.flip) x y) = loopCommutator (R := R) n := rfl
  simpa only [loopCommutatorTensor, hfun] using bilinear_tensor_rank_iff (f - f.flip) r

theorem ring_loop_multiplication_tensor_rank :
    Statements.RingLoopMultiplicationTensorRank (R := R) := by
  intro htwo n hn
  obtain ⟨u, hu⟩ := htwo
  have hhalf : (↑u⁻¹ : R) * 2 = 1 := by rw [← hu]; exact u.inv_mul
  obtain ⟨Ct, Cs, h⟩ := LoopAlgebras.Proofs.loop_algorithm_quasilinear (R := R) ⟨u, hu⟩
  obtain ⟨P, _, hcomp, _, _, hsep, hvp⟩ := h (↑u⁻¹ : R) hhalf n hn
  let f : LoopCoordinates R n →ₗ[R] LoopCoordinates R n →ₗ[R] LoopCoordinates R n :=
    LinearMap.mk₂ R (loopProduct n) (fun x y z => (LoopAlgebras.Proofs.loop_product_add n x y z).1)
      (fun c x y => (LoopAlgebras.Proofs.loop_product_smul n c x y).1)
      (fun x y z => (LoopAlgebras.Proofs.loop_product_add n x y z).2)
      (fun c x y => (LoopAlgebras.Proofs.loop_product_smul n c x y).2)
  have hcomp' : (LoopAlgebras.loopProgram (↑u⁻¹ : R) n P).Computes
      (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := hcomp
  have hr := separated_program_bilinear_rank (LoopAlgebras.loopProgram (↑u⁻¹ : R) n P) f hsep hcomp'
  have hvp' : ((LoopAlgebras.loopProgram (↑u⁻¹ : R) n P).variableProducts : ℤ) =
      (9 * (n : ℤ) - 13) * 2 ^ (n - 1) + 10 := by
    rw [hvp]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  have hrank : bilinearTensorRank (loopMultiplicationTensor (R := R) n) ≤
      (((9 * (n : ℤ) - 13) * 2 ^ (n - 1) + 10).toNat) := by
    apply (loop_multiplication_tensor_rank_iff n _).mpr
    rw [← hvp', Int.toNat_natCast]
    exact hr
  refine ⟨hrank, hrank.trans ?_⟩
  rw [Int.toNat_le]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  have hp : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hm : (0 : ℤ) ≤ m := by positivity
  push_cast
  nlinarith

theorem real_loop_multiplication_tensor_rank : Statements.RealLoopMultiplicationTensorRank := by
  intro n hn
  have hchar : ringChar ℝ ≠ 2 := by rw [ringChar.eq_zero]; norm_num
  have hid := LoopAlgebras.Proofs.loop_rank_identity (F := ℝ) hchar n hn
  have hA := standard_real_sharp_rank n hn
  have hAle := ((LoopAlgebras.Proofs.bilinear_complexity_le_iff (F := ℝ) _ ⟨_, hA⟩).2 _).2 hA
  let f : LoopCoordinates ℝ n →ₗ[ℝ] LoopCoordinates ℝ n →ₗ[ℝ] LoopCoordinates ℝ n :=
    LinearMap.mk₂ ℝ (loopProduct n) (fun x y z => (LoopAlgebras.Proofs.loop_product_add n x y z).1)
      (fun c x y => (LoopAlgebras.Proofs.loop_product_smul n c x y).1)
      (fun x y z => (LoopAlgebras.Proofs.loop_product_add n x y z).2)
      (fun c x y => (LoopAlgebras.Proofs.loop_product_smul n c x y).2)
  have hex : ∃ r, HasBilinearRankAtMost (R := ℝ) (loopProduct (R := ℝ) n) r :=
    LoopAlgebras.Proofs.finite_dimensional_bilinear_exists (F := ℝ) f
  have hloop := (LoopAlgebras.Proofs.bilinear_complexity_le_iff (F := ℝ) _ hex).2
  apply (loop_multiplication_tensor_rank_iff n _).mpr
  apply (hloop _).mp
  rw [hid]
  have harith : 2 ^ n + (((9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10).toNat) =
      (((9 * (n : ℤ) - 13) * 2 ^ (n - 1) + 10).toNat) := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hp : (0 : ℤ) ≤ 2 ^ m := by positivity
    have h1 : (0 : ℤ) ≤ (9 * ((m : ℤ) + 1) - 15) * 2 ^ m + 10 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · norm_num
      · have : (1 : ℤ) ≤ m := by exact_mod_cast hm1
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 9 * m - 6 by linarith) hp]
    have h2 : (0 : ℤ) ≤ (9 * ((m : ℤ) + 1) - 13) * 2 ^ m + 10 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · norm_num
      · have : (1 : ℤ) ≤ m := by exact_mod_cast hm1
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 9 * m - 4 by linarith) hp]
    zify
    rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
    ring
  omega

theorem loop_commutator_rank_equivalence (half : R) :
    Statements.LoopCommutatorRankEquivalence half := by
  intro hhalf n r
  let J := LoopAlgebras.kernelLift half n
  let E := LoopAlgebras.evaluationLinear R n
  have hJ : ∀ z, J z = joinCoordinates half 0 z := LoopAlgebras.Proofs.kernel_lift_join half n
  have hE : ∀ x, E x = evaluationCoordinates x :=
    fun x => (LoopAlgebras.Proofs.kernel_coordinate_maps n x).2
  have hEJ : ∀ z, evaluationCoordinates (joinCoordinates half 0 z) = z :=
    fun z => ((LoopAlgebras.Proofs.decomposition_inverse half hhalf n).2 0 z).2
  constructor
  · intro h
    have h' := bilinear_rank_linear_composition _ r h J J E
    have hfun : (fun d d' => E (loopCommutator n (J d) (J d'))) = cdCommutator (R := R) n := by
      funext d d'
      rw [hE, hJ, hJ, loop_commutator_decomposition half hhalf]
      simp only [hEJ]
    rwa [hfun] at h'
  · intro h
    have h' := bilinear_rank_linear_composition _ r h E E J
    have hfun : (fun x y => J (cdCommutator n (E x) (E y))) = loopCommutator (R := R) n := by
      funext x y
      rw [hJ, hE, hE, loop_commutator_decomposition half hhalf]
    rwa [hfun] at h'

theorem loop_commutator_tensor_rank_eq : Statements.LoopCommutatorTensorRankEq (R := R) := by
  intro htwo n
  obtain ⟨u, hu⟩ := htwo
  have hhalf : (↑u⁻¹ : R) * 2 = 1 := by rw [← hu]; exact u.inv_mul
  have heq := loop_commutator_rank_equivalence (↑u⁻¹ : R) hhalf n
  apply le_antisymm
  · exact (loop_commutator_tensor_rank_iff n _).mpr
      ((heq _).mpr ((commutator_tensor_rank_iff n _).mp le_rfl))
  · exact (commutator_tensor_rank_iff n _).mpr
      ((heq _).mp ((loop_commutator_tensor_rank_iff n _).mp le_rfl))

theorem loop_multiplication_rank_lower_bound [Nontrivial R] :
    Statements.LoopMultiplicationRankLowerBound (R := R) := by
  intro n r ⟨L, M, w, h⟩
  let Φ : (Fin r → R) →ₗ[R] LoopCoordinates R n :=
    ∑ j, (LinearMap.proj j).smulRight (M j (loopUnit n) • w j)
  have hΦ : ∀ x, Φ (fun j => L j x) = x := by
    intro x
    have hx := h x (loopUnit n)
    rw [(LoopAlgebras.Proofs.loop_product_unit n x).2] at hx
    conv_rhs => rw [hx]
    simp only [Φ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, smul_smul]
  have hsurj : Function.Surjective Φ := fun x => ⟨_, hΦ x⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin] at hle
  have hcard : Fintype.card (SignedIndex n) = 2 * 2 ^ n := by simp [SignedIndex]
  rw [hcard] at hle
  exact hle

theorem loop_rank_from_cd (half : R) : Statements.LoopRankFromCD half := by
  intro hhalf n r h
  obtain ⟨e, he, -, hmul⟩ := LoopAlgebras.Proofs.loop_diagonalized_equivalence half hhalf n
  let P : Coordinates R n × Coordinates R n →ₗ[R] Coordinates R n := LinearMap.fst R _ _
  let Q : Coordinates R n × Coordinates R n →ₗ[R] Coordinates R n := LinearMap.snd R _ _
  let E : LoopCoordinates R n →ₗ[R] Coordinates R n × Coordinates R n := e.toLinearMap
  let D : Coordinates R n × Coordinates R n →ₗ[R] LoopCoordinates R n := e.symm.toLinearMap
  have h1 : HasBilinearRankAtMost (R := R)
      (fun x y : LoopCoordinates R n => D (coordinateProduct n (e x).1 (e y).1, 0))
      (Fintype.card (LoopAlgebras.Index n)) := by
    refine finite_indexed_bilinear_rank (LoopAlgebras.Index n) _
      (fun i => (LinearMap.proj i).comp (P.comp E)) (fun i => (LinearMap.proj i).comp (P.comp E))
      (fun i => D (Pi.single i 1, 0)) ?_
    intro x y
    have hsum : (coordinateProduct n (e x).1 (e y).1, (0 : Coordinates R n)) =
        ∑ i, ((e x).1 i * (e y).1 i) • ((Pi.single i 1 : Coordinates R n), (0 : Coordinates R n)) := by
      ext j
      · simp [coordinateProduct, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hsum, _root_.map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [_root_.map_smul]
    rfl
  have h2 : HasBilinearRankAtMost (R := R)
      (fun x y : LoopCoordinates R n => D (0, multiply (fun _ => (-1 : R)) n (e x).2 (e y).2)) r :=
    bilinear_rank_linear_composition _ r h (Q.comp E) (Q.comp E) (D.comp (LinearMap.inr R _ _))
  have h3 := bilinear_rank_addition _ _ _ _ h1 h2
  have hfun : (fun x y : LoopCoordinates R n =>
      D (coordinateProduct n (e x).1 (e y).1, 0) +
        D (0, multiply (fun _ => (-1 : R)) n (e x).2 (e y).2)) = loopProduct n := by
    funext x y
    rw [← _root_.map_add, Prod.mk_add_mk, add_zero, zero_add, ← hmul]
    exact e.symm_apply_apply _
  rw [hfun, LoopAlgebras.Proofs.index_cardinality] at h3
  exact h3

end MachineProofs.CayleyDicksonOperations.Proofs

module

public import specs.«2609.11588».PackedRoot
public import proofs.«2609.11588».SharpRootStep
public import proofs.«2609.11588».PackedKernel
public import proofs.«2609.11588».Coefficients

/-! Proofs of the optimized base-ring root specified in
`specs/2609.11588/PackedRoot.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

omit [Algebra R S] in
theorem map_insert_nonunit : Statements.MapInsertNonunit (R := R) (S := S) := by
  intro f n x
  funext i
  by_cases hi : i = (fun _ => false) <;> simp [mapCoefficients, insertNonunit, hi]

theorem project_insert_nonunit : Statements.ProjectInsertNonunit (R := R) (S := S) := by
  intro π n x
  funext i
  by_cases hi : i = (fun _ => false) <;> simp [projectCoefficients, insertNonunit, hi]

omit [Algebra R S] in
theorem map_unpack_sharp : Statements.MapUnpackSharp (R := R) (S := S) := by
  intro f n x
  funext i
  cases hi : sharpBReadIndex n i <;> simp [mapCoefficients, unpackSharp, hi]

theorem project_unpack_sharp : Statements.ProjectUnpackSharp (R := R) (S := S) := by
  intro π n x
  funext i
  cases hi : sharpBReadIndex n i <;> simp [projectCoefficients, unpackSharp, hi]

omit [Algebra R S] in
theorem map_nonrecursive : Statements.MapNonrecursive (R := R) (S := S) := by
  intro f μ n x y
  have hreal (z : Coordinates R n) : realPart (mapCoefficients f n z) = f (realPart z) := rfl
  simp only [nonrecursive, map_left, map_right, ← map_imaginary_part, hreal]
  simp only [sub_eq_add_neg, map_pair, map_add, map_neg, map_smul, map_scalar,
    f.map_add, f.map_neg, map_pairing]

theorem packed_root_relabel_correct : Statements.PackedRootRelabelCorrect (R := R) := by
  intro choices n p input
  rw [packedRootRelabel, select_program_correct]
  change insertNonunit (n + 1) (joinNonunit choices.layout n (p.run (packedRootReadInput choices n input))) = _
  exact insert_join_nonunit choices.layout n _

theorem packed_root_read_correct : Statements.PackedRootReadCorrect (R := R) := by
  intro choices n input side
  change unpackSharp n (splitNonunit choices.layout n (fun i => input (side, i))) = _
  exact unpack_split_nonunit choices.layout n _

theorem packed_root_zero_correct : Statements.PackedRootZeroCorrect (R := R) := by
  intro n
  have h := tabulate_program_correct (ι := Bool × NonunitIndex n)
    1 (fun _ : Fin 1 => (0 : R)) (fun _ : NonunitIndex n => InputOperation.constant 0)
  have hm := tabulate_program_counts (ι := Bool × NonunitIndex n)
    1 (fun _ : Fin 1 => (0 : R)) (fun _ : NonunitIndex n => InputOperation.constant 0)
  have hl := tabulate_program_linear_counts (ι := Bool × NonunitIndex n)
    1 (fun _ : Fin 1 => (0 : R)) (fun _ : NonunitIndex n => InputOperation.constant 0)
  have hc : (packedRootZero (R := R) n).Computes (fun _ _ => 0) := by
    simpa only [packedRootZero, InputOperation.eval] using h
  refine ⟨hc, ?_, ?_, ?_, rfl, ?_⟩
  · simpa [packedRootZero, InputOperation.variableProducts] using hm.2.1
  · simpa [packedRootZero, InputOperation.additions] using hl.1
  · simpa [packedRootZero, InputOperation.fixedScalarProducts] using hl.2
  · intro input
    rw [hc input]
    exact (insertNonunit n).map_zero

theorem packed_root_included_decode : Statements.PackedRootIncludedDecode (R := R) (S := S) := by
  intro model data n pivot input side
  rw [sharp_root_included_decode, ← map_unpack_sharp, packed_root_read_correct]

theorem packed_root_child_decode : Statements.PackedRootChildDecode (R := R) (S := S) := by
  intro model data n pivot input sign side
  let d := packedRootStepData model data n pivot
  let I := sharpRootIncluded model d (packedRootReadInput data.kernel.choices n input)
  have h := packed_operand_preparation_bridge model (data.kernel.root (n + 1)) n I sign side
  rw [sharp_operand_program_correct] at h
  change insertNonunit n (decodeArray model (fun j => packedRootChildInput model data n pivot input sign (side, j))) =
    left (unpackSharp n (decodeArray model (fun j => I (side, j)))) +
      (if sign then -(data.kernel.root (n + 1)) else data.kernel.root (n + 1)) •
        imaginaryPart (right (unpackSharp n (decodeArray model (fun j => I (side, j))))) at h
  rw [show unpackSharp n (decodeArray model (fun j => I (side, j))) =
    mapCoefficients (algebraMap R S) (n + 1) (insertNonunit (n + 1) (fun i => input (side, i))) from
      packed_root_included_decode model data n pivot input side] at h
  exact h

theorem packed_root_node_correct : Statements.PackedRootNodeCorrect (R := R) (S := S) := by
  intro model data n pivot input
  let d := packedRootStepData model data n pivot
  let k := sharpRootKernelData model d
  let I := sharpRootIncluded model d (packedRootReadInput data.kernel.choices n input)
  let b := packedNonrecursiveProgram data.kernel.parameter n pivot
  have hb : unpackSharp n (decodeArray model (k.nonrecursive.run I)) =
      nonrecursive (fun j => algebraMap R S (data.kernel.parameter j)) n
        (mapCoefficients (algebraMap R S) (n + 1) (insertNonunit (n + 1) (fun i => input (false, i))))
        (mapCoefficients (algebraMap R S) (n + 1) (insertNonunit (n + 1) (fun i => input (true, i)))) := by
    have h := unit_lift_program_decode model data.unit b I
    have hr : (fun j => I (j.1, (j.2, data.unit.index))) = packedRootReadInput data.kernel.choices n input :=
      sharp_root_included_read model d _
    rw [hr] at h
    change unpackSharp n (decodeArray model ((unitLiftProgram model data.unit b).run I)) = _
    rw [h, ← map_unpack_sharp, packed_nonrecursive_program_correct,
      packed_root_read_correct, packed_root_read_correct, map_nonrecursive]
  have hd : decodeArray model (sharpStepData model k I) =
      Sum.elim (decodeArray model (k.nonrecursive.run I))
        (fun j => decodeArray model ((packedKernelProgram model data.kernel n).run
          (packedRootChildInput model data n pivot input j.1)) j.2) := by
    funext j
    rcases j with o | ⟨sign, i⟩ <;> rfl
  change insertNonunit (n + 1) ((packedRootRelabel data.kernel.choices n (sharpRootStepProgram model d)).run input) = _
  rw [packed_root_relabel_correct, sharp_root_step_projection, ← project_unpack_sharp]
  apply congrArg (projectCoefficients data.projection (n + 1))
  rw [sharp_kernel_step_program_decode]
  change unpackSharp n (sharpRecombinationValue (algebraMap R S data.kernel.half)
    (algebraMap R S data.kernel.half * data.kernel.rootInv (n + 1)) (decodeArray model (sharpStepData model k I))) = _
  rw [hd, packed_recombination_bridge, hb]
  rfl

theorem packed_root_program_correct : Statements.PackedRootProgramCorrect (R := R) (S := S) := by
  intro model data hh hp n input
  cases n with
  | zero =>
    change insertNonunit 0 ((packedRootZero 0).run input) = _
    rw [(packed_root_zero_correct 0).2.2.2.2.2]
    exact (alternating_zero data.kernel.parameter data.kernel.half _ _).symm
  | succ n =>
    cases n with
    | zero =>
      change insertNonunit 1 ((packedRootZero 1).run input) = _
      rw [(packed_root_zero_correct 1).2.2.2.2.2]
      exact (alternating_one data.kernel.parameter data.kernel.half hh _ _
        (insert_nonunit_is_imaginary 1 _) (insert_nonunit_is_imaginary 1 _)).symm
    | succ n =>
      cases n with
      | zero =>
        rw [packedRootProgram, packed_root_relabel_correct, packed_nonrecursive_program_correct,
          packed_root_read_correct, packed_root_read_correct]
        exact base_two_correct data.kernel.parameter data.kernel.half hh _ _
          (insert_nonunit_is_imaginary 2 _) (insert_nonunit_is_imaginary 2 _)
      | succ n =>
        change insertNonunit (n + 3) ((packedRootNode model data (n + 2) (data.kernel.choices.pivot (n + 1))).run input) = _
        rw [packed_root_node_correct]
        unfold packedRootNodeValue
        rw [packed_kernel_program_correct, packed_kernel_program_correct]
        simp_rw [packed_root_child_decode]
        change projectCoefficients data.projection (n + 3)
          (recursiveAlternating (fun k => algebraMap R S (data.kernel.parameter k))
            (algebraMap R S data.kernel.half) data.kernel.root data.kernel.rootInv (n + 3)
            (mapCoefficients (algebraMap R S) (n + 3) (insertNonunit (n + 3) (fun i => input (false, i))))
            (mapCoefficients (algebraMap R S) (n + 3) (insertNonunit (n + 3) (fun i => input (true, i))))) = _
        have him (side : Bool) : IsImaginary
            (mapCoefficients (algebraMap R S) (n + 3) (insertNonunit (n + 3) (fun i => input (side, i)))) := by
          rw [map_insert_nonunit]
          exact insert_nonunit_is_imaginary (n + 3) _
        rw [recursive_alternating_correct _ _ data.kernel.root data.kernel.rootInv hp (n + 3) _ _ (him false) (him true),
          ← map_alternating, project_map data.projection data.projection_one]

theorem packed_root_program_separated : Statements.PackedRootProgramSeparated (R := R) (S := S) := by
  intro model data n
  cases n with
  | zero => exact program_zero_products_separated _ (packed_root_zero_correct 0).2.1
  | succ n =>
    cases n with
    | zero => exact program_zero_products_separated _ (packed_root_zero_correct 1).2.1
    | succ n =>
      cases n with
      | zero =>
        exact select_program_separated _
          (packed_nonrecursive_program_counts data.kernel.parameter 1 (data.kernel.choices.pivot 0)).2.2.2.2.2 _ _
      | succ n =>
        exact select_program_separated _
          (sharp_root_step_program_separated model (packedRootStepData model data (n + 2) (data.kernel.choices.pivot (n + 1)))
            (packed_kernel_program_separated model data.kernel (n + 2))) _ _

theorem packed_root_program_variable_products : Statements.PackedRootProgramVariableProducts (R := R) (S := S) := by
  intro model data n hn
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        have hs := (select_program_counts
          (packedNonrecursiveProgram data.kernel.parameter 1 (data.kernel.choices.pivot 0))
          (data.kernel.choices.layout.split 1) (data.kernel.choices.layout.split 1).symm).2.1
        have hb := (packed_nonrecursive_program_counts data.kernel.parameter 1 (data.kernel.choices.pivot 0)).1
        change ((packedRootRelabel data.kernel.choices 1 _).variableProducts : ℤ) = _
        rw [packedRootRelabel, hs, hb, two_root_product_sum_formula _ 2 (by omega)]
        norm_num
      | succ n =>
        let d := packedRootStepData model data (n + 2) (data.kernel.choices.pivot (n + 1))
        have hs := (select_program_counts (sharpRootStepProgram model d)
          (data.kernel.choices.layout.split (n + 2)) (data.kernel.choices.layout.split (n + 2)).symm).2.1
        have hc := (sharp_root_step_program_counts model d).1
        rw [nonunit_index_card] at hc
        have hM : (packedRootProgram model data (n + 3)).variableProducts =
            6 * (2 ^ (n + 2) - 1) + 2 * (packedKernelProgram model data.kernel (n + 2)).variableProducts := hs.trans hc
        rw [hM, packed_kernel_program_variable_products model data.kernel (n + 2) (by omega),
          two_root_product_sum_formula data.kernel.beta (n + 3) (by omega)]
        have hpow : 1 ≤ 2 ^ (n + 2) := by have : 0 < 2 ^ (n + 2) := pow_pos (by decide) _; omega
        rw [show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega,
          show n + 3 - 1 = n + 2 by omega]
        push_cast [Nat.cast_sub hpow]
        simp only [pow_succ]
        ring

theorem packed_root_program_linear_bounds : Statements.PackedRootProgramLinearBounds (R := R) (S := S) := by
  intro model data n hn
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        have hs := select_program_counts
          (packedNonrecursiveProgram data.kernel.parameter 1 (data.kernel.choices.pivot 0))
          (data.kernel.choices.layout.split 1) (data.kernel.choices.layout.split 1).symm
        have hb := packed_nonrecursive_program_counts data.kernel.parameter 1 (data.kernel.choices.pivot 0)
        change (packedRootRelabel data.kernel.choices 1 _).additions ≤ _ ∧
          (packedRootRelabel data.kernel.choices 1 _).fixedScalarProducts ≤ _
        rw [packedRootRelabel, hs.2.2.1, hs.2.2.2.1, hb.2.1, hb.2.2.1]
        norm_num only [Nat.reducePow, Nat.reduceSub, Nat.reduceMul, one_mul]
        have hd : 0 < model.dimension ^ 3 := pow_pos model.dimension_pos _
        unfold arithmeticKappaA arithmeticKappaE
        constructor <;> nlinarith
      | succ n =>
        let d := packedRootStepData model data (n + 2) (data.kernel.choices.pivot (n + 1))
        have hs := select_program_counts (sharpRootStepProgram model d)
          (data.kernel.choices.layout.split (n + 2)) (data.kernel.choices.layout.split (n + 2)).symm
        have hc := sharp_root_step_kappa_bound model d data.kernel.beta data.kernel.beta_pos
        rw [nonunit_index_card, Nat.sub_add_cancel (show 1 ≤ 2 ^ (n + 2) by
          have : 0 < 2 ^ (n + 2) := pow_pos (by decide) _; omega)] at hc
        have hi := packed_kernel_program_linear_bounds model data.kernel (n + 2) (by omega)
        have ha : (packedRootProgram model data (n + 3)).additions ≤
            arithmeticKappaA model.dimension data.kernel.beta * 2 ^ (n + 2) +
              2 * (packedKernelProgram model data.kernel (n + 2)).additions := hs.2.2.1.trans_le hc.1
        have he : (packedRootProgram model data (n + 3)).fixedScalarProducts ≤
            arithmeticKappaE model.dimension data.kernel.beta * 2 ^ (n + 2) +
              2 * (packedKernelProgram model data.kernel (n + 2)).fixedScalarProducts := hs.2.2.2.1.trans_le hc.2
        have hp : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
        simp only [show n + 3 - 1 = n + 2 by omega, show n + 2 - 1 = n + 1 by omega] at hi ⊢
        rw [hp] at ha he ⊢
        constructor
        · nlinarith only [ha, hi.1]
        · nlinarith only [he, hi.2]

theorem packed_root_program_storage : Statements.PackedRootProgramStorage (R := R) (S := S) := by
  intro model data n
  have hconst : 1 ≤ packedRootStorageConstant model data := by unfold packedRootStorageConstant; omega
  cases n with
  | zero =>
    change (packedRootZero (R := R) 0).auxiliaryStorage ≤ _
    rw [(packed_root_zero_correct 0).2.2.2.2.1]
    simpa using hconst
  | succ n =>
    cases n with
    | zero =>
      change (packedRootZero (R := R) 1).auxiliaryStorage ≤ _
      rw [(packed_root_zero_correct 1).2.2.2.2.1]
      norm_num
      omega
    | succ n =>
      cases n with
      | zero =>
        let b := packedNonrecursiveProgram data.kernel.parameter 1 (data.kernel.choices.pivot 0)
        have hb := (packed_nonrecursive_program_counts data.kernel.parameter 1 (data.kernel.choices.pivot 0)).2.2.2.2.1
        have hs := (select_program_counts b (data.kernel.choices.layout.split 1) (data.kernel.choices.layout.split 1).symm).2.2.2.2
        change (selectProgram b (data.kernel.choices.layout.split 1) (data.kernel.choices.layout.split 1).symm).auxiliaryStorage ≤ _
        rw [hs, show b.auxiliaryStorage = 20 from hb, packed_sharp_index_card]
        norm_num
        unfold packedRootStorageConstant
        omega
      | succ n =>
        let d := packedRootStepData model data (n + 2) (data.kernel.choices.pivot (n + 1))
        have hs := (select_program_counts (sharpRootStepProgram model d)
          (data.kernel.choices.layout.split (n + 2)) (data.kernel.choices.layout.split (n + 2)).symm).2.2.2.2
        have hc := sharp_root_step_program_storage model d
        have hi := packed_kernel_program_storage model data.kernel (n + 2)
        rw [nonunit_index_card] at hc
        have hstore : (packedRootProgram model data (n + 3)).auxiliaryStorage =
            (packedKernelProgram model data.kernel (n + 2)).auxiliaryStorage +
              3 * (2 ^ (n + 2) - 1) * model.dimension ^ 2 + 40 * (2 ^ (n + 2) - 1) * model.dimension +
                11 * model.dimension + 26 * (2 ^ (n + 2) - 1) + 35 := by
          change (selectProgram (sharpRootStepProgram model d) (data.kernel.choices.layout.split (n + 2))
            (data.kernel.choices.layout.split (n + 2)).symm).auxiliaryStorage = _
          rw [hs, hc, sharp_b_index_card, nonunit_index_card]
          dsimp only [d, packedRootStepData]
          ring
        have hpow : 1 ≤ 2 ^ (n + 2) := by have : 0 < 2 ^ (n + 2) := pow_pos (by decide) _; omega
        have hm : 2 ^ (n + 2) - 1 ≤ 2 ^ (n + 2) := Nat.sub_le _ _
        rw [hstore]
        have ha := Nat.mul_le_mul_right (3 * model.dimension ^ 2) hm
        have hb := Nat.mul_le_mul_right (40 * model.dimension) hm
        have hscalar := Nat.mul_le_mul_left (11 * model.dimension + 35) hpow
        have hd := Nat.mul_le_mul_right 26 hm
        have hnext : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by
          rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
          ring
        unfold packedRootStorageConstant
        rw [hnext]
        nlinarith only [hi, ha, hb, hscalar, hd]

end MachineProofs.CayleyDickson.Proofs

module

public import specs.«2609.11588».PackedOneRoot
public import proofs.«2609.11588».PackedRoot
public import proofs.«2609.11588».SharpOneRoot

/-! Proofs of the complete one-call root family specified in
`specs/2609.11588/PackedOneRoot.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem packed_one_root_unpack_value : Statements.PackedOneRootUnpackValue (R := R) (S := S) := by
  intro model n data input
  apply halves_ext n
  · funext i
    change unpackSharp n (sharpOneRootValue model data input) (Fin.cons false i) = _
    rw [(unpack_sharp_coordinates n _).1 i]
    by_cases hi : i = (fun _ => false) <;>
      simp [hi, sharpOneRootValue, Pi.add_apply, left, pair, unpack_sharp_coordinates, insertNonunit, projectCoefficients]
  · funext i
    change unpackSharp n (sharpOneRootValue model data input) (Fin.cons true i) = _
    rw [(unpack_sharp_coordinates n _).2 i]
    by_cases hi : i = (fun _ => false) <;>
      simp [hi, sharpOneRootValue, Pi.add_apply, right, pair, unpack_sharp_coordinates, insertNonunit, projectCoefficients,
        sub_eq_add_neg]

theorem packed_one_root_child_decode : Statements.PackedOneRootChildDecode (R := R) (S := S) := by
  intro model data n pivot input side
  let I := packedRootReadInput data.kernel.choices n input
  have hv : decodeArray model (fun j => packedOneRootChildInput model data n pivot input (side, j)) =
      fun i => algebraMap R S (I (side, .inl i)) + data.kernel.root (n + 1) * algebraMap R S (I (side, .inr (.inr i))) := by
    funext i
    exact sharp_one_operand_program_decode model data.unit (data.kernel.root (n + 1)) I side i
  rw [hv]
  change insertNonunit n ((fun i => algebraMap R S (I (side, .inl i))) +
    data.kernel.root (n + 1) • (fun i => algebraMap R S (I (side, .inr (.inr i))))) = _
  rw [(insertNonunit (R := S) n).map_add, (insertNonunit (R := S) n).map_smul,
    ← map_insert_nonunit, ← map_insert_nonunit,
    ← unpack_sharp_left_nonunit n (fun i => I (side, i)),
    ← unpack_sharp_right_imaginary_nonunit n (fun i => I (side, i))]
  change mapCoefficients (algebraMap R S) n (left (unpackSharp n (fun i => packedRootReadInput data.kernel.choices n input (side, i)))) +
    data.kernel.root (n + 1) • mapCoefficients (algebraMap R S) n
      (imaginaryPart (right (unpackSharp n (fun i => packedRootReadInput data.kernel.choices n input (side, i))))) = _
  rw [packed_root_read_correct]

theorem packed_one_root_node_correct : Statements.PackedOneRootNodeCorrect (R := R) (S := S) := by
  intro model data n pivot input
  rw [packedOneRootNode, packed_root_relabel_correct, sharp_one_root_program_correct, packed_one_root_unpack_value]
  change unpackSharp n (sharpBValue (data.kernel.parameter (n + 1)) (fun i => pairingWeights data.kernel.parameter n i.val)
    (fun i => packedRootReadInput data.kernel.choices n input (false, i))
    (fun i => packedRootReadInput data.kernel.choices n input (true, i))) + _ = _
  rw [packed_nonrecursive_bridge, packed_root_read_correct, packed_root_read_correct]
  rfl

theorem packed_one_root_child_correct : Statements.PackedOneRootChildCorrect (R := R) (S := S) := by
  intro model data hp n pivot input
  unfold packedOneRootChildResult
  rw [packed_kernel_program_alternating model data.kernel hp, packed_one_root_child_decode, packed_one_root_child_decode]

theorem packed_one_root_program_correct_at : Statements.PackedOneRootProgramCorrectAt (R := R) (S := S) := by
  intro model data hh hp n hπ input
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
        rw [packedOneRootProgram, packed_root_relabel_correct, packed_nonrecursive_program_correct,
          packed_root_read_correct, packed_root_read_correct]
        exact base_two_correct data.kernel.parameter data.kernel.half hh _ _
          (insert_nonunit_is_imaginary 2 _) (insert_nonunit_is_imaginary 2 _)
      | succ n =>
        let X := insertNonunit (n + 3) (fun i => input (false, i))
        let Y := insertNonunit (n + 3) (fun i => input (true, i))
        let Z := alternating (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half) (n + 2)
          (mapCoefficients (algebraMap R S) (n + 2) (left X) + data.kernel.root (n + 3) •
            mapCoefficients (algebraMap R S) (n + 2) (imaginaryPart (right X)))
          (mapCoefficients (algebraMap R S) (n + 2) (left Y) + data.kernel.root (n + 3) •
            mapCoefficients (algebraMap R S) (n + 2) (imaginaryPart (right Y)))
        have hX : IsImaginary X := insert_nonunit_is_imaginary (n + 3) _
        have hY : IsImaginary Y := insert_nonunit_is_imaginary (n + 3) _
        have hone := one_call_root data.kernel.parameter data.kernel.half hh (n + 2) (data.kernel.root (n + 3))
          (data.projectionZero (n + 3)) (data.projectionOne (n + 3)) (hp.2 (n + 3) (by omega)).1
          (hπ (by omega)).1 (hπ (by omega)).2
          (left X) (left Y) (imaginaryPart (right X)) (imaginaryPart (right Y))
          (realPart (right X)) (realPart (right Y))
          (imaginary_left (n + 2) X hX) (imaginary_left (n + 2) Y hY)
          (imaginary_part_is_imaginary (n + 2) (right X)) (imaginary_part_is_imaginary (n + 2) (right Y))
        dsimp only at hone
        rw [← scalar_imaginary_split (n + 2) (right X), ← scalar_imaginary_split (n + 2) (right Y), pair_halves, pair_halves] at hone
        change insertNonunit (n + 3) ((packedOneRootNode model data (n + 2) (data.kernel.choices.pivot (n + 1))).run input) = _
        rw [packed_one_root_node_correct]
        unfold packedOneRootNodeValue
        rw [packed_one_root_child_correct model data hp]
        change nonrecursive data.kernel.parameter (n + 2) X Y +
          pair (projectCoefficients (data.projectionZero (n + 3)) (n + 2) Z)
            (-projectCoefficients (data.projectionOne (n + 3)) (n + 2) Z) =
          alternating data.kernel.parameter data.kernel.half (n + 3) X Y
        rw [hone]
        apply halves_ext (n + 2) <;> simp [nonrecursive] <;> abel

theorem packed_one_root_program_correct : Statements.PackedOneRootProgramCorrect (R := R) (S := S) := by
  intro model data hh hp hπ n input
  exact packed_one_root_program_correct_at model data hh hp n (hπ n) input

theorem packed_one_root_program_separated : Statements.PackedOneRootProgramSeparated (R := R) (S := S) := by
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
          (sharp_one_root_program_separated model (packedOneRootStepData model data (n + 2) (data.kernel.choices.pivot (n + 1)))
            (packed_kernel_program_separated model data.kernel (n + 2))) _ _

theorem packed_one_root_program_variable_products : Statements.PackedOneRootProgramVariableProducts (R := R) (S := S) := by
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
        rw [packedRootRelabel, hs, hb, one_root_product_sum_formula _ 2 (by omega)]
        norm_num
      | succ n =>
        let d := packedOneRootStepData model data (n + 2) (data.kernel.choices.pivot (n + 1))
        have hs := (select_program_counts (sharpOneRootProgram model d)
          (data.kernel.choices.layout.split (n + 2)) (data.kernel.choices.layout.split (n + 2)).symm).2.1
        have hc := (sharp_one_root_program_counts model d).1
        rw [nonunit_index_card] at hc
        have hM : (packedOneRootProgram model data (n + 3)).variableProducts =
            6 * (2 ^ (n + 2) - 1) + (packedKernelProgram model data.kernel (n + 2)).variableProducts := hs.trans hc
        rw [hM, packed_kernel_program_variable_products model data.kernel (n + 2) (by omega),
          one_root_product_sum_formula data.kernel.beta (n + 3) (by omega)]
        have hpow : 1 ≤ 2 ^ (n + 2) := by have : 0 < 2 ^ (n + 2) := pow_pos (by decide) _; omega
        rw [show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega,
          show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega]
        push_cast [Nat.cast_sub hpow]
        ring

theorem packed_one_root_program_linear_bounds : Statements.PackedOneRootProgramLinearBounds (R := R) (S := S) := by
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
        let d := packedOneRootStepData model data (n + 2) (data.kernel.choices.pivot (n + 1))
        have hs := select_program_counts (sharpOneRootProgram model d)
          (data.kernel.choices.layout.split (n + 2)) (data.kernel.choices.layout.split (n + 2)).symm
        have hc := sharp_one_root_kappa_bounds model d data.kernel.beta data.kernel.beta_pos
        rw [nonunit_index_card, Nat.sub_add_cancel (show 1 ≤ 2 ^ (n + 2) by
          have : 0 < 2 ^ (n + 2) := pow_pos (by decide) _; omega)] at hc
        have hi := packed_kernel_program_linear_bounds model data.kernel (n + 2) (by omega)
        have ha : (packedOneRootProgram model data (n + 3)).additions ≤
            arithmeticKappaA model.dimension data.kernel.beta * 2 ^ (n + 2) +
              (packedKernelProgram model data.kernel (n + 2)).additions := hs.2.2.1.trans_le hc.1
        have he : (packedOneRootProgram model data (n + 3)).fixedScalarProducts ≤
            arithmeticKappaE model.dimension data.kernel.beta * 2 ^ (n + 2) +
              (packedKernelProgram model data.kernel (n + 2)).fixedScalarProducts := hs.2.2.2.1.trans_le hc.2
        have hp : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
        simp only [show n + 3 - 1 = n + 2 by omega, show n + 2 - 1 = n + 1 by omega] at hi ⊢
        rw [hp] at ha he ⊢
        constructor
        · nlinarith only [ha, hi.1]
        · nlinarith only [he, hi.2]

theorem packed_one_root_program_storage : Statements.PackedOneRootProgramStorage (R := R) (S := S) := by
  intro model data n
  have hconst : 1 ≤ packedOneRootStorageConstant model data := by unfold packedOneRootStorageConstant; omega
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
        unfold packedOneRootStorageConstant
        omega
      | succ n =>
        let d := packedOneRootStepData model data (n + 2) (data.kernel.choices.pivot (n + 1))
        have hs := (select_program_counts (sharpOneRootProgram model d)
          (data.kernel.choices.layout.split (n + 2)) (data.kernel.choices.layout.split (n + 2)).symm).2.2.2.2
        have hc := sharp_one_root_program_storage model d
        have hi := packed_kernel_program_storage model data.kernel (n + 2)
        rw [nonunit_index_card] at hc
        have hstore : (packedOneRootProgram model data (n + 3)).auxiliaryStorage =
            (packedKernelProgram model data.kernel (n + 2)).auxiliaryStorage +
              12 * (2 ^ (n + 2) - 1) * model.dimension + 28 * (2 ^ (n + 2) - 1) + model.dimension + 25 := by
          change (selectProgram (sharpOneRootProgram model d) (data.kernel.choices.layout.split (n + 2))
            (data.kernel.choices.layout.split (n + 2)).symm).auxiliaryStorage = _
          rw [hs, hc, sharp_b_index_card, nonunit_index_card]
          dsimp only [d, packedOneRootStepData]
          ring
        have hpow : 1 ≤ 2 ^ (n + 2) := by have : 0 < 2 ^ (n + 2) := pow_pos (by decide) _; omega
        have hm : 2 ^ (n + 2) - 1 ≤ 2 ^ (n + 2) := Nat.sub_le _ _
        rw [hstore]
        have ha := Nat.mul_le_mul_right (12 * model.dimension) hm
        have hb := Nat.mul_le_mul_right 28 hm
        have hscalar := Nat.mul_le_mul_left (model.dimension + 25) hpow
        have hnext : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by
          rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
          ring
        unfold packedOneRootStorageConstant
        rw [hnext]
        nlinarith only [hi, ha, hb, hscalar]

end MachineProofs.CayleyDickson.Proofs

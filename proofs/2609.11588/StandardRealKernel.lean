module

public import specs.«2609.11588».StandardRealKernel
public import proofs.«2609.11588».StandardRealRoot
public import proofs.«2609.11588».PackedRoot

/-! Proofs of the standard real alternating-product family
specified in `specs/2609.11588/StandardRealKernel.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs

theorem standard_real_complex_recovery : Statements.StandardRealComplexRecovery := by
  constructor <;> intro r r' <;> simp [Complex.mul_re, Complex.mul_im]

theorem standard_real_kernel_unpack_value : Statements.StandardRealKernelUnpackValue := by
  intro n child input
  apply halves_ext n
  · funext i
    change unpackSharp n (standardRealRootValue child input) (Fin.cons false i) = _
    rw [(unpack_sharp_coordinates n _).1 i]
    by_cases hi : i = (fun _ => false) <;>
      simp [hi, standardRealRootValue, sharpOneRootFinalValue, Pi.add_apply, left, pair,
        unpack_sharp_coordinates, insertNonunit]
  · funext i
    change unpackSharp n (standardRealRootValue child input) (Fin.cons true i) = _
    rw [(unpack_sharp_coordinates n _).2 i]
    by_cases hi : i = (fun _ => false) <;>
      simp [hi, standardRealRootValue, sharpOneRootFinalValue, Pi.add_apply, right, pair,
        unpack_sharp_coordinates, insertNonunit, sub_eq_add_neg]

theorem standard_real_kernel_child_decode : Statements.StandardRealKernelChildDecode := by
  intro choices n input side
  let I := packedRootReadInput choices.tower n input
  have hv : standardComplexArray (fun j => standardRealKernelChildInput choices n input (side, j)) =
      fun i => algebraMap ℝ ℂ (I (side, .inl i)) +
        Complex.I * algebraMap ℝ ℂ (I (side, .inr (.inr i))) :=
    funext (standard_real_root_input_complex I side)
  change insertNonunit n (standardComplexArray (fun j => standardRealKernelChildInput choices n input (side, j))) = _
  rw [hv]
  change insertNonunit n ((fun i => algebraMap ℝ ℂ (I (side, .inl i))) +
    Complex.I • (fun i => algebraMap ℝ ℂ (I (side, .inr (.inr i))))) = _
  rw [(insertNonunit (R := ℂ) n).map_add, (insertNonunit (R := ℂ) n).map_smul,
    ← map_insert_nonunit, ← map_insert_nonunit,
    ← unpack_sharp_left_nonunit n (fun i => I (side, i)),
    ← unpack_sharp_right_imaginary_nonunit n (fun i => I (side, i))]
  change mapCoefficients (algebraMap ℝ ℂ) n (left (unpackSharp n (fun i => I (side, i)))) +
    Complex.I • mapCoefficients (algebraMap ℝ ℂ) n (imaginaryPart (right (unpackSharp n (fun i => I (side, i))))) = _
  rw [show unpackSharp n (fun i => I (side, i)) = standardRealKernelOperand (n + 1) input side from
    packed_root_read_correct choices.tower n input side]

theorem standard_real_kernel_node_correct : Statements.StandardRealKernelNodeCorrect := by
  intro choices n pivot child input
  rw [standardRealKernelNode, packed_root_relabel_correct, standard_real_root_correct,
    standard_real_kernel_unpack_value, standard_nonrecursive_bridge,
    packed_root_read_correct, packed_root_read_correct]
  rw [standardRealKernelNodeValue, project_insert_nonunit, project_insert_nonunit]
  rfl

theorem standard_real_kernel_node_counts : Statements.StandardRealKernelNodeCounts := by
  intro choices n pivot child
  have hc := standard_real_root_counts pivot child
  have hs := select_program_counts (standardRealRootProgram pivot child)
    (choices.tower.layout.split n) (choices.tower.layout.split n).symm
  have hf := fine_select_program_counts (standardRealRootProgram pivot child)
    (choices.tower.layout.split n) (choices.tower.layout.split n).symm
  rw [nonunit_index_card] at hc
  refine ⟨hs.2.1.trans hc.1, hs.2.2.1.trans hc.2.1, hf.2.trans hc.2.2.1,
    hf.1.trans hc.2.2.2.1, ?_⟩
  calc
    (standardRealKernelNode choices n pivot child).auxiliaryStorage =
        (standardRealRootProgram pivot child).auxiliaryStorage +
        Fintype.card (SharpBIndex (NonunitIndex n)) + 1 := hs.2.2.2.2
    _ = child.auxiliaryStorage + 32 * (2 ^ n - 1) + 20 := by
      rw [hc.2.2.2.2]
      simp only [SharpBIndex, Fintype.card_sum, Fintype.card_unit, nonunit_index_card]
      omega

theorem standard_real_kernel_node_alternating : Statements.StandardRealKernelNodeAlternating := by
  intro choices n pivot child hchild input
  let X := standardRealKernelOperand (n + 1) input false
  let Y := standardRealKernelOperand (n + 1) input true
  let Z := alternating (fun _ => (-1 : ℂ)) (1 / 2) n
    (mapCoefficients (algebraMap ℝ ℂ) n (left X) +
      Complex.I • mapCoefficients (algebraMap ℝ ℂ) n (imaginaryPart (right X)))
    (mapCoefficients (algebraMap ℝ ℂ) n (left Y) +
      Complex.I • mapCoefficients (algebraMap ℝ ℂ) n (imaginaryPart (right Y)))
  have hx : IsImaginary X := insert_nonunit_is_imaginary (n + 1) _
  have hy : IsImaginary Y := insert_nonunit_is_imaginary (n + 1) _
  have hone := one_call_root (S := ℂ) (fun _ => (-1 : ℝ)) (1 / 2) (by norm_num) n
    Complex.I Complex.reLm Complex.imLm (by simp)
    standard_real_complex_recovery.1 standard_real_complex_recovery.2
    (left X) (left Y) (imaginaryPart (right X)) (imaginaryPart (right Y))
    (realPart (right X)) (realPart (right Y)) (imaginary_left n X hx) (imaginary_left n Y hy)
    (imaginary_part_is_imaginary n (right X)) (imaginary_part_is_imaginary n (right Y))
  dsimp only at hone
  have hhalf : algebraMap ℝ ℂ (1 / 2 : ℝ) = (1 / 2 : ℂ) := by norm_num
  have hparam : (fun _ : ℕ => algebraMap ℝ ℂ (-1 : ℝ)) = (fun _ => (-1 : ℂ)) := by
    funext k
    norm_num
  rw [hparam, hhalf, ← scalar_imaginary_split n (right X), ← scalar_imaginary_split n (right Y), pair_halves, pair_halves] at hone
  rw [standard_real_kernel_node_correct]
  dsimp only [standardRealKernelNodeValue]
  simp_rw [hchild, standard_real_kernel_child_decode]
  change nonrecursive (fun _ => (-1 : ℝ)) n X Y +
    pair (projectCoefficients Complex.reLm n Z) (-projectCoefficients Complex.imLm n Z) =
      alternating (fun _ => (-1 : ℝ)) (1 / 2) (n + 1) X Y
  rw [hone]
  apply halves_ext n <;> simp [nonrecursive, Z] <;> abel

theorem standard_real_kernel_program_alternating : Statements.StandardRealKernelProgramAlternating := by
  intro choices n
  rcases n with _ | (_ | (_ | n))
  · intro input
    change insertNonunit 0 ((packedRootZero (R := ℝ) 0).run input) = _
    rw [(packed_root_zero_correct (R := ℝ) 0).2.2.2.2.2]
    exact (alternating_zero (fun _ => (-1 : ℝ)) (1 / 2) _ _).symm
  · intro input
    change insertNonunit 1 ((packedRootZero (R := ℝ) 1).run input) = _
    rw [(packed_root_zero_correct (R := ℝ) 1).2.2.2.2.2]
    exact (alternating_one (fun _ => (-1 : ℝ)) (1 / 2) (by norm_num) _ _
      (insert_nonunit_is_imaginary 1 _) (insert_nonunit_is_imaginary 1 _)).symm
  · intro input
    rw [standardRealKernelProgram, packed_root_relabel_correct, standard_b_program_correct,
      standard_nonrecursive_bridge, packed_root_read_correct, packed_root_read_correct]
    exact base_two_correct (fun _ => (-1 : ℝ)) (1 / 2) (by norm_num) _ _
      (insert_nonunit_is_imaginary 2 _) (insert_nonunit_is_imaginary 2 _)
  · exact standard_real_kernel_node_alternating choices (n + 2) (choices.tower.pivot (n + 1))
      (standardComplexKernelProgram choices (n + 2)) (standard_complex_kernel_program_alternating choices (n + 2))

theorem standard_real_kernel_recursive_counts : Statements.StandardRealKernelRecursiveCounts := by
  intro choices k hk
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 2 := ⟨k - 2, by omega⟩
  exact standard_real_kernel_node_counts choices (j + 2) (choices.tower.pivot (j + 1))
    (standardComplexKernelProgram choices (j + 2))

theorem standard_real_kernel_small_counts : Statements.StandardRealKernelSmallCounts := by
  intro choices
  have hcard : Fintype.card (NonunitIndex 1) = 1 := by rw [nonunit_index_card]; norm_num
  have hb := standard_b_program_counts (R := ℝ) (choices.tower.pivot 0)
  rw [hcard] at hb
  norm_num at hb
  have hs := select_program_counts (standardBProgram (R := ℝ) (choices.tower.pivot 0))
    (choices.tower.layout.split 1) (choices.tower.layout.split 1).symm
  have hf := fine_select_program_counts (standardBProgram (R := ℝ) (choices.tower.pivot 0))
    (choices.tower.layout.split 1) (choices.tower.layout.split 1).symm
  have hcomplex := standard_complex_kernel_small_counts choices
  have hr := standard_real_kernel_recursive_counts choices 2 (by decide)
  rw [hcomplex.1, hcomplex.2.1, hcomplex.2.2.1, hcomplex.2.2.2.1, hcomplex.2.2.2.2.1] at hr
  norm_num at hr
  refine ⟨hs.2.1.trans hb.1, hs.2.2.1.trans hb.2.1, hf.2.trans hb.2.2.1,
    hf.1.trans hb.2.2.2.1, ?_, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩
  calc
    (standardRealKernelProgram choices 2).auxiliaryStorage =
        (standardBProgram (R := ℝ) (choices.tower.pivot 0)).auxiliaryStorage +
        Fintype.card (SharpBIndex (NonunitIndex 1)) + 1 := hs.2.2.2.2
    _ = 24 := by rw [hb.2.2.2.2]; norm_num [SharpBIndex, hcard]

theorem standard_real_kernel_storage : Statements.StandardRealKernelStorage := by
  intro choices n
  rcases n with _ | (_ | (_ | n))
  · rw [show (standardRealKernelProgram choices 0).auxiliaryStorage = 1 from
      (packed_root_zero_correct (R := ℝ) 0).2.2.2.2.1]
    norm_num
  · rw [show (standardRealKernelProgram choices 1).auxiliaryStorage = 1 from
      (packed_root_zero_correct (R := ℝ) 1).2.2.2.2.1]
    norm_num
  · rw [(standard_real_kernel_small_counts choices).2.2.2.2.1]
    norm_num
  · change (standardRealKernelNode choices (n + 2) (choices.tower.pivot (n + 1))
      (standardComplexKernelProgram choices (n + 2))).auxiliaryStorage ≤ _
    rw [(standard_real_kernel_node_counts choices (n + 2) (choices.tower.pivot (n + 1))
      (standardComplexKernelProgram choices (n + 2))).2.2.2.2]
    have h := standard_complex_kernel_storage choices (n + 2)
    have hp : 0 < 2 ^ (n + 2) := pow_pos (by decide) _
    have hpow : 2 ^ (n + 3) = 2 ^ (n + 2) * 2 := pow_succ 2 (n + 2)
    rw [hpow]
    omega

end MachineProofs.CayleyDickson.Proofs

module

public import specs.«2609.11588».StandardComplexKernel
public import proofs.«2609.11588».StandardComplexNode
public import proofs.«2609.11588».OctonionCoordinates
public import proofs.«2609.11588».PackedKernel

/-! Proofs of the complete standard complex kernel specified in
`specs/2609.11588/StandardComplexKernel.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u

theorem standard_complex_kernel_choices_exist : Statements.StandardComplexKernelChoicesExist := by
  obtain ⟨tower⟩ := packed_kernel_choices_exist
  obtain ⟨octonion⟩ := octonion_coordinate_layout_exists
  exact ⟨⟨tower, octonion⟩⟩

theorem standard_pairing_weights {R : Type u} [CommRing R] :
    Statements.StandardPairingWeights (R := R) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    simp [pairingWeights, ih, pair]

theorem standard_nonrecursive_bridge {R : Type u} [CommRing R] :
    Statements.StandardNonrecursiveBridge (R := R) := by
  intro n x y
  have h := packed_nonrecursive_bridge (fun _ => (-1 : R)) n x y
  rw [standard_pairing_weights] at h
  exact h

theorem standard_complex_kernel_relabel_decode : Statements.StandardComplexKernelRelabelDecode := by
  intro choices n p input
  rw [standardComplexKernelRelabel, select_program_correct]
  change insertNonunit (n + 1) (joinNonunit choices.tower.layout n
    (standardComplexArray (p.run (standardComplexKernelReadInput choices n input)))) = _
  exact insert_join_nonunit choices.tower.layout n _

theorem standard_complex_kernel_read_decode : Statements.StandardComplexKernelReadDecode := by
  intro choices n input side
  change unpackSharp n (splitNonunit choices.tower.layout n (standardComplexArray (fun j => input (side, j)))) = _
  exact unpack_split_nonunit choices.tower.layout n _

theorem standard_complex_kernel_zero_correct : Statements.StandardComplexKernelZeroCorrect := by
  intro n
  have hc := tabulate_program_correct (ι := Bool × (NonunitIndex n × Bool)) 1 (fun _ : Fin 1 => (0 : ℝ))
    (fun _ : NonunitIndex n × Bool => InputOperation.constant 0)
  have hm := tabulate_program_counts (ι := Bool × (NonunitIndex n × Bool)) 1 (fun _ : Fin 1 => (0 : ℝ))
    (fun _ : NonunitIndex n × Bool => InputOperation.constant 0)
  have hl := tabulate_program_linear_counts (ι := Bool × (NonunitIndex n × Bool)) 1 (fun _ : Fin 1 => (0 : ℝ))
    (fun _ : NonunitIndex n × Bool => InputOperation.constant 0)
  have hv : (standardComplexKernelZero n).Computes (fun _ _ => 0) := by
    simpa only [standardComplexKernelZero, InputOperation.eval] using hc
  have hM : (standardComplexKernelZero n).variableProducts = 0 := by
    simpa [standardComplexKernelZero, InputOperation.variableProducts] using hm.2.1
  have hA : (standardComplexKernelZero n).additions = 0 := by
    simpa [standardComplexKernelZero, InputOperation.additions] using hl.1
  have hE : (standardComplexKernelZero n).fineFixedScalarProducts = 0 :=
    fine_free_pool_program _ (fun _ => fine_scalar_values.1)
  have ht := fine_program_counts (standardComplexKernelZero n)
  refine ⟨hv, hM, hA, hE, by omega, rfl, ?_⟩
  intro input
  rw [hv input]
  have hz : standardComplexArray (fun _ : NonunitIndex n × Bool => (0 : ℝ)) = 0 := by
    funext i
    apply Complex.ext <;> rfl
  rw [hz]
  exact (insertNonunit n).map_zero

theorem standard_complex_kernel_child_decode : Statements.StandardComplexKernelChildDecode := by
  intro choices n input sign side
  let I := standardComplexKernelReadInput choices n input
  let x := standardBComplexOperand I side
  have hv : standardComplexArray (fun j => standardComplexKernelChildInput choices n input sign (side, j)) =
      (fun i => x (.inl i)) + (if sign then -Complex.I else Complex.I) • (fun i => x (.inr (.inr i))) := by
    funext i
    have h := standard_complex_operand_decode I side (finTwoEquiv.symm sign) i
    rw [standard_complex_operand_correct] at h
    cases side <;> cases sign <;>
      simpa [standardComplexArray, standardComplexKernelChildInput, standardComplexChildInput,
        pairedInput, x, I, sub_eq_add_neg, neg_mul] using h
  change insertNonunit n (standardComplexArray (fun j => standardComplexKernelChildInput choices n input sign (side, j))) = _
  rw [hv, (insertNonunit n).map_add, (insertNonunit n).map_smul]
  rw [← unpack_sharp_left_nonunit n x, ← unpack_sharp_right_imaginary_nonunit n x]
  change left (unpackSharp n (standardBComplexOperand I side)) +
    (if sign then -Complex.I else Complex.I) • imaginaryPart (right (unpackSharp n (standardBComplexOperand I side))) = _
  rw [show unpackSharp n (standardBComplexOperand I side) = standardComplexKernelOperand (n + 1) input side from
    standard_complex_kernel_read_decode choices n input side]

theorem standard_complex_kernel_node_decode : Statements.StandardComplexKernelNodeDecode := by
  intro choices n pivot child input
  let I := standardComplexKernelReadInput choices n input
  rw [standardComplexKernelNode, standard_complex_kernel_relabel_decode]
  have hd : standardComplexArray ((standardComplexNodeProgram pivot child).run I) =
      sharpRecombinationValue (1 / 2) (-(Complex.I / 2)) (standardComplexNodeDecoded child I) :=
    funext (standard_complex_node_complex pivot child I)
  rw [show standardComplexArray ((standardComplexNodeProgram pivot child).run
    (standardComplexKernelReadInput choices n input)) = _ from hd]
  rw [standardComplexNodeDecoded, packed_recombination_bridge, standard_nonrecursive_bridge]
  dsimp only [I]
  rw [standard_complex_kernel_read_decode, standard_complex_kernel_read_decode]
  simp only [neg_neg]
  rfl

theorem standard_complex_kernel_node_counts : Statements.StandardComplexKernelNodeCounts := by
  intro choices n pivot child
  have hc := standard_complex_node_counts pivot child
  have hs := select_program_counts (standardComplexNodeProgram pivot child)
    (fun j => (choices.tower.layout.split n j.1, j.2))
    (fun o : NonunitIndex (n + 1) × Bool => ((choices.tower.layout.split n).symm o.1, o.2))
  have hf := fine_select_program_counts (standardComplexNodeProgram pivot child)
    (fun j => (choices.tower.layout.split n j.1, j.2))
    (fun o : NonunitIndex (n + 1) × Bool => ((choices.tower.layout.split n).symm o.1, o.2))
  rw [nonunit_index_card] at hc
  refine ⟨hs.2.1.trans hc.1, hs.2.2.1.trans hc.2.1, hf.2.trans hc.2.2.1,
    hf.1.trans hc.2.2.2.1, ?_⟩
  calc
    (standardComplexKernelNode choices n pivot child).auxiliaryStorage =
        (standardComplexNodeProgram pivot child).auxiliaryStorage +
        Fintype.card (StandardBComplexOutput (NonunitIndex n)) + 1 := hs.2.2.2.2
    _ = child.auxiliaryStorage + 108 * (2 ^ n - 1) + 53 := by
      rw [hc.2.2.2.2]
      simp only [StandardBComplexOutput, SharpBIndex, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_unit, nonunit_index_card]
      omega

theorem standard_complex_kernel_node_alternating : Statements.StandardComplexKernelNodeAlternating := by
  intro choices n pivot child hchild input
  rw [standard_complex_kernel_node_decode]
  dsimp only [standardComplexKernelNodeValue]
  simp_rw [hchild, standard_complex_kernel_child_decode]
  have hc : -((1 / 2 : ℂ) * -Complex.I) = Complex.I / 2 := by ring
  have hi : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I]; norm_num
  have h := recombine_correct (fun _ => (-1 : ℂ)) (1 / 2) (by norm_num) n Complex.I (-Complex.I)
    (standardComplexKernelOperand (n + 1) input false) (standardComplexKernelOperand (n + 1) input true)
    Complex.I_mul_I hi (insert_nonunit_is_imaginary (n + 1) _) (insert_nonunit_is_imaginary (n + 1) _)
  simpa only [recombine, twoCalls, hc, Bool.false_eq_true, ite_false, ite_true] using h

theorem standard_complex_kernel_program_alternating : Statements.StandardComplexKernelProgramAlternating := by
  intro choices n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | (_ | (_ | (_ | n)))
    · intro input
      change insertNonunit 0 (standardComplexArray ((standardComplexKernelZero 0).run input)) = _
      rw [(standard_complex_kernel_zero_correct 0).2.2.2.2.2.2 input]
      exact (alternating_zero (fun _ => (-1 : ℂ)) (1 / 2) _ _).symm
    · intro input
      change insertNonunit 1 (standardComplexArray ((standardComplexKernelZero 1).run input)) = _
      rw [(standard_complex_kernel_zero_correct 1).2.2.2.2.2.2 input]
      exact (alternating_one (fun _ => (-1 : ℂ)) (1 / 2) (by norm_num) _ _
        (insert_nonunit_is_imaginary 1 _) (insert_nonunit_is_imaginary 1 _)).symm
    · intro input
      change insertNonunit 2 (standardComplexArray ((standardComplexKernelRelabel choices 1
        (standardComplexBProgram (choices.tower.pivot 0))).run input)) = _
      rw [standard_complex_kernel_relabel_decode]
      let I := standardComplexKernelReadInput choices 1 input
      have hb : standardComplexArray ((standardComplexBProgram (choices.tower.pivot 0)).run I) =
          sharpBValue (-1 : ℂ) (fun _ => 1) (standardBComplexOperand I false) (standardBComplexOperand I true) :=
        funext (standard_complex_b_program_complex (choices.tower.pivot 0) I)
      rw [show standardComplexArray ((standardComplexBProgram (choices.tower.pivot 0)).run
        (standardComplexKernelReadInput choices 1 input)) = _ from hb, standard_nonrecursive_bridge]
      dsimp only [I]
      rw [standard_complex_kernel_read_decode, standard_complex_kernel_read_decode]
      exact base_two_correct (fun _ => (-1 : ℂ)) (1 / 2) (by norm_num) _ _
        (insert_nonunit_is_imaginary 2 _) (insert_nonunit_is_imaginary 2 _)
    · exact octonion_coordinates_program_alternating choices.octonion
    · exact standard_complex_kernel_node_alternating choices (n + 3) (choices.tower.pivot (n + 2))
        (standardComplexKernelProgram choices (n + 3)) (ih (n + 3) (by omega))

theorem standard_complex_kernel_small_counts : Statements.StandardComplexKernelSmallCounts := by
  intro choices
  have hcard : Fintype.card (NonunitIndex 1) = 1 := by rw [nonunit_index_card]; norm_num
  have hb := standard_complex_b_program_counts (choices.tower.pivot 0)
  rw [hcard] at hb
  norm_num at hb
  have hs := select_program_counts (standardComplexBProgram (choices.tower.pivot 0))
    (fun j => (choices.tower.layout.split 1 j.1, j.2))
    (fun o : NonunitIndex 2 × Bool => ((choices.tower.layout.split 1).symm o.1, o.2))
  have hf := fine_select_program_counts (standardComplexBProgram (choices.tower.pivot 0))
    (fun j => (choices.tower.layout.split 1 j.1, j.2))
    (fun o : NonunitIndex 2 × Bool => ((choices.tower.layout.split 1).symm o.1, o.2))
  have ho := octonion_coordinates_program_counts choices.octonion
  refine ⟨hs.2.1.trans hb.1, hs.2.2.1.trans hb.2.1, hf.2.trans hb.2.2.1,
    hf.1.trans hb.2.2.2.1, ?_, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2⟩
  calc
    (standardComplexKernelProgram choices 2).auxiliaryStorage =
        (standardComplexBProgram (choices.tower.pivot 0)).auxiliaryStorage +
        Fintype.card (StandardBComplexOutput (NonunitIndex 1)) + 1 := hs.2.2.2.2
    _ = 95 := by
      rw [hb.2.2.2.2]
      norm_num [StandardBComplexOutput, SharpBIndex, hcard]

theorem standard_complex_kernel_recurrences : Statements.StandardComplexKernelRecurrences := by
  intro choices k hk
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 3 := ⟨k - 3, by omega⟩
  have h := standard_complex_kernel_node_counts choices (j + 3) (choices.tower.pivot (j + 2))
    (standardComplexKernelProgram choices (j + 3))
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem standard_complex_kernel_storage : Statements.StandardComplexKernelStorage := by
  intro choices k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | (_ | (_ | (_ | k)))
    · rw [show (standardComplexKernelProgram choices 0).auxiliaryStorage = 1 from
        (standard_complex_kernel_zero_correct 0).2.2.2.2.2.1]
      norm_num
    · rw [show (standardComplexKernelProgram choices 1).auxiliaryStorage = 1 from
        (standard_complex_kernel_zero_correct 1).2.2.2.2.2.1]
      norm_num
    · rw [(standard_complex_kernel_small_counts choices).2.2.2.2.1]
      norm_num
    · rw [(standard_complex_kernel_small_counts choices).2.2.2.2.2.2.2.2.2]
      norm_num
    · change (standardComplexKernelNode choices (k + 3) (choices.tower.pivot (k + 2))
        (standardComplexKernelProgram choices (k + 3))).auxiliaryStorage ≤ _
      rw [(standard_complex_kernel_node_counts choices (k + 3) (choices.tower.pivot (k + 2))
        (standardComplexKernelProgram choices (k + 3))).2.2.2.2]
      have h := ih (k + 3) (by omega)
      have hp : 0 < 2 ^ (k + 3) := pow_pos (by decide) _
      have hpow : 2 ^ (k + 4) = 2 ^ (k + 3) * 2 := pow_succ 2 (k + 3)
      rw [hpow]
      omega

end MachineProofs.CayleyDickson.Proofs

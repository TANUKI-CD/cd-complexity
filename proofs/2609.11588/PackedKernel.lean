module

public import specs.«2609.11588».PackedKernel
public import proofs.«2609.11588».SharpKernelStep
public import proofs.«2609.11588».PackedRecombination
public import proofs.«2609.11588».ArithmeticBounds
public import proofs.Arithmetic.Ports

/-! Proofs of the sharp recursively expanded kernel specified in
`specs/2609.11588/PackedKernel.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

omit [CommRing R] [CommRing S] [Algebra R S] in
theorem packed_kernel_choices_exist : Statements.PackedKernelChoicesExist := by
  obtain ⟨layout⟩ := packed_tower_layout_exists
  exact ⟨{ layout := layout, pivot := fun n => Classical.choice (nonunit_index_nonempty (n + 1) (by omega)) }⟩

theorem packed_kernel_relabel_decode : Statements.PackedKernelRelabelDecode (R := R) (S := S) := by
  intro model choices n p input
  rw [packedKernelRelabel, select_program_correct]
  change insertNonunit (n + 1) (joinNonunit choices.layout n
    (decodeArray model (p.run (packedKernelReadInput model choices n input)))) = _
  exact insert_join_nonunit choices.layout n _

theorem packed_kernel_read_decode : Statements.PackedKernelReadDecode (R := R) (S := S) := by
  intro model choices n input side
  change unpackSharp n (splitNonunit choices.layout n (decodeArray model (fun j => input (side, j)))) = _
  exact unpack_split_nonunit choices.layout n _

theorem packed_kernel_zero_correct : Statements.PackedKernelZeroCorrect (R := R) (S := S) := by
  intro model n
  have h := tabulate_program_correct (ι := Bool × (NonunitIndex n × Fin model.dimension))
    1 (fun _ : Fin 1 => (0 : R)) (fun _ : NonunitIndex n × Fin model.dimension => InputOperation.constant 0)
  have hm := tabulate_program_counts (ι := Bool × (NonunitIndex n × Fin model.dimension))
    1 (fun _ : Fin 1 => (0 : R)) (fun _ : NonunitIndex n × Fin model.dimension => InputOperation.constant 0)
  have hl := tabulate_program_linear_counts (ι := Bool × (NonunitIndex n × Fin model.dimension))
    1 (fun _ : Fin 1 => (0 : R)) (fun _ : NonunitIndex n × Fin model.dimension => InputOperation.constant 0)
  have hc : (packedKernelZero model n).Computes (fun _ _ => 0) := by
    simpa only [packedKernelZero, InputOperation.eval] using h
  refine ⟨hc, ?_, ?_, ?_, rfl, ?_⟩
  · simpa [packedKernelZero, InputOperation.variableProducts] using hm.2.1
  · simpa [packedKernelZero, InputOperation.additions] using hl.1
  · simpa [packedKernelZero, InputOperation.fixedScalarProducts] using hl.2
  · intro input
    rw [hc input]
    have hz : decodeArray model (fun _ : NonunitIndex n × Fin model.dimension => (0 : R)) = 0 := by
      funext i
      exact (coefficientDecode model).map_zero
    rw [hz]
    exact (insertNonunit n).map_zero

theorem packed_kernel_child_decode : Statements.PackedKernelChildDecode (R := R) (S := S) := by
  intro model data n input sign side
  have h := packed_operand_preparation_bridge model (data.root (n + 1)) n
    (packedKernelReadInput model data.choices n input) sign side
  rw [sharp_operand_program_correct] at h
  change insertNonunit n (decodeArray model (fun j => packedKernelChildInput model data n input sign (side, j))) =
    left (unpackSharp n (decodeArray model (fun j => packedKernelReadInput model data.choices n input (side, j)))) +
      (if sign then -(data.root (n + 1)) else data.root (n + 1)) •
        imaginaryPart (right (unpackSharp n (decodeArray model (fun j => packedKernelReadInput model data.choices n input (side, j))))) at h
  rw [packed_kernel_read_decode] at h
  exact h

theorem packed_kernel_node_decode : Statements.PackedKernelNodeDecode (R := R) (S := S) := by
  intro model data n pivot child input
  let I := packedKernelReadInput model data.choices n input
  let step := packedKernelStepData model data n pivot child
  rw [packedKernelNode, packed_kernel_relabel_decode, sharp_kernel_step_program_decode]
  have hd : decodeArray model (sharpStepData model step I) =
      Sum.elim (decodeArray model (step.nonrecursive.run I))
        (fun j => decodeArray model (child.run (packedKernelChildInput model data n input j.1)) j.2) := by
    funext j
    rcases j with a | ⟨sign, i⟩ <;> rfl
  change unpackSharp n (sharpRecombinationValue (algebraMap R S data.half)
    (algebraMap R S data.half * data.rootInv (n + 1)) (decodeArray model (sharpStepData model step I))) = _
  rw [hd, packed_recombination_bridge]
  have hb : unpackSharp n (decodeArray model (step.nonrecursive.run I)) =
      nonrecursive (fun k => algebraMap R S (data.parameter k)) n
        (unpackSharp n (decodeArray model (fun j => I (false, j))))
        (unpackSharp n (decodeArray model (fun j => I (true, j)))) := by
    have h := packed_fusion_program_correct model data.beta data.beta_pos data.formula data.parameter n pivot I
    simpa only [step, packedKernelStepData, decode_unpack_coefficient_sharp] using h
  rw [hb]
  change nonrecursive (fun k => algebraMap R S (data.parameter k)) n
      (unpackSharp n (decodeArray model (fun j => packedKernelReadInput model data.choices n input (false, j))))
      (unpackSharp n (decodeArray model (fun j => packedKernelReadInput model data.choices n input (true, j)))) + _ = _
  rw [packed_kernel_read_decode, packed_kernel_read_decode]
  rfl

theorem packed_kernel_node_counts : Statements.PackedKernelNodeCounts (R := R) (S := S) := by
  intro model data n pivot child
  let step := packedKernelStepData model data n pivot child
  have hc := sharp_kernel_step_program_counts model step
  have hs := select_program_counts (sharpKernelStepProgram model step)
    (packedKernelRead model data.choices n) (packedKernelOutput model data.choices n)
  have hb := packed_fusion_program_resources model data.beta data.beta_pos data.formula data.parameter n pivot
  have hm : 1 ≤ 2 ^ n - 1 := by
    have h := Fintype.card_pos_iff.mpr (⟨pivot⟩ : Nonempty (NonunitIndex n))
    rw [nonunit_index_card] at h
    exact h
  have htable := call_table_bound model.dimension data.beta (2 ^ n - 1) model.dimension_pos data.beta_pos hm
  rw [Nat.sub_add_cancel (show 1 ≤ 2 ^ n by omega)] at htable
  have hfixed := (coefficient_fixed_source_bounds model step.inverseTwoRoot).2.1
  rw [(efficient_coefficient_fixed_correct model step.inverseTwoRoot).2.2.1] at hfixed
  have hA := Nat.mul_le_mul_left (3 * (2 ^ n - 1)) hfixed
  have hE := Nat.mul_le_mul_left (3 * (2 ^ n - 1))
    (show model.dimension ^ 2 ≤ model.dimension ^ 3 + model.dimension ^ 2 by omega)
  rw [nonunit_index_card] at hc
  have hM : (packedKernelNode model data n pivot child).variableProducts =
      6 * data.beta * (2 ^ n - 1) + 2 * child.variableProducts := by
    refine hs.2.1.trans (hc.1.trans ?_)
    exact congrArg (fun a => a + 2 * child.variableProducts) hb.2.1
  refine ⟨hM, ?_, ?_⟩
  · have hp : (packedKernelNode model data n pivot child).additions =
        step.nonrecursive.additions + 2 * child.additions +
          3 * (2 ^ n - 1) * model.dimension * (model.dimension - 1) + 8 * (2 ^ n - 1) * model.dimension := hs.2.2.1.trans hc.2.1
    calc
      _ ≤ callAdditionTable model.dimension data.beta (2 ^ n - 1) + 2 * child.additions := by
        rw [hp]
        dsimp only [step, packedKernelStepData]
        rw [hb.2.2.1]
        unfold callAdditionTable
        nlinarith only [hA]
      _ ≤ arithmeticKappaA model.dimension data.beta * 2 ^ n + 2 * child.additions := Nat.add_le_add_right htable.1 _
  · have hp : (packedKernelNode model data n pivot child).fixedScalarProducts =
        step.nonrecursive.fixedScalarProducts + 2 * child.fixedScalarProducts +
          3 * (2 ^ n - 1) * model.dimension ^ 2 + (2 ^ n - 1) * model.dimension := hs.2.2.2.1.trans hc.2.2
    calc
      _ ≤ callFixedTable model.dimension data.beta (2 ^ n - 1) + 2 * child.fixedScalarProducts := by
        rw [hp]
        dsimp only [step, packedKernelStepData]
        rw [hb.2.2.2.1]
        unfold callFixedTable
        nlinarith only [hE]
      _ ≤ arithmeticKappaE model.dimension data.beta * 2 ^ n + 2 * child.fixedScalarProducts := Nat.add_le_add_right htable.2 _

theorem packed_kernel_program_correct : Statements.PackedKernelProgramCorrect (R := R) (S := S) := by
  intro model data n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact (packed_kernel_zero_correct model 0).2.2.2.2.2
    | succ n =>
      cases n with
      | zero => exact (packed_kernel_zero_correct model 1).2.2.2.2.2
      | succ n =>
        cases n with
        | zero =>
          intro input
          rw [packedKernelProgram, packed_kernel_relabel_decode]
          have h := packed_fusion_program_correct model data.beta data.beta_pos data.formula data.parameter 1
            (data.choices.pivot 0) (packedKernelReadInput model data.choices 1 input)
          simp_rw [decode_unpack_coefficient_sharp] at h
          rw [h, packed_kernel_read_decode, packed_kernel_read_decode]
          rfl
        | succ n =>
          intro input
          change insertNonunit (n + 3) (decodeArray model ((packedKernelNode model data (n + 2)
            (data.choices.pivot (n + 1)) (packedKernelProgram model data (n + 2))).run input)) = _
          rw [packed_kernel_node_decode]
          unfold packedKernelNodeValue
          rw [ih (n + 2) (by omega), ih (n + 2) (by omega)]
          simp_rw [packed_kernel_child_decode]
          rfl

theorem packed_kernel_program_separated : Statements.PackedKernelProgramSeparated (R := R) (S := S) := by
  intro model data n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact program_zero_products_separated _ (packed_kernel_zero_correct model 0).2.1
    | succ n =>
      cases n with
      | zero => exact program_zero_products_separated _ (packed_kernel_zero_correct model 1).2.1
      | succ n =>
        cases n with
        | zero =>
          exact select_program_separated _
            (packed_fusion_program_resources model data.beta data.beta_pos data.formula data.parameter 1 (data.choices.pivot 0)).1 _ _
        | succ n =>
          exact select_program_separated _ (sharp_kernel_step_program_separated model _
            (packed_fusion_program_resources model data.beta data.beta_pos data.formula data.parameter (n + 2) (data.choices.pivot (n + 1))).1
            (ih (n + 2) (by omega))) _ _

theorem packed_kernel_program_variable_products : Statements.PackedKernelProgramVariableProducts (R := R) (S := S) := by
  intro model data n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hs := select_program_counts
      (packedFusionProgram model data.beta data.beta_pos data.formula data.parameter 1 (data.choices.pivot 0))
      (packedKernelRead model data.choices 1) (packedKernelOutput model data.choices 1)
    have hm := (packed_fusion_program_resources model data.beta data.beta_pos data.formula data.parameter 1 (data.choices.pivot 0)).2.1
    change (packedKernelRelabel model data.choices 1 _).variableProducts = _
    rw [packedKernelRelabel, hs.2.1, hm]
    norm_num
  | succ n hn ih =>
    have h := (packed_kernel_node_counts model data (n - 2 + 2) (data.choices.pivot (n - 2 + 1))
      (packedKernelProgram model data (n - 2 + 2))).1
    have he : n - 2 + 2 = n := by omega
    have he' : n - 2 + 3 = n + 1 := by omega
    have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ]
      ring
    change (packedKernelProgram model data (n - 2 + 3)).variableProducts = _ at h
    rw [he', he, ih] at h
    have hc : 6 * data.beta * (2 ^ n - 1) + 6 * data.beta = 6 * data.beta * 2 ^ n := by
      calc
        _ = (6 * data.beta) * (2 ^ n - 1 + 1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ 2 ^ n by have : 0 < 2 ^ n := pow_pos (by decide) n; omega)]
    rw [h, show n + 1 - 2 = n - 2 + 1 by omega, show n + 1 - 1 = n by omega]
    rw [hp] at hc ⊢
    nlinarith only [hc]

theorem packed_kernel_program_linear_bounds : Statements.PackedKernelProgramLinearBounds (R := R) (S := S) := by
  intro model data n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hs := select_program_counts
      (packedFusionProgram model data.beta data.beta_pos data.formula data.parameter 1 (data.choices.pivot 0))
      (packedKernelRead model data.choices 1) (packedKernelOutput model data.choices 1)
    have hb := packed_fusion_call_bound model data.beta data.beta_pos data.formula data.parameter 1 (data.choices.pivot 0)
    constructor
    · change (packedKernelRelabel model data.choices 1 _).additions ≤ _
      simpa only [packedKernelRelabel, hs.2.2.1, Nat.reduceSub, one_mul] using hb.1
    · change (packedKernelRelabel model data.choices 1 _).fixedScalarProducts ≤ _
      simpa only [packedKernelRelabel, hs.2.2.2.1, Nat.reduceSub, one_mul] using hb.2
  | succ n hn ih =>
    have h := packed_kernel_node_counts model data (n - 2 + 2) (data.choices.pivot (n - 2 + 1))
      (packedKernelProgram model data (n - 2 + 2))
    have he : n - 2 + 2 = n := by omega
    have he' : n - 2 + 3 = n + 1 := by omega
    change (packedKernelProgram model data (n - 2 + 3)).variableProducts = _ ∧
      (packedKernelProgram model data (n - 2 + 3)).additions ≤ _ ∧
      (packedKernelProgram model data (n - 2 + 3)).fixedScalarProducts ≤ _ at h
    rw [he', he] at h
    have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ]
      ring
    have hbudget (κ : ℕ) : κ * 2 ^ n + 2 * ((n - 1) * κ * 2 ^ (n - 1)) = n * κ * 2 ^ n := by
      calc
        _ = (n - 1 + 1) * κ * 2 ^ n := by rw [hp]; ring
        _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ n by omega)]
    constructor
    · calc
        _ ≤ arithmeticKappaA model.dimension data.beta * 2 ^ n + 2 * ((n - 1) * arithmeticKappaA model.dimension data.beta * 2 ^ (n - 1)) :=
          h.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ih.1) _)
        _ = _ := by rw [hbudget]; simp
    · calc
        _ ≤ arithmeticKappaE model.dimension data.beta * 2 ^ n + 2 * ((n - 1) * arithmeticKappaE model.dimension data.beta * 2 ^ (n - 1)) :=
          h.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ih.2) _)
        _ = _ := by rw [hbudget]; simp

theorem packed_kernel_node_storage : Statements.PackedKernelNodeStorage (R := R) (S := S) := by
  intro model data n pivot child
  let step := packedKernelStepData model data n pivot child
  have hc := (select_program_counts (sharpKernelStepProgram model step)
    (packedKernelRead model data.choices n) (packedKernelOutput model data.choices n)).2.2.2.2
  have hs := sharp_kernel_step_program_storage model step
  change (packedKernelNode model data n pivot child).auxiliaryStorage =
    (sharpKernelStepProgram model step).auxiliaryStorage + Fintype.card (SharpBIndex (NonunitIndex n) × Fin model.dimension) + 1 at hc
  rw [hc, hs, Fintype.card_prod, sharp_b_index_card, nonunit_index_card, Fintype.card_fin]
  dsimp only [step, packedKernelStepData]
  ring

theorem packed_kernel_node_storage_bound : Statements.PackedKernelNodeStorageBound (R := R) (S := S) := by
  intro model data n pivot child
  have hb := (packed_fusion_program_resources model data.beta data.beta_pos data.formula data.parameter n pivot).2.2.2.2
  have hp : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel (by have : 0 < 2 ^ n := pow_pos (by decide) n; omega)
  rw [packed_kernel_node_storage]
  calc
    _ ≤ (9 * data.beta * model.dimension + 19 * data.beta + 7 * model.dimension + 29) * (2 ^ n - 1) +
        child.auxiliaryStorage + 3 * (2 ^ n - 1) * model.dimension ^ 2 + 30 * (2 ^ n - 1) * model.dimension +
        6 * model.dimension + 11 := by omega
    _ ≤ child.auxiliaryStorage + packedKernelStorageConstant model data * (2 ^ n - 1 + 1) := by
      unfold packedKernelStorageConstant
      nlinarith
    _ = _ := by rw [hp]

theorem packed_kernel_program_storage : Statements.PackedKernelProgramStorage (R := R) (S := S) := by
  intro model data n
  have hconst : 1 ≤ packedKernelStorageConstant model data := by unfold packedKernelStorageConstant; omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      change (packedKernelZero model 0).auxiliaryStorage ≤ _
      rw [(packed_kernel_zero_correct model 0).2.2.2.2.1]
      simpa using hconst
    | succ n =>
      cases n with
      | zero =>
        change (packedKernelZero model 1).auxiliaryStorage ≤ _
        rw [(packed_kernel_zero_correct model 1).2.2.2.2.1]
        norm_num
        omega
      | succ n =>
        cases n with
        | zero =>
          let p := packedFusionProgram model data.beta data.beta_pos data.formula data.parameter 1 (data.choices.pivot 0)
          have hb := (packed_fusion_program_resources model data.beta data.beta_pos data.formula data.parameter 1 (data.choices.pivot 0)).2.2.2.2
          have hs := (select_program_counts p (packedKernelRead model data.choices 1) (packedKernelOutput model data.choices 1)).2.2.2.2
          have hcard : Fintype.card (SharpBIndex (NonunitIndex 1) × Fin model.dimension) = 3 * model.dimension := by
            rw [Fintype.card_prod, packed_sharp_index_card, Fintype.card_fin]
            norm_num
          change (selectProgram p (packedKernelRead model data.choices 1) (packedKernelOutput model data.choices 1)).auxiliaryStorage ≤ _
          rw [hs, hcard]
          norm_num only [Nat.reducePow, Nat.reduceSub, Nat.mul_one] at hb ⊢
          unfold packedKernelStorageConstant
          change p.auxiliaryStorage ≤ _ at hb
          nlinarith
        | succ n =>
          change (packedKernelNode model data (n + 2) (data.choices.pivot (n + 1)) (packedKernelProgram model data (n + 2))).auxiliaryStorage ≤ _
          calc
            _ ≤ (packedKernelProgram model data (n + 2)).auxiliaryStorage + packedKernelStorageConstant model data * 2 ^ (n + 2) :=
              packed_kernel_node_storage_bound model data (n + 2) _ _
            _ ≤ packedKernelStorageConstant model data * 2 ^ (n + 2) + packedKernelStorageConstant model data * 2 ^ (n + 2) :=
              Nat.add_le_add_right (ih (n + 2) (by omega)) _
            _ = _ := by rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]; ring

theorem packed_kernel_program_time_bound : Statements.PackedKernelProgramTimeBound (R := R) (S := S) := by
  intro model data n hn
  have hM := packed_kernel_program_variable_products model data n hn
  have hlin := packed_kernel_program_linear_bounds model data n hn
  have hp : 1 ≤ 2 ^ (n - 1) := by have : 0 < 2 ^ (n - 1) := pow_pos (by decide) _; omega
  have hm : (packedKernelProgram model data n).variableProducts ≤ 6 * data.beta * (n - 1) * 2 ^ (n - 1) := by
    rw [hM]
    calc
      _ ≤ 6 * data.beta * ((n - 2) * 2 ^ (n - 1) + 2 ^ (n - 1)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hp _)
      _ = 6 * data.beta * (n - 2 + 1) * 2 ^ (n - 1) := by ring
      _ = _ := by rw [show n - 2 + 1 = n - 1 by omega]
  rw [program_cost_parts]
  nlinarith

theorem packed_kernel_program_alternating : Statements.PackedKernelProgramAlternating (R := R) (S := S) := by
  intro model data hp n input
  exact (packed_kernel_program_correct model data n input).trans
    (recursive_alternating_correct _ _ data.root data.rootInv hp n _ _
      (insert_nonunit_is_imaginary n _) (insert_nonunit_is_imaginary n _))

end MachineProofs.CayleyDickson.Proofs

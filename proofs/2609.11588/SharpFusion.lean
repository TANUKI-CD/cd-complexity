module

public import specs.«2609.11588».SharpFusion
public import proofs.«2609.11588».CoefficientArithmetic
public import proofs.«2609.11588».SharpNonrecursive
public import proofs.Arithmetic.BatchedCalls

/-! Proofs of the actual chosen-formula fusion evaluator specified in
`specs/2609.11588/SharpFusion.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

theorem sharp_b_index_card [Fintype κ] : Statements.SharpBIndexCard (κ := κ) := by
  change Fintype.card (κ ⊕ (Unit ⊕ κ)) = 2 * Fintype.card κ + 1
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega

theorem sharp_b_general_fusion [Fintype κ] : Statements.SharpBGeneralFusion (R := R) (S := S) (κ := κ) := by
  intro model β formula μ weights x y
  have hd (r : R) (a b c d : Fin model.dimension → R) :
      algebraMap R S r * (coefficientDecode model a * coefficientDecode model b -
        coefficientDecode model c * coefficientDecode model d) =
      ∑ j, (r * (formula.left j a * formula.right j b - formula.left j c * formula.right j d)) • formula.weight j := by
    rw [formula.correct, formula.correct, ← Finset.sum_sub_distrib]
    simp only [← sub_smul, ← Algebra.smul_def, Finset.smul_sum, smul_smul]
  have hw (a b : κ → Fin model.dimension → R) :
      (∑ i, algebraMap R S (weights i) * (coefficientDecode model (a i) * coefficientDecode model (b i))) =
      ∑ j, (∑ i, weights i * (formula.left j (a i) * formula.right j (b i))) • formula.weight j := by
    simp_rw [formula.correct, ← Algebra.smul_def, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_smul]
  funext o
  rcases o with i | (_ | i)
  · exact hd μ _ _ _ _
  · change (∑ i, algebraMap R S (weights i) * (coefficientDecode model (fun h => x (.inr (.inr i), h)) *
        coefficientDecode model (fun h => y (.inl i, h)))) -
      (∑ i, algebraMap R S (weights i) * (coefficientDecode model (fun h => x (.inl i, h)) *
        coefficientDecode model (fun h => y (.inr (.inr i), h)))) = _
    rw [hw, hw, ← Finset.sum_sub_distrib]
    simp only [← sub_smul, sharpBValue, Sum.elim_inl, Sum.elim_inr]
  · simpa only [map_one, one_mul, sharpBValue, decodeArray, Sum.elim_inl, Sum.elim_inr] using
      hd 1 (fun h => x (.inl i, h)) (fun h => y (.inr (.inl ()), h))
      (fun h => x (.inr (.inl ()), h)) (fun h => y (.inl i, h))

theorem sharp_fusion_placements [Fintype κ] :
    Statements.SharpFusionPlacements (R := R) (S := S) (κ := κ) := by
  intro model β hβ formula child
  simp [SafePlacement, Function.Injective, sharpFusionPreparationInputs, sharpFusionPreparationFrame,
    sharpFusionCallsInputs, sharpFusionCallsFrame, sharpFusionReconstructionInputs, sharpFusionReconstructionFrame]

theorem sharp_fusion_schedule_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpFusionScheduleCorrect (R := R) (S := S) (κ := κ) := by
  intro model β hβ formula child state o
  let constants := sharpFusionConstants model β hβ formula child
  let s₁ := Schedule.execute constants (sharpFusionPreparationCall model β hβ formula child) state
  let s₂ := Schedule.execute constants (sharpFusionCallsCall model β hβ formula child) s₁
  have hp (j : (Bool × SharpBIndex κ) × Fin β) :
      s₁ (.inr (sharpFusionPreparationFrame model β hβ formula child (.inl j))) =
        (sharpFusionPreparation (κ := κ) model β formula).run
          (fun a => state (.inl (a.1.1, (a.1.2, a.2)))) j :=
    placed_program_call_correct (sharpFusionPreparation model β formula)
      (sharpFusionPreparationInputs model β hβ formula child) (sharpFusionPreparationFrame model β hβ formula child)
      Sum.inl (sharp_fusion_placements model β hβ formula child).1 constants rfl state j
  have hin : (fun j => s₁ (sharpFusionCallsInputs model β hβ formula child j)) =
      sharpFusionPrepared model β formula (fun j => state (.inl j)) := by
    funext j
    exact hp ((j.1, j.2.2), j.2.1)
  have hc (j : Fin β × SharpBIndex κ) :
      s₂ (.inr (sharpFusionCallsFrame model β hβ formula child (.inl j))) =
        (batchProgram child β).run (sharpFusionPrepared model β formula (fun j => state (.inl j))) j := by
    have h := placed_program_call_correct (batchProgram child β)
      (sharpFusionCallsInputs model β hβ formula child) (sharpFusionCallsFrame model β hβ formula child)
      (fun c => .inr (.inl c)) (sharp_fusion_placements model β hβ formula child).2.1 constants rfl s₁ j
    exact h.trans (congrFun (congrArg (batchProgram child β).run hin) j)
  have hr := placed_program_call_correct (sharpFusionReconstruction (κ := κ) model β hβ formula)
    (sharpFusionReconstructionInputs model β hβ formula child) (sharpFusionReconstructionFrame model β hβ formula child)
    (fun c => .inr (.inr c)) (sharp_fusion_placements model β hβ formula child).2.2 constants rfl s₂ o
  rw [sharpFusionSchedule, execute_append, execute_append]
  refine hr.trans ?_
  apply congrFun (congrArg (sharpFusionReconstruction (κ := κ) model β hβ formula).run ?_) o
  funext j
  exact hc (j.2, j.1)

theorem sharp_fusion_program_with_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpFusionProgramWithCorrect (R := R) (S := S) (κ := κ) := by
  intro model β hβ formula child input
  have h := assemble_program_correct (Fintype.equivFin (SharpFusionRegisters model β hβ formula child))
    (Fintype.equivFin (SharpFusionPool model β hβ formula child)) (sharpFusionConstants model β hβ formula child)
    (sharpFusionSchedule model β hβ formula child)
    (fun o => .inr (sharpFusionReconstructionFrame model β hβ formula child (.inl o)))
  ext o
  exact (congrFun (h input) o).trans (sharp_fusion_schedule_correct model β hβ formula child (Sum.elim input (fun _ => 0)) o)

theorem sharp_fusion_call_counts [Fintype κ] [DecidableEq κ] :
    Statements.SharpFusionCallCounts (R := R) (S := S) (κ := κ) := by
  intro model β hβ formula child
  have hp := coefficient_forms_program_correct model β (sharpFusionForms (κ := κ) model formula)
  have hb := batch_program_counts child β
  have hr := coefficient_reconstruction_correct (κ := SharpBIndex κ) model β hβ formula.weight
  have hpc := placed_program_call_counts (χ := SharpFusionPool model β hβ formula child) (sharpFusionPreparation (κ := κ) model β formula)
    (sharpFusionPreparationInputs model β hβ formula child) (sharpFusionPreparationFrame model β hβ formula child) Sum.inl
  have hpl := placed_program_call_linear_counts (χ := SharpFusionPool model β hβ formula child) (sharpFusionPreparation (κ := κ) model β formula)
    (sharpFusionPreparationInputs model β hβ formula child) (sharpFusionPreparationFrame model β hβ formula child) Sum.inl
  have hbc := placed_program_call_counts (χ := SharpFusionPool model β hβ formula child) (batchProgram child β)
    (sharpFusionCallsInputs model β hβ formula child) (sharpFusionCallsFrame model β hβ formula child) (fun c => .inr (.inl c))
  have hbl := placed_program_call_linear_counts (χ := SharpFusionPool model β hβ formula child) (batchProgram child β)
    (sharpFusionCallsInputs model β hβ formula child) (sharpFusionCallsFrame model β hβ formula child) (fun c => .inr (.inl c))
  have hrc := placed_program_call_counts (χ := SharpFusionPool model β hβ formula child) (sharpFusionReconstruction (κ := κ) model β hβ formula)
    (sharpFusionReconstructionInputs model β hβ formula child) (sharpFusionReconstructionFrame model β hβ formula child) (fun c => .inr (.inr c))
  have hrl := placed_program_call_linear_counts (χ := SharpFusionPool model β hβ formula child) (sharpFusionReconstruction (κ := κ) model β hβ formula)
    (sharpFusionReconstructionInputs model β hβ formula child) (sharpFusionReconstructionFrame model β hβ formula child) (fun c => .inr (.inr c))
  refine ⟨hpc.2.trans hp.2.1, ?_, ?_, hbc.1.trans hb.1, hbc.2.trans hb.2.1,
    hbl.1.trans hb.2.2.1, hbl.2.trans hb.2.2.2.1, hrc.2.trans hr.2.1,
    hrl.1.trans hr.2.2.1, hrl.2.trans hr.2.2.2.1⟩
  · simpa only [sharpFusionPreparationCall, Fintype.card_prod, Fintype.card_bool] using hpl.1.trans hp.2.2.1
  · simpa only [sharpFusionPreparationCall, Fintype.card_prod, Fintype.card_bool] using hpl.2.trans hp.2.2.2.1

theorem sharp_fusion_program_with_counts [Fintype κ] [DecidableEq κ] :
    Statements.SharpFusionProgramWithCounts (R := R) (S := S) (κ := κ) := by
  intro model β hβ formula child
  have hc := assemble_program_counts (Fintype.equivFin (SharpFusionRegisters model β hβ formula child))
    (Fintype.equivFin (SharpFusionPool model β hβ formula child)) (sharpFusionConstants model β hβ formula child)
    (sharpFusionSchedule model β hβ formula child)
    (fun o => .inr (sharpFusionReconstructionFrame model β hβ formula child (.inl o)))
  have hl := assemble_program_linear_counts (Fintype.equivFin (SharpFusionRegisters model β hβ formula child))
    (Fintype.equivFin (SharpFusionPool model β hβ formula child)) (sharpFusionConstants model β hβ formula child)
    (sharpFusionSchedule model β hβ formula child)
    (fun o => .inr (sharpFusionReconstructionFrame model β hβ formula child (.inl o)))
  have h := sharp_fusion_call_counts model β hβ formula child
  refine ⟨hc.2.1.trans ?_, hl.1.trans ?_, hl.2.trans ?_⟩
  · rw [sharpFusionSchedule, (schedule_append_counts _ _).2, (schedule_append_counts _ _).2,
      h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, zero_add, Nat.add_zero]
  · rw [sharpFusionSchedule, (schedule_linear_counts_append _ _).1, (schedule_linear_counts_append _ _).1,
      h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1]
  · rw [sharpFusionSchedule, (schedule_linear_counts_append _ _).2, (schedule_linear_counts_append _ _).2,
      h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2]

theorem sharp_fusion_program_with_storage [Fintype κ] [DecidableEq κ] :
    Statements.SharpFusionProgramWithStorage (R := R) (S := S) (κ := κ) := by
  intro model β hβ formula child
  have hc := (assemble_program_counts (Fintype.equivFin (SharpFusionRegisters model β hβ formula child))
    (Fintype.equivFin (SharpFusionPool model β hβ formula child)) (sharpFusionConstants model β hβ formula child)
    (sharpFusionSchedule model β hβ formula child)
    (fun o => .inr (sharpFusionReconstructionFrame model β hβ formula child (.inl o)))).2.2
  have hp := (coefficient_forms_program_correct model β (sharpFusionForms (κ := κ) model formula)).2.2.2.2
  have hb := (batch_program_counts child β).2.2.2.2
  have hr := (coefficient_reconstruction_correct (κ := SharpBIndex κ) model β hβ formula.weight).2.2.2.2
  change (sharpFusionPreparation (κ := κ) model β formula).auxiliaryStorage = _ at hp
  change (sharpFusionReconstruction (κ := κ) model β hβ formula).auxiliaryStorage = _ at hr
  have hp' : (sharpFusionPreparation (κ := κ) model β formula).auxiliaryStorage =
      (2 * Fintype.card (SharpBIndex κ) * β) * model.dimension +
        2 * Fintype.card (SharpBIndex κ) * β + model.dimension + 1 := by
    simpa only [Fintype.card_prod, Fintype.card_bool] using hp
  have hs : (sharpFusionProgramWith model β hβ formula child).auxiliaryStorage =
      (sharpFusionPreparation (κ := κ) model β formula).auxiliaryStorage + (batchProgram child β).auxiliaryStorage +
      (sharpFusionReconstruction (κ := κ) model β hβ formula).auxiliaryStorage +
      3 * Fintype.card (SharpBIndex κ) * β + Fintype.card (SharpBIndex κ) * model.dimension + 3 := by
    refine hc.trans ?_
    simp only [SharpFusionPool, SharpFusionRegisters, Fintype.card_sum, Fintype.card_option,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Program.auxiliaryStorage]
    ring
  rw [hs, hp', hb, hr]
  ring

theorem sharp_fusion_prepared_linear [Fintype κ] [DecidableEq κ] :
    Statements.SharpFusionPreparedLinear (R := R) (S := S) (κ := κ) := by
  intro model β hβ formula child states hin x y j
  have hprep (side : Bool) := placed_program_call_correct (sharpFusionPreparation (κ := κ) model β formula)
    (sharpFusionPreparationInputs model β hβ formula child) (sharpFusionPreparationFrame model β hβ formula child)
    Sum.inl (sharp_fusion_placements model β hβ formula child).1
    (sharpFusionConstants model β hβ formula child) rfl (states x y) ((side, j.2), j.1)
  have hv (side : Bool) := congrFun ((coefficient_forms_program_correct model β (sharpFusionForms (κ := κ) model formula)).1
    (fun a => states x y (sharpFusionPreparationInputs model β hβ formula child a))) ((side, j.2), j.1)
  constructor
  · simpa [sharpFusionCallsInputs, sharpFusionForms, sharpFusionPreparationInputs, hin,
      sharpFusionPreparationCall, sharpFusionLeftMap, LinearMap.pi, LinearMap.proj] using
      (hprep false).trans (hv false)
  · simpa [sharpFusionCallsInputs, sharpFusionForms, sharpFusionPreparationInputs, hin,
      sharpFusionPreparationCall, sharpFusionRightMap, LinearMap.pi, LinearMap.proj] using
      (hprep true).trans (hv true)

theorem sharp_fusion_program_with_separated [Fintype κ] [DecidableEq κ] :
    Statements.SharpFusionProgramWithSeparated (R := R) (S := S) (κ := κ) := by
  intro model β hβ formula child hchild
  let constants := sharpFusionConstants model β hβ formula child
  let P := sharpFusionPreparationCall model β hβ formula child
  let C := sharpFusionCallsCall model β hβ formula child
  let Rec := sharpFusionReconstructionCall model β hβ formula child
  let states (x y : SharpBIndex κ × Fin model.dimension → R) :
      (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpFusionRegisters model β hβ formula child → R :=
    Sum.elim (fun j => if j.1 then y j.2 else x j.2) (fun _ => 0)
  have hcounts := sharp_fusion_call_counts model β hβ formula child
  have hP : Schedule.SeparatedFrom constants P states := separated_from_no_products constants P states hcounts.1
  have hC : Schedule.SeparatedFrom constants C (fun x y => Schedule.execute constants P (states x y)) := by
    apply placed_program_call_separated_from (batchProgram child β)
      (sharpFusionCallsInputs model β hβ formula child) (sharpFusionCallsFrame model β hβ formula child)
      (fun c => .inr (.inl c)) (batch_program_separated child hchild β)
      (sharp_fusion_placements model β hβ formula child).2.1 constants rfl
      (sharpFusionLeftMap model formula) (sharpFusionRightMap model formula)
      (fun x y => Schedule.execute constants P (states x y))
    exact sharp_fusion_prepared_linear model β hβ formula child states (by intros; rfl)
  have hPC := separated_from_append constants P C states hP hC
  have hRec : Schedule.SeparatedFrom constants Rec (fun x y => Schedule.execute constants (P ++ C) (states x y)) :=
    separated_from_no_products constants Rec _ hcounts.2.2.2.2.2.2.2.1
  have hall := separated_from_append constants (P ++ C) Rec states hPC hRec
  have hs : Schedule.SeparatedProducts constants (sharpFusionSchedule model β hβ formula child) :=
    (separated_from_zero constants _).2 hall
  exact assemble_program_separated (Fintype.equivFin (SharpFusionRegisters model β hβ formula child))
    (Fintype.equivFin (SharpFusionPool model β hβ formula child)) constants (sharpFusionSchedule model β hβ formula child)
    (fun o => .inr (sharpFusionReconstructionFrame model β hβ formula child (.inl o))) hs

theorem sharp_fusion_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpFusionProgramCorrect (R := R) (S := S) (κ := κ) := by
  intro model β hβ formula pivot μ weights input
  let child := sharpBProgram pivot μ weights
  have hprep (j : Bool × (Fin β × SharpBIndex κ)) :
      sharpFusionPrepared model β formula input j =
        (if j.1 then formula.right j.2.1 else formula.left j.2.1) (fun h => input (j.1, (j.2.2, h))) :=
    congrFun ((coefficient_forms_program_correct model β (sharpFusionForms (κ := κ) model formula)).1
      (fun a => input (a.1.1, (a.1.2, a.2)))) ((j.1, j.2.2), j.2.1)
  have hresults (o : SharpBIndex κ) (j : Fin β) :
      sharpFusionResults model β formula child input (o, j) =
        sharpBValue μ weights (fun i => formula.left j (fun h => input (false, (i, h))))
          (fun i => formula.right j (fun h => input (true, (i, h)))) o := by
    have hb := congrFun (batch_program_correct child β (sharpFusionPrepared model β formula input)) (j, o)
    have hc := congrFun (sharp_b_program_correct pivot μ weights
      (fun a => sharpFusionPrepared model β formula input (a.1, (j, a.2)))) o
    refine hb.trans (hc.trans ?_)
    simp only [hprep, Bool.false_eq_true, ite_false, ite_true]
  change decodeArray model ((sharpFusionProgramWith model β hβ formula child).run input) = _
  rw [sharp_fusion_program_with_correct model β hβ formula child input]
  change decodeArray model ((coefficientFormulaReconstructionProgram (κ := SharpBIndex κ) model β hβ formula.weight).run
    (sharpFusionResults model β formula child input)) = _
  rw [coefficient_reconstruction_decode, sharp_b_general_fusion model β formula μ weights]
  funext o
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun r : R => r • formula.weight j) (hresults o j))

theorem sharp_fusion_program_resources [Fintype κ] [DecidableEq κ] :
    Statements.SharpFusionProgramResources (R := R) (S := S) (κ := κ) := by
  intro model β hβ formula pivot μ weights
  let child := sharpBProgram pivot μ weights
  have hc := sharp_b_program_counts pivot μ weights
  have hs := sharp_fusion_program_with_counts model β hβ formula child
  have hstore := sharp_fusion_program_with_storage model β hβ formula child
  have hcard := sharp_b_index_card (κ := κ)
  refine ⟨sharp_fusion_program_with_separated model β hβ formula child (sharp_b_program_separated pivot μ weights),
    ?_, ?_, ?_, ?_⟩
  · change (sharpFusionProgramWith model β hβ formula child).variableProducts = _
    rw [hs.1, hc.1]
    ring
  · change (sharpFusionProgramWith model β hβ formula child).additions = _
    rw [hs.2.1, hc.2.1, hcard]
  · change (sharpFusionProgramWith model β hβ formula child).fixedScalarProducts = _
    rw [hs.2.2, hc.2.2.1, hcard]
    ring
  · change (sharpFusionProgramWith model β hβ formula child).auxiliaryStorage = _
    rw [hstore, hc.2.2.2.2, hcard]
    ring

theorem sharp_fusion_program_storage_bound [Fintype κ] [DecidableEq κ] :
    Statements.SharpFusionProgramStorageBound (R := R) (S := S) (κ := κ) := by
  intro model β hβ formula pivot μ weights
  have hm : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨pivot⟩
  rw [(sharp_fusion_program_resources model β hβ formula pivot μ weights).2.2.2.2]
  nlinarith [Nat.mul_le_mul_left (3 * β * model.dimension + 6 * β + 3 * model.dimension + β + 15) hm]

end MachineProofs.CayleyDickson.Proofs

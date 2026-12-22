module

public import specs.«2609.11588».SharpKernelStep
public import proofs.«2609.11588».SharpFusion
public import proofs.«2609.11588».SharpRecombination

/-! Proofs of the actual sharp two-call step specified in
`specs/2609.11588/SharpKernelStep.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

theorem sharp_step_prepared_independent : Statements.SharpStepPreparedIndependent (R := R) (S := S) (κ := κ) := by
  intro model ρ x y side j
  change sharpOperandMap model ρ (pairedInput x y) ((finTwoEquiv j.1, (side, j.2.1)), j.2.2) = _
  change _ = if side then sharpOperandMap model ρ (fun a => y a.2) ((finTwoEquiv j.1, (false, j.2.1)), j.2.2)
    else sharpOperandMap model ρ (fun a => x a.2) ((finTwoEquiv j.1, (false, j.2.1)), j.2.2)
  cases side <;> cases finTwoEquiv j.1 <;>
    simp [sharpOperandMap, sharp_operand_scale_value, pairedInput]

theorem sharp_kernel_step_placements [Fintype κ] :
    Statements.SharpKernelStepPlacements (R := R) (S := S) (κ := κ) := by
  intro model data
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [SafePlacement, Function.Injective, sharpStepNonrecursiveFrame]
  · simp [SafePlacement, Function.Injective, sharpStepOperandFrame]
  · simp [SafePlacement, Function.Injective, sharpStepChildInputs, sharpStepOperandFrame, sharpStepChildFrame]
  · constructor
    · intro a b h
      exact Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))
    · intro j o he
      rcases j with ⟨a | ⟨sign, i⟩, h⟩ <;>
        simp [sharpStepRecombinationInputs, sharpStepRecombinationFrame, sharpStepNonrecursiveFrame, sharpStepChildFrame] at he

theorem sharp_kernel_step_schedule_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpKernelStepScheduleCorrect (R := R) (S := S) (κ := κ) := by
  intro model data state o
  let C := sharpStepConstants model data
  let sB := Schedule.execute C (sharpStepNonrecursiveCall model data) state
  let sP := Schedule.execute C (sharpStepOperandCall model data) sB
  let sC := Schedule.execute C (sharpStepChildCall model data) sP
  let raw := fun j => state (.inl j)
  have hB (j : SharpBIndex κ × Fin model.dimension) : sB (.inr (sharpStepNonrecursiveFrame model data (.inl j))) =
      data.nonrecursive.run raw j :=
    placed_program_call_correct data.nonrecursive Sum.inl (sharpStepNonrecursiveFrame model data) Sum.inl
      (sharp_kernel_step_placements model data).1 C rfl state j
  have hBP (j : SharpBIndex κ × Fin model.dimension) : sP (.inr (sharpStepNonrecursiveFrame model data (.inl j))) =
      data.nonrecursive.run raw j := by
    have h := placed_program_call_outside (sharpOperandProgram (κ := κ) model data.root) Sum.inl (sharpStepOperandFrame model data)
      (fun c => .inr (.inl c)) C sB (.inr (sharpStepNonrecursiveFrame model data (.inl j)))
      (by intro r; simp [sharpStepNonrecursiveFrame, sharpStepOperandFrame])
    exact h.trans (hB j)
  have hBC (j : SharpBIndex κ × Fin model.dimension) : sC (.inr (sharpStepNonrecursiveFrame model data (.inl j))) =
      data.nonrecursive.run raw j := by
    have h := placed_program_call_outside (batchProgram data.child 2) (sharpStepChildInputs model data) (sharpStepChildFrame model data)
      (fun c => .inr (.inr (.inl c))) C sP (.inr (sharpStepNonrecursiveFrame model data (.inl j)))
      (by intro r; simp [sharpStepNonrecursiveFrame, sharpStepChildFrame])
    exact h.trans (hBP j)
  have hP (j : SharpOperandOutput model κ) : sP (.inr (sharpStepOperandFrame model data (.inl j))) =
      sharpOperandMap model data.root raw j := by
    have h := placed_program_call_correct (sharpOperandProgram (κ := κ) model data.root) Sum.inl (sharpStepOperandFrame model data)
      (fun c => .inr (.inl c)) (sharp_kernel_step_placements model data).2.1 C rfl sB j
    have hv := congrFun (sharp_operand_program_correct model data.root (fun a => sB (.inl a))) j
    simpa only [sP, sB, raw, sharpStepOperandCall, execute_input] using h.trans hv
  have hChild (sign : Bool) (j : κ × Fin model.dimension) :
      sC (.inr (sharpStepChildFrame model data (.inl (finTwoEquiv.symm sign, j)))) =
        data.child.run (sharpStepPrepared model data.root raw sign) j := by
    have h := placed_program_call_correct (batchProgram data.child 2) (sharpStepChildInputs model data) (sharpStepChildFrame model data)
      (fun c => .inr (.inr (.inl c))) (sharp_kernel_step_placements model data).2.2.1 C rfl sP (finTwoEquiv.symm sign, j)
    have hv := congrFun (batch_program_correct data.child 2 (fun a => sP (sharpStepChildInputs model data a))) (finTwoEquiv.symm sign, j)
    have hin : (fun a => sP (sharpStepChildInputs model data (a.1, (finTwoEquiv.symm sign, a.2)))) =
        sharpStepPrepared model data.root raw sign := by
      funext a
      simpa only [sharpStepChildInputs, Equiv.apply_symm_apply, sharpStepPrepared] using
        hP ((sign, (a.1, a.2.1)), a.2.2)
    exact (h.trans hv).trans (congrFun (congrArg data.child.run hin) j)
  have hin : (fun j => sC (sharpStepRecombinationInputs model data j)) = sharpStepData model data raw := by
    funext j
    rcases j with ⟨a | ⟨sign, i⟩, h⟩
    · exact hBC (a, h)
    · exact hChild sign (i, h)
  have h := placed_program_call_correct (sharpRecombinationProgram (κ := κ) model data.half data.inverseTwoRoot)
    (sharpStepRecombinationInputs model data) (sharpStepRecombinationFrame model data) (fun c => .inr (.inr (.inr c)))
    (sharp_kernel_step_placements model data).2.2.2 C rfl sC o
  have hv := congrFun (sharp_recombination_program_correct model data.half data.inverseTwoRoot
    (fun j => sC (sharpStepRecombinationInputs model data j))) o
  rw [sharpKernelStepSchedule, execute_append, execute_append, execute_append]
  exact (h.trans hv).trans (congrFun (congrArg (sharpRecombinationMap model data.half data.inverseTwoRoot) hin) o)

theorem sharp_kernel_step_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpKernelStepProgramCorrect (R := R) (S := S) (κ := κ) := by
  intro model data input
  have h := assemble_program_correct (Fintype.equivFin (SharpKernelStepRegisters model data))
    (Fintype.equivFin (SharpKernelStepPool model data)) (sharpStepConstants model data) (sharpKernelStepSchedule model data)
    (fun o => .inr (sharpStepRecombinationFrame model data (.inl o)))
  ext o
  exact (congrFun (h input) o).trans (sharp_kernel_step_schedule_correct model data (Sum.elim input (fun _ => 0)) o)

theorem sharp_kernel_step_program_decode [Fintype κ] [DecidableEq κ] :
    Statements.SharpKernelStepProgramDecode (R := R) (S := S) (κ := κ) := by
  intro model data input
  rw [sharp_kernel_step_program_correct]
  change decodeArray model (sharpRecombinationMap model data.half data.inverseTwoRoot (sharpStepData model data input)) = _
  rw [← sharp_recombination_program_correct model data.half data.inverseTwoRoot (sharpStepData model data input)]
  exact sharp_recombination_program_decode model data.half data.inverseTwoRoot (sharpStepData model data input)

theorem sharp_kernel_step_program_counts [Fintype κ] [DecidableEq κ] :
    Statements.SharpKernelStepProgramCounts (R := R) (S := S) (κ := κ) := by
  intro model data
  have hp := sharp_operand_program_resources (κ := κ) model data.root
  have hr := sharp_recombination_program_resources (κ := κ) model data.half data.inverseTwoRoot
  have hb := batch_program_counts data.child 2
  have hB := placed_program_call_counts (χ := SharpKernelStepPool model data) data.nonrecursive Sum.inl (sharpStepNonrecursiveFrame model data) Sum.inl
  have hBL := placed_program_call_linear_counts (χ := SharpKernelStepPool model data) data.nonrecursive Sum.inl (sharpStepNonrecursiveFrame model data) Sum.inl
  have hP := placed_program_call_counts (χ := SharpKernelStepPool model data) (sharpOperandProgram (κ := κ) model data.root)
    Sum.inl (sharpStepOperandFrame model data) (fun c => .inr (.inl c))
  have hPL := placed_program_call_linear_counts (χ := SharpKernelStepPool model data) (sharpOperandProgram (κ := κ) model data.root)
    Sum.inl (sharpStepOperandFrame model data) (fun c => .inr (.inl c))
  have hC := placed_program_call_counts (χ := SharpKernelStepPool model data) (batchProgram data.child 2)
    (sharpStepChildInputs model data) (sharpStepChildFrame model data) (fun c => .inr (.inr (.inl c)))
  have hCL := placed_program_call_linear_counts (χ := SharpKernelStepPool model data) (batchProgram data.child 2)
    (sharpStepChildInputs model data) (sharpStepChildFrame model data) (fun c => .inr (.inr (.inl c)))
  have hR := placed_program_call_counts (χ := SharpKernelStepPool model data) (sharpRecombinationProgram (κ := κ) model data.half data.inverseTwoRoot)
    (sharpStepRecombinationInputs model data) (sharpStepRecombinationFrame model data) (fun c => .inr (.inr (.inr c)))
  have hRL := placed_program_call_linear_counts (χ := SharpKernelStepPool model data) (sharpRecombinationProgram (κ := κ) model data.half data.inverseTwoRoot)
    (sharpStepRecombinationInputs model data) (sharpStepRecombinationFrame model data) (fun c => .inr (.inr (.inr c)))
  have hc := assemble_program_counts (Fintype.equivFin (SharpKernelStepRegisters model data))
    (Fintype.equivFin (SharpKernelStepPool model data)) (sharpStepConstants model data) (sharpKernelStepSchedule model data)
    (fun o => .inr (sharpStepRecombinationFrame model data (.inl o)))
  have hl := assemble_program_linear_counts (Fintype.equivFin (SharpKernelStepRegisters model data))
    (Fintype.equivFin (SharpKernelStepPool model data)) (sharpStepConstants model data) (sharpKernelStepSchedule model data)
    (fun o => .inr (sharpStepRecombinationFrame model data (.inl o)))
  have hBM : (sharpStepNonrecursiveCall model data).variableProducts = data.nonrecursive.variableProducts := hB.2
  have hPM : (sharpStepOperandCall model data).variableProducts = 0 := hP.2.trans hp.2.1
  have hCM : (sharpStepChildCall model data).variableProducts = 2 * data.child.variableProducts := hC.2.trans hb.2.1
  have hRM : (sharpStepRecombinationCall model data).variableProducts = 0 := hR.2.trans hr.1
  have hBA : (sharpStepNonrecursiveCall model data).additions = data.nonrecursive.additions := hBL.1
  have hPA : (sharpStepOperandCall model data).additions =
      (2 * Fintype.card κ * model.dimension) * (model.dimension - 1) + 4 * Fintype.card κ * model.dimension := hPL.1.trans hp.2.2.1
  have hCA : (sharpStepChildCall model data).additions = 2 * data.child.additions := hCL.1.trans hb.2.2.1
  have hRA : (sharpStepRecombinationCall model data).additions =
      (Fintype.card κ * model.dimension) * (model.dimension - 1) + 4 * Fintype.card κ * model.dimension := hRL.1.trans hr.2.1
  have hBE : (sharpStepNonrecursiveCall model data).fixedScalarProducts = data.nonrecursive.fixedScalarProducts := hBL.2
  have hPE : (sharpStepOperandCall model data).fixedScalarProducts = 2 * Fintype.card κ * model.dimension ^ 2 := hPL.2.trans hp.2.2.2.1
  have hCE : (sharpStepChildCall model data).fixedScalarProducts = 2 * data.child.fixedScalarProducts := hCL.2.trans hb.2.2.2.1
  have hRE : (sharpStepRecombinationCall model data).fixedScalarProducts = Fintype.card κ * model.dimension ^ 2 + Fintype.card κ * model.dimension := hRL.2.trans hr.2.2.1
  refine ⟨hc.2.1.trans ?_, hl.1.trans ?_, hl.2.trans ?_⟩
  · simp only [sharpKernelStepSchedule, (schedule_append_counts _ _).2, hBM, hPM, hCM, hRM, Nat.add_zero]
  · simp only [sharpKernelStepSchedule, (schedule_linear_counts_append _ _).1, hBA, hPA, hCA, hRA]
    ring
  · simp only [sharpKernelStepSchedule, (schedule_linear_counts_append _ _).2, hBE, hPE, hCE, hRE]
    ring

theorem sharp_kernel_step_program_storage [Fintype κ] [DecidableEq κ] :
    Statements.SharpKernelStepProgramStorage (R := R) (S := S) (κ := κ) := by
  intro model data
  have hp := (sharp_operand_program_resources (κ := κ) model data.root).2.2.2.2
  have hr := (sharp_recombination_program_resources (κ := κ) model data.half data.inverseTwoRoot).2.2.2
  have hb := (batch_program_counts data.child 2).2.2.2.2
  have hc := (assemble_program_counts (Fintype.equivFin (SharpKernelStepRegisters model data))
    (Fintype.equivFin (SharpKernelStepPool model data)) (sharpStepConstants model data) (sharpKernelStepSchedule model data)
    (fun o => .inr (sharpStepRecombinationFrame model data (.inl o)))).2.2
  have hs : (sharpKernelStepProgram model data).auxiliaryStorage = data.nonrecursive.auxiliaryStorage +
      (sharpOperandProgram (κ := κ) model data.root).auxiliaryStorage + (batchProgram data.child 2).auxiliaryStorage +
      (sharpRecombinationProgram (κ := κ) model data.half data.inverseTwoRoot).auxiliaryStorage +
      10 * Fintype.card κ * model.dimension + 2 * model.dimension + 4 := by
    refine hc.trans ?_
    simp only [SharpKernelStepPool, SharpKernelStepRegisters, SharpOperandOutput, SharpBIndex,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_option, Program.auxiliaryStorage]
    ring
  rw [hs, hp, hb, hr]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

theorem sharp_kernel_step_program_separated [Fintype κ] [DecidableEq κ] :
    Statements.SharpKernelStepProgramSeparated (R := R) (S := S) (κ := κ) := by
  intro model data hB hchild
  let C := sharpStepConstants model data
  let B := sharpStepNonrecursiveCall model data
  let P := sharpStepOperandCall model data
  let Child := sharpStepChildCall model data
  let Rec := sharpStepRecombinationCall model data
  let states (x y : SharpBIndex κ × Fin model.dimension → R) :
      (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpKernelStepRegisters model data → R :=
    Sum.elim (pairedInput x y) (fun _ => 0)
  have hs := sharp_kernel_step_placements model data
  have hBs : Schedule.SeparatedFrom C B states := by
    apply placed_program_call_separated_from data.nonrecursive Sum.inl (sharpStepNonrecursiveFrame model data) Sum.inl
      hB hs.1 C rfl LinearMap.id LinearMap.id states
    intros
    exact ⟨rfl, rfl⟩
  have hPM : P.variableProducts = 0 := (placed_program_call_counts
    (χ := SharpKernelStepPool model data) (sharpOperandProgram (κ := κ) model data.root) Sum.inl (sharpStepOperandFrame model data)
    (fun c => .inr (.inl c))).2.trans (sharp_operand_program_resources (κ := κ) model data.root).2.1
  have hPs := separated_from_no_products C P (fun x y => Schedule.execute C B (states x y)) hPM
  have hBP := separated_from_append C B P states hBs hPs
  have hCs : Schedule.SeparatedFrom C Child (fun x y => Schedule.execute C (B ++ P) (states x y)) := by
    apply placed_program_call_separated_from (batchProgram data.child 2) (sharpStepChildInputs model data) (sharpStepChildFrame model data)
      (fun c => .inr (.inr (.inl c))) (batch_program_separated data.child hchild 2) hs.2.2.1 C rfl
      (sharpStepOperandMap model data.root) (sharpStepOperandMap model data.root)
      (fun x y => Schedule.execute C (B ++ P) (states x y))
    intro x y j
    have hprep (side : Bool) : Schedule.execute C (B ++ P) (states x y) (sharpStepChildInputs model data (side, j)) =
        sharpStepPrepared model data.root (pairedInput x y) (finTwoEquiv j.1) (side, j.2) := by
      rw [execute_append]
      have h := placed_program_call_correct (sharpOperandProgram (κ := κ) model data.root) Sum.inl
        (sharpStepOperandFrame model data) (fun c => .inr (.inl c)) hs.2.1 C rfl
        (Schedule.execute C B (states x y)) ((finTwoEquiv j.1, (side, j.2.1)), j.2.2)
      have hv := congrFun (sharp_operand_program_correct model data.root
        (fun a => Schedule.execute C B (states x y) (.inl a))) ((finTwoEquiv j.1, (side, j.2.1)), j.2.2)
      simpa only [P, sharpStepOperandCall, sharpStepChildInputs, sharpStepPrepared, states, execute_input, Sum.elim_inl] using h.trans hv
    exact ⟨(hprep false).trans (sharp_step_prepared_independent model data.root x y false j),
      (hprep true).trans (sharp_step_prepared_independent model data.root x y true j)⟩
  have hBPC := separated_from_append C (B ++ P) Child states hBP hCs
  have hRM : Rec.variableProducts = 0 := (placed_program_call_counts
    (χ := SharpKernelStepPool model data) (sharpRecombinationProgram (κ := κ) model data.half data.inverseTwoRoot)
    (sharpStepRecombinationInputs model data) (sharpStepRecombinationFrame model data) (fun c => .inr (.inr (.inr c)))).2.trans
      (sharp_recombination_program_resources (κ := κ) model data.half data.inverseTwoRoot).1
  have hRs := separated_from_no_products C Rec (fun x y => Schedule.execute C (B ++ P ++ Child) (states x y)) hRM
  have hall := separated_from_append C (B ++ P ++ Child) Rec states hBPC hRs
  have hraw : Schedule.SeparatedProducts C (sharpKernelStepSchedule model data) := (separated_from_zero C _).2 hall
  exact assemble_program_separated (Fintype.equivFin (SharpKernelStepRegisters model data)) (Fintype.equivFin (SharpKernelStepPool model data))
    C (sharpKernelStepSchedule model data) (fun o => .inr (sharpStepRecombinationFrame model data (.inl o))) hraw

end MachineProofs.CayleyDickson.Proofs

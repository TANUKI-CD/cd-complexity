module

public import specs.«2609.11588».SharpNonrecursive
public import proofs.Arithmetic.EfficientMatrices
public import proofs.«2609.11588».NonrecursiveProgram

/-! Execution, arithmetic and separation proofs for the sharp
nonrecursive map specified in `specs/2609.11588/SharpNonrecursive.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic
open Arithmetic.Proofs
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

theorem sharp_dot_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpDotProgramCorrect (R := R) (κ := κ) := by
  intro pivot weights
  have h := efficient_matrix_program_correct pivot sharpDotRead (fun _ : Bool => weights)
  refine ⟨h.1, h.2.2.1, ?_, ?_, ?_, ?_⟩
  · simpa only [sharpDotProgram, Fintype.card_bool] using h.2.2.2.1
  · simpa only [sharpDotProgram, Fintype.card_bool] using h.2.2.2.2.1
  · simp only [sharpDotProgram, efficientMatrixProgram, assembleProgram, Fintype.card_option, Fintype.card_prod,
      Fintype.card_bool]
  · simp only [sharpDotProgram, efficientMatrixProgram, assembleProgram, MatrixRegisters, Fintype.card_sum,
      Fintype.card_bool]
    omega

omit [CommRing R] in
theorem sharp_b_placements : Statements.SharpBPlacements (R := R) (κ := κ) := by
  intro p
  simp [SafePlacement, Function.Injective, sharpBProductFrame, sharpBProductInputs,
    sharpBDifferenceFrame, sharpBDifferenceInputs, sharpBScaleInputs, sharpBScaledFrame, sharpBDotFrame]

theorem sharp_b_products_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpBProductsCorrect (R := R) (κ := κ) := by
  intro p constants state t
  have h := placed_array_execution (sharpBProductInputs p) (sharpBProductFrame p) (id : SharpBPool p → SharpBPool p)
    (sharp_b_placements p).1 constants Finset.univ.toList
    (fun t => (InputOperation.multiply (false, t) (true, t) : InputOperation (Bool × SharpBTerm κ) (SharpBPool p))) state t
  simpa [sharpBProducts, InputOperation.eval, sharpBProductInputs] using h

theorem sharp_b_differences_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpBDifferencesCorrect (R := R) (κ := κ) := by
  intro p constants state j
  have h := placed_array_execution (sharpBDifferenceInputs p) (sharpBDifferenceFrame p) (id : SharpBPool p → SharpBPool p)
    (sharp_b_placements p).2.1 constants Finset.univ.toList
    (fun j => (InputOperation.subtract (sharpBDifferenceLeft j) (sharpBDifferenceRight j) :
      InputOperation (SharpBTerm κ) (SharpBPool p))) state j
  simpa [sharpBDifferences, InputOperation.eval, sharpBDifferenceInputs] using h

theorem sharp_b_scale_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpBScaleCorrect (R := R) (κ := κ) := by
  intro p constants state i
  have h := placed_array_execution (sharpBScaleInputs p) (sharpBScaledFrame p) (id : SharpBPool p → SharpBPool p)
    (sharp_b_placements p).2.2.1 constants Finset.univ.toList
    (fun i => (InputOperation.scale (.inl ()) i : InputOperation κ (SharpBPool p))) state i
  simpa [sharpBScale, InputOperation.eval, sharpBScaleInputs] using h

theorem sharp_b_dot_call_correct [DecidableEq κ] :
    Statements.SharpBDotCallCorrect (R := R) (κ := κ) := by
  intro p μ state side
  exact placed_program_call_correct p (sharpBDifferenceInputs p) (sharpBDotFrame p) Sum.inr
    (sharp_b_placements p).2.2.2 (sharpBConstants p μ) rfl state side

omit [CommRing R] in
theorem sharp_b_array_counts [Fintype κ] : Statements.SharpBArrayCounts (R := R) (κ := κ) := by
  intro p
  have hp := placed_array_counts (sharpBProductInputs p) (sharpBProductFrame p) (id : SharpBPool p → SharpBPool p)
    Finset.univ.toList
    (fun t => (InputOperation.multiply (false, t) (true, t) : InputOperation (Bool × SharpBTerm κ) (SharpBPool p)))
  have hpl := placed_array_linear_counts (sharpBProductInputs p) (sharpBProductFrame p) (id : SharpBPool p → SharpBPool p)
    Finset.univ.toList
    (fun t => (InputOperation.multiply (false, t) (true, t) : InputOperation (Bool × SharpBTerm κ) (SharpBPool p)))
  have hd := placed_array_counts (sharpBDifferenceInputs p) (sharpBDifferenceFrame p) (id : SharpBPool p → SharpBPool p)
    Finset.univ.toList
    (fun j => (InputOperation.subtract (sharpBDifferenceLeft j) (sharpBDifferenceRight j) : InputOperation (SharpBTerm κ) (SharpBPool p)))
  have hdl := placed_array_linear_counts (sharpBDifferenceInputs p) (sharpBDifferenceFrame p) (id : SharpBPool p → SharpBPool p)
    Finset.univ.toList
    (fun j => (InputOperation.subtract (sharpBDifferenceLeft j) (sharpBDifferenceRight j) : InputOperation (SharpBTerm κ) (SharpBPool p)))
  have hs := placed_array_counts (sharpBScaleInputs p) (sharpBScaledFrame p) (id : SharpBPool p → SharpBPool p)
    Finset.univ.toList (fun i => (InputOperation.scale (.inl ()) i : InputOperation κ (SharpBPool p)))
  have hsl := placed_array_linear_counts (sharpBScaleInputs p) (sharpBScaledFrame p) (id : SharpBPool p → SharpBPool p)
    Finset.univ.toList (fun i => (InputOperation.scale (.inl ()) i : InputOperation κ (SharpBPool p)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [sharpBProducts, InputOperation.variableProducts, SharpBTerm, Fintype.card_prod] using hp.2
  · simpa [sharpBProducts, InputOperation.additions] using hpl.1
  · simpa [sharpBProducts, InputOperation.fixedScalarProducts] using hpl.2
  · simpa [sharpBDifferences, InputOperation.variableProducts] using hd.2
  · simpa [sharpBDifferences, InputOperation.additions, Fintype.card_prod] using hdl.1
  · simpa [sharpBDifferences, InputOperation.fixedScalarProducts] using hdl.2
  · simpa [sharpBScale, InputOperation.variableProducts] using hs.2
  · simpa [sharpBScale, InputOperation.additions] using hsl.1
  · simpa [sharpBScale, InputOperation.fixedScalarProducts] using hsl.2

theorem sharp_b_schedule_counts [Fintype κ] [DecidableEq κ] :
    Statements.SharpBScheduleCounts (R := R) (κ := κ) := by
  intro pivot weights
  let p := sharpDotProgram pivot weights
  have hd := sharp_dot_program_correct pivot weights
  have ha := sharp_b_array_counts p
  have hcm : (sharpBDotCall p).variableProducts = 0 :=
    (placed_program_call_counts p (sharpBDifferenceInputs p) (sharpBDotFrame p) Sum.inr).2.trans hd.2.1
  have hcl := placed_program_call_linear_counts p (sharpBDifferenceInputs p) (sharpBDotFrame p)
    (Sum.inr : SharpBChildPool p → SharpBPool p)
  have hcA : (sharpBDotCall p).additions = 2 * (Fintype.card κ - 1) := hcl.1.trans hd.2.2.1
  have hcE : (sharpBDotCall p).fixedScalarProducts = 2 * Fintype.card κ := hcl.2.trans hd.2.2.2.1
  have hsm : (sharpBScalarSubtract p).variableProducts = 0 := rfl
  have hsA : (sharpBScalarSubtract p).additions = 1 := rfl
  have hsE : (sharpBScalarSubtract p).fixedScalarProducts = 0 := rfl
  have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨pivot⟩
  have hM : (sharpBSchedule p).variableProducts = 6 * Fintype.card κ := by
    simp only [sharpBSchedule, (schedule_append_counts _ _).2, ha.1, ha.2.2.2.1,
      ha.2.2.2.2.2.2.1, hcm, hsm, Nat.add_zero]
  have hA : (sharpBSchedule p).additions = 4 * Fintype.card κ - 1 := by
    simp only [sharpBSchedule, (schedule_linear_counts_append _ _).1, ha.2.1, ha.2.2.2.2.1,
      ha.2.2.2.2.2.2.2.1, hcA, hsA]
    omega
  have hE : (sharpBSchedule p).fixedScalarProducts = 3 * Fintype.card κ := by
    simp only [sharpBSchedule, (schedule_linear_counts_append _ _).2, ha.2.2.1, ha.2.2.2.2.2.1,
      ha.2.2.2.2.2.2.2.2, hcE, hsE]
    omega
  refine ⟨hM, hA, hE, ?_⟩
  rw [schedule_cost_parts, hM, hA, hE]
  omega

theorem sharp_b_program_counts [Fintype κ] [DecidableEq κ] :
    Statements.SharpBProgramCounts (R := R) (κ := κ) := by
  intro pivot μ weights
  let p := sharpDotProgram pivot weights
  have hd := sharp_dot_program_correct pivot weights
  have hs := sharp_b_schedule_counts pivot weights
  have hc := assemble_program_counts (Fintype.equivFin (SharpBRegisters p)) (Fintype.equivFin (SharpBPool p))
    (sharpBConstants p μ) (sharpBSchedule p) (sharpBOutputs p)
  have hl := assemble_program_linear_counts (Fintype.equivFin (SharpBRegisters p)) (Fintype.equivFin (SharpBPool p))
    (sharpBConstants p μ) (sharpBSchedule p) (sharpBOutputs p)
  refine ⟨hc.2.1.trans hs.1, hl.1.trans hs.2.1, hl.2.trans hs.2.2.1, hc.1.trans hs.2.2.2, ?_⟩
  refine hc.2.2.trans ?_
  have hpool : Fintype.card (SharpBPool p) = p.constantCount + 2 := by
    simp [SharpBPool, SharpBChildPool]
    omega
  have hregs : Fintype.card (SharpBRegisters p) = 9 * Fintype.card κ + p.workspace + 3 := by
    simp [SharpBRegisters, SharpBChildRegisters, SharpBTerm]
    omega
  have hpconstant : p.constantCount = 2 * Fintype.card κ + 1 := hd.2.2.2.2.1
  have hpwork : p.workspace = Fintype.card κ + 2 := hd.2.2.2.2.2
  rw [hpool, hregs, hpconstant, hpwork]
  omega

theorem sharp_b_schedule_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpBScheduleCorrect (R := R) (κ := κ) := by
  intro pivot μ weights state o
  let p := sharpDotProgram pivot weights
  let : DecidableEq (Bool × SharpBIndex κ) := inferInstance
  let : DecidableEq (SharpBRegisters p) := inferInstance
  let : DecidableEq ((Bool × SharpBIndex κ) ⊕ SharpBRegisters p) := instDecidableEqSum
  let C := sharpBConstants p μ
  let s₁ := Schedule.execute C (sharpBProducts p) state
  let s₂ := Schedule.execute C (sharpBDifferences p) s₁
  let s₃ := Schedule.execute C (sharpBScale p) s₂
  let s₄ := Schedule.execute C (sharpBDotCall p) s₃
  have hdiffout (st : (Bool × SharpBIndex κ) ⊕ SharpBRegisters p → R)
      (r : (Bool × SharpBIndex κ) ⊕ SharpBRegisters p)
      (hr : ∀ j, r ≠ .inr (sharpBDifferenceFrame p j)) :
      Schedule.execute C (sharpBDifferences p) st r = st r :=
    placed_array_outside (sharpBDifferenceInputs p) (sharpBDifferenceFrame p) (id : SharpBPool p → SharpBPool p)
      C Finset.univ.toList
      (fun j => (InputOperation.subtract (sharpBDifferenceLeft j) (sharpBDifferenceRight j) :
        InputOperation (SharpBTerm κ) (SharpBPool p))) st r hr
  have hscaleout (st : (Bool × SharpBIndex κ) ⊕ SharpBRegisters p → R)
      (r : (Bool × SharpBIndex κ) ⊕ SharpBRegisters p)
      (hr : ∀ i, r ≠ .inr (sharpBScaledFrame p i)) :
      Schedule.execute C (sharpBScale p) st r = st r :=
    placed_array_outside (sharpBScaleInputs p) (sharpBScaledFrame p) (id : SharpBPool p → SharpBPool p)
      C Finset.univ.toList (fun i => (InputOperation.scale (.inl ()) i : InputOperation κ (SharpBPool p))) st r hr
  have hdotout (st : (Bool × SharpBIndex κ) ⊕ SharpBRegisters p → R)
      (r : (Bool × SharpBIndex κ) ⊕ SharpBRegisters p)
      (hr : ∀ a, r ≠ .inr (sharpBDotFrame p a)) :
      Schedule.execute C (sharpBDotCall p) st r = st r :=
    placed_program_call_outside p (sharpBDifferenceInputs p) (sharpBDotFrame p)
      (Sum.inr : SharpBChildPool p → SharpBPool p) C st r hr
  have hprod (t : SharpBTerm κ) : s₁ (.inr (sharpBProductFrame p t)) =
      state (.inl (false, sharpBLeft t)) * state (.inl (true, sharpBRight t)) :=
    sharp_b_products_correct p C state t
  have hdiff (j : Bool × κ) : s₂ (.inr (sharpBDifferenceFrame p j)) =
      s₁ (.inr (sharpBProductFrame p (sharpBDifferenceLeft j))) -
      s₁ (.inr (sharpBProductFrame p (sharpBDifferenceRight j))) :=
    sharp_b_differences_correct p C s₁ j
  have hraw (t : SharpBTerm κ) : s₃ (.inr (sharpBProductFrame p t)) =
      state (.inl (false, sharpBLeft t)) * state (.inl (true, sharpBRight t)) := by
    calc
      _ = s₂ (.inr (sharpBProductFrame p t)) :=
        hscaleout s₂ _ (by intro i; simp [sharpBProductFrame, sharpBScaledFrame])
      _ = s₁ (.inr (sharpBProductFrame p t)) :=
        hdiffout s₁ _ (by intro j; simp [sharpBProductFrame, sharpBDifferenceFrame])
      _ = _ := hprod t
  have hF (i : κ) : s₃ (.inr (sharpBScaledFrame p i)) =
      μ * (state (.inl (false, .inr (.inr i))) * state (.inl (true, .inr (.inl ()))) -
        state (.inl (false, .inr (.inl ()))) * state (.inl (true, .inr (.inr i)))) := by
    change Schedule.execute C (sharpBScale p) s₂ _ = _
    rw [sharp_b_scale_correct, hdiff, hprod, hprod]
    rfl
  have hG (i : κ) : s₃ (.inr (sharpBDifferenceFrame p (true, i))) =
      state (.inl (false, .inl i)) * state (.inl (true, .inr (.inl ()))) -
        state (.inl (false, .inr (.inl ()))) * state (.inl (true, .inl i)) := by
    change Schedule.execute C (sharpBScale p) s₂ _ = _
    rw [hscaleout s₂ _ (by intro j; simp [sharpBDifferenceFrame, sharpBScaledFrame]), hdiff, hprod, hprod]
    rfl
  have hdot (side : Bool) : s₄ (.inr (sharpBDotFrame p (.inl side))) =
      ∑ i, weights i * s₃ (.inr (sharpBProductFrame p (sharpDotRead side i))) :=
    (sharp_b_dot_call_correct p μ s₃ side).trans
      (congrFun ((sharp_dot_program_correct pivot weights).1 (fun t => s₃ (.inr (sharpBProductFrame p t)))) side)
  change Schedule.execute C (sharpBSchedule p) state (sharpBOutputs p o) = _
  simp only [sharpBSchedule, execute_append]
  change Schedule.execute C (sharpBScalarSubtract p) s₄ (sharpBOutputs p o) = _
  cases o with
  | inl i =>
    change Function.update s₄ (.inr (sharpBScalarFrame p))
      (s₄ (.inr (sharpBDotFrame p (.inl false))) - s₄ (.inr (sharpBDotFrame p (.inl true))))
      (.inr (sharpBScaledFrame p i)) = _
    rw [Function.update_of_ne (by simp [sharpBScaledFrame, sharpBScalarFrame])]
    change Schedule.execute C (sharpBDotCall p) s₃ _ = _
    rw [hdotout s₃ _ (by intro a; simp [sharpBScaledFrame, sharpBDotFrame])]
    exact hF i
  | inr z =>
    cases z with
    | inl z =>
      change Function.update s₄ (.inr (sharpBScalarFrame p))
        (s₄ (.inr (sharpBDotFrame p (.inl false))) - s₄ (.inr (sharpBDotFrame p (.inl true))))
        (.inr (sharpBScalarFrame p)) = _
      rw [Function.update_self, hdot, hdot]
      simp_rw [hraw]
      rfl
    | inr i =>
      change Function.update s₄ (.inr (sharpBScalarFrame p))
        (s₄ (.inr (sharpBDotFrame p (.inl false))) - s₄ (.inr (sharpBDotFrame p (.inl true))))
        (.inr (sharpBDifferenceFrame p (true, i))) = _
      rw [Function.update_of_ne (by simp [sharpBDifferenceFrame, sharpBScalarFrame])]
      change Schedule.execute C (sharpBDotCall p) s₃ _ = _
      rw [hdotout s₃ _ (by intro a; simp [sharpBDifferenceFrame, sharpBDotFrame])]
      exact hG i

theorem sharp_b_schedule_separated [Fintype κ] [DecidableEq κ] :
    Statements.SharpBScheduleSeparated (R := R) (κ := κ) := by
  intro p hp μ k d a b hk
  have ha := sharp_b_array_counts p
  let tail := sharpBDifferences p ++ (sharpBScale p ++ (sharpBDotCall p ++ sharpBScalarSubtract p))
  have hcm : (sharpBDotCall p).variableProducts = 0 :=
    (placed_program_call_counts p (sharpBDifferenceInputs p) (sharpBDotFrame p) Sum.inr).2.trans hp
  have htail : tail.variableProducts = 0 := by
    simp only [tail, (schedule_append_counts _ _).2, ha.2.2.2.1, ha.2.2.2.2.2.2.1, hcm]
    rfl
  simp only [sharpBSchedule, List.append_assoc] at hk
  change (sharpBProducts p ++ tail)[k]? = some (.multiply d a b) at hk
  have hlt : k < (sharpBProducts p).length := by
    by_contra hn
    rw [List.getElem?_append_right (by omega)] at hk
    exact (schedule_zero_products_no_multiply tail htail d a b (List.mem_of_getElem? hk)).elim
  rw [List.getElem?_append_left hlt] at hk
  have hmem := List.mem_of_getElem? hk
  simp only [sharpBProducts, placedArray, tabulateSchedule] at hmem
  obtain ⟨op, hop, he⟩ := List.mem_map.mp hmem
  obtain ⟨t, _, ht⟩ := List.mem_map.mp hop
  subst op
  simp [InputOperation.emit, Instruction.place, placeAddresses, sharpBProductInputs] at he
  rcases he with ⟨rfl, rfl, rfl⟩
  refine ⟨LinearMap.proj (sharpBLeft t), LinearMap.proj (sharpBRight t), ?_⟩
  intro x y
  dsimp only
  rw [execute_input, execute_input]
  exact ⟨rfl, rfl⟩

theorem sharp_b_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpBProgramCorrect (R := R) (κ := κ) := by
  intro pivot μ weights input
  let p := sharpDotProgram pivot weights
  have h := assemble_program_correct (Fintype.equivFin (SharpBRegisters p)) (Fintype.equivFin (SharpBPool p))
    (sharpBConstants p μ) (sharpBSchedule p) (sharpBOutputs p)
  ext o
  exact (congrFun (h input) o).trans (sharp_b_schedule_correct pivot μ weights (Sum.elim input (fun _ => 0)) o)

theorem sharp_b_program_separated [Fintype κ] [DecidableEq κ] :
    Statements.SharpBProgramSeparated (R := R) (κ := κ) := by
  intro pivot μ weights
  let p := sharpDotProgram pivot weights
  exact assemble_program_separated (Fintype.equivFin (SharpBRegisters p)) (Fintype.equivFin (SharpBPool p))
    (sharpBConstants p μ) (sharpBSchedule p) (sharpBOutputs p)
    (sharp_b_schedule_separated p (sharp_dot_program_correct pivot weights).2.1 μ)

end MachineProofs.CayleyDickson.Proofs

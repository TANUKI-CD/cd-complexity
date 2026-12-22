module

public import specs.Arithmetic.Reduction
public import proofs.Arithmetic.Frames
public import Mathlib.Tactic.Abel

/-! Proofs of sequential accumulation and concrete weighted contractions
specified in `specs/Arithmetic/Reduction.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z t
variable {R : Type u} {ι : Type v} {σ : Type w} {χ : Type z} {κ : Type t}

theorem accumulate_outside [CommRing R] [DecidableEq ι] [DecidableEq σ] :
    Statements.AccumulateOutside (R := R) (ι := ι) (σ := σ) (χ := χ) (κ := κ) := by
  intro constants keys accumulator terms
  induction keys with
  | nil => intros; rfl
  | cons key keys ih =>
    intro state r hr
    change Schedule.execute constants (accumulate keys accumulator terms)
      (Function.update state (.inr accumulator)
        (state (.inr accumulator) + state (terms key))) r = _
    rw [ih _ r hr]
    exact Function.update_of_ne hr _ state

theorem accumulate_correct [CommRing R] [DecidableEq ι] [DecidableEq σ] :
    Statements.AccumulateCorrect (R := R) (ι := ι) (σ := σ) (χ := χ) (κ := κ) := by
  intro constants keys accumulator terms hne
  induction keys with
  | nil => intro state; simp [accumulate, Schedule.execute]
  | cons key keys ih =>
    intro state
    let value := state (.inr accumulator) + state (terms key)
    change Schedule.execute constants (accumulate keys accumulator terms)
      (Function.update state (.inr accumulator) value) (.inr accumulator) = _
    rw [ih, Function.update_self]
    have hv : (fun i => Function.update state (.inr accumulator) value (terms i)) =
        (fun i => state (terms i)) := by
      funext i
      exact Function.update_of_ne (hne i) _ state
    rw [hv]
    simp only [List.map_cons, List.sum_cons]
    dsimp only [value]
    abel

theorem accumulate_counts :
    Statements.AccumulateCounts (ι := ι) (σ := σ) (χ := χ) (κ := κ) := by
  intro keys accumulator terms
  constructor <;> simp [accumulate, Schedule.cost, Schedule.variableProducts, List.map_map,
    Function.comp_def, Instruction.cost, Instruction.variableProducts]

theorem dot_products_correct [CommRing R] [Fintype κ] [DecidableEq κ] :
    Statements.DotProductsCorrect (R := R) (κ := κ) := by
  intro constants state i
  have hs : SafePlacement (Sum.inl : (Bool × κ) → (Bool × κ) ⊕ DotRegisters κ)
      dotProductRegister := by
    refine ⟨?_, by intros; simp⟩
    intro a b h
    exact Sum.inl_injective (Sum.inr_injective h)
  have h := placed_array_execution _ _ (id : Option κ → Option κ) hs constants Finset.univ.toList
    (fun j => (InputOperation.multiply (false, j) (true, j) : InputOperation (Bool × κ) (Option κ))) state i
  simpa [dotProducts, InputOperation.eval] using h

theorem dot_weight_correct [CommRing R] [Fintype κ] [DecidableEq κ] :
    Statements.DotWeightCorrect (R := R) (κ := κ) := by
  intro constants state i
  have hs : SafePlacement
      (fun i => (Sum.inr (dotProductRegister i) : (Bool × κ) ⊕ DotRegisters κ))
      dotWeightedRegister := by
    refine ⟨?_, ?_⟩
    · intro a b h
      exact Sum.inr_injective (Sum.inr_injective h)
    · intro a b h
      cases Sum.inr_injective (Sum.inr_injective h)
  have h := placed_array_execution _ _ (id : Option κ → Option κ) hs constants Finset.univ.toList
    (fun j => (InputOperation.scale (some j) j : InputOperation κ (Option κ))) state i
  simpa [dotWeight, InputOperation.eval] using h

theorem dot_phase_counts [Fintype κ] : Statements.DotPhaseCounts (κ := κ) := by
  have hp := placed_array_counts (Sum.inl : (Bool × κ) → (Bool × κ) ⊕ DotRegisters κ)
    dotProductRegister (id : Option κ → Option κ) Finset.univ.toList
    (fun i => (InputOperation.multiply (false, i) (true, i) : InputOperation (Bool × κ) (Option κ)))
  have hw := placed_array_counts
    (fun i => (Sum.inr (dotProductRegister i) : (Bool × κ) ⊕ DotRegisters κ))
    dotWeightedRegister (id : Option κ → Option κ) Finset.univ.toList
    (fun i => (InputOperation.scale (some i) i : InputOperation κ (Option κ)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [dotProducts, InputOperation.cost] using hp.1
  · simpa [dotProducts, InputOperation.variableProducts] using hp.2
  · simpa [dotWeight, InputOperation.cost] using hw.1
  · simpa [dotWeight, InputOperation.variableProducts] using hw.2

theorem dot_schedule_counts [Fintype κ] : Statements.DotScheduleCounts (κ := κ) := by
  rcases dot_phase_counts (κ := κ) with ⟨hp, hpm, hw, hwm⟩
  have ha := accumulate_counts (χ := Option κ) (ι := Bool × κ) Finset.univ.toList dotResult
    (fun i : κ => .inr (dotWeightedRegister i))
  constructor
  · simp only [dotSchedule, (schedule_append_counts _ _).1, hp, hw, ha.1]
    simp [Schedule.cost, Instruction.cost, Finset.length_toList]
    omega
  · simp only [dotSchedule, (schedule_append_counts _ _).2, hpm, hwm, ha.2]
    simp [Schedule.variableProducts, Instruction.variableProducts]

theorem dot_multiply_operands [Fintype κ] : Statements.DotMultiplyOperands (κ := κ) := by
  intro d a b hm
  simp only [dotSchedule, List.mem_append, List.mem_singleton] at hm
  rcases hm with ((hp | hw) | hc) | ha
  · dsimp only [dotProducts, placedArray, tabulateSchedule] at hp
    rcases List.mem_map.mp hp with ⟨op, hop, he⟩
    rcases List.mem_map.mp hop with ⟨i, _, hi⟩
    subst op
    simp only [InputOperation.emit, Instruction.place, placeAddresses, Sum.elim_inl,
      id_eq, Instruction.multiply.injEq] at he
    rcases he with ⟨rfl, rfl, rfl⟩
    exact ⟨i, rfl, rfl⟩
  · dsimp only [dotWeight, placedArray, tabulateSchedule] at hw
    rcases List.mem_map.mp hw with ⟨op, hop, he⟩
    rcases List.mem_map.mp hop with ⟨i, _, hi⟩
    subst op
    simp [InputOperation.emit, Instruction.place] at he
  · cases hc
  · rcases List.mem_map.mp ha with ⟨i, _, he⟩
    cases he

theorem dot_schedule_separated [CommRing R] [Fintype κ] [DecidableEq κ] :
    Statements.DotScheduleSeparated (R := R) (κ := κ) := by
  intro weights k d a b hk
  obtain ⟨i, rfl, rfl⟩ := dot_multiply_operands d a b (List.mem_of_getElem? hk)
  refine ⟨LinearMap.proj i, LinearMap.proj i, ?_⟩
  intro x y
  dsimp only
  constructor <;> rw [execute_input] <;> rfl

theorem dot_schedule_correct [CommRing R] [Fintype κ] [DecidableEq κ] :
    Statements.DotScheduleCorrect (R := R) (κ := κ) := by
  intro weights state
  let constants := dotConstants weights
  let s₁ := Schedule.execute constants dotProducts state
  let s₂ := Schedule.execute constants dotWeight s₁
  let s₃ := Function.update s₂ (.inr dotResult) 0
  have hweighted (i : κ) : s₃ (.inr (dotWeightedRegister i)) =
      weights i * (state (.inl (false, i)) * state (.inl (true, i))) := by
    have hinit : s₃ (.inr (dotWeightedRegister i)) = s₂ (.inr (dotWeightedRegister i)) := by
      apply Function.update_of_ne
      intro h
      cases Sum.inr_injective h
    exact hinit.trans ((dot_weight_correct constants s₁ i).trans
      (congrArg (fun r => weights i * r) (dot_products_correct constants state i)))
  have hne (i : κ) : (Sum.inr (dotWeightedRegister i) : (Bool × κ) ⊕ DotRegisters κ) ≠
      .inr dotResult := by
    intro h
    cases Sum.inr_injective h
  have h := accumulate_correct constants Finset.univ.toList dotResult
    (fun i : κ => .inr (dotWeightedRegister i)) hne s₃
  have hzero : s₃ (.inr dotResult) = 0 := Function.update_self _ _ _
  rw [hzero, zero_add] at h
  simp_rw [hweighted] at h
  simp only [dotSchedule, execute_append]
  change Schedule.execute constants
    (accumulate Finset.univ.toList dotResult (fun i : κ => .inr (dotWeightedRegister i))) s₃
      (.inr dotResult) = _
  simpa only [Finset.sum_map_toList] using h

theorem weighted_dot_program_correct [CommRing R] [Fintype κ] [DecidableEq κ] :
    Statements.WeightedDotProgramCorrect (R := R) (κ := κ) := by
  intro weights
  have h := assemble_program_correct (Fintype.equivFin (DotRegisters κ)) (Fintype.equivFin (Option κ))
    (dotConstants weights) dotSchedule (fun _ : Unit => .inr dotResult)
  have hc := assemble_program_counts (Fintype.equivFin (DotRegisters κ)) (Fintype.equivFin (Option κ))
    (dotConstants weights) dotSchedule (fun _ : Unit => .inr dotResult)
  have hsep := assemble_program_separated (Fintype.equivFin (DotRegisters κ))
    (Fintype.equivFin (Option κ)) (dotConstants weights) dotSchedule (fun _ : Unit => .inr dotResult)
    (dot_schedule_separated weights)
  refine ⟨?_, hsep, hc.1.trans dot_schedule_counts.1, hc.2.1.trans dot_schedule_counts.2, ?_⟩
  · intro input
    funext o
    exact (congrFun (h input) o).trans (dot_schedule_correct weights _)
  · apply hc.2.2.trans
    simp only [DotRegisters, Fintype.card_option, Fintype.card_sum, Fintype.card_unit]
    omega

end MachineProofs.Arithmetic.Proofs

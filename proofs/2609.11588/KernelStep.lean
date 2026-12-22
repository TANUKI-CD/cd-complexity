module

public import specs.«2609.11588».KernelStep
public import proofs.«2609.11588».NonrecursiveExtension
public import proofs.«2609.11588».RecursiveLinear
public import proofs.Arithmetic.Separation

/-! Proofs of the full parent-step schedule specified in
`specs/2609.11588/KernelStep.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem kernel_call_placements : Statements.KernelCallPlacements (R := R) (S := S) := by
  intro model μ half ρ ρinv n child
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a b h
    exact Sum.inl_injective (Sum.inr_injective h)
  · intros; simp
  · intro side
    refine ⟨?_, by intros; simp⟩
    intro a b h
    exact Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))
  · intro side
    refine ⟨?_, by intros; simp⟩
    intro a b h
    exact Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h)))
  · intro a b h
    exact Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))))
  · intro a b h
    cases Sum.inr_injective h
  · intro a b h
    exact Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))))
  · intro j s
    rcases j with ⟨j, h⟩
    cases j with
    | inl i =>
      intro he
      cases Sum.inr_injective (Sum.inr_injective he)
    | inr j =>
      rcases j with ⟨side, i⟩
      cases side
      · intro he
        cases Sum.inr_injective he
      · intro he
        cases Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective he))))

theorem kernel_operand_copy_placement : Statements.KernelOperandCopyPlacement (R := R) (S := S) := by
  intro model μ half ρ ρinv n child minus side
  refine ⟨?_, ?_⟩
  · intro a b h
    exact congrArg Prod.snd (Sum.inl_injective (Sum.inl_injective h))
  · intro a b h
    cases minus <;> cases Sum.inr_injective h

theorem kernel_save_placement : Statements.KernelSavePlacement (R := R) (S := S) := by
  intro model μ half ρ ρinv n child
  refine ⟨?_, ?_⟩
  · intro a b h
    exact Sum.inr_injective (Sum.inl_injective h)
  · intro a b h
    cases Sum.inr_injective h

theorem kernel_preparation_call_correct : Statements.KernelPreparationCallCorrect (R := R) (S := S) := by
  intro model μ half ρ ρinv n child minus side state i
  have hs := kernel_call_placements model μ half ρ ρinv n child
  cases minus
  · have h := placed_program_call_correct (operandProgram model ρ n) (fun i => .inl (side, i))
      (kernelPlusFrame model μ half ρ ρinv n child) (fun c => .inr (.inl c)) (hs.2.1 side)
      (kernelStepConstants model μ half ρ ρinv n child) rfl state i
    exact h.trans (congrFun ((operand_program_correct model ρ n).1 (fun j => state (.inl (side, j)))) i)
  · have h := placed_program_call_correct (operandProgram model (-ρ) n) (fun i => .inl (side, i))
      (kernelMinusFrame model μ half ρ ρinv n child) (fun c => .inr (.inr (.inl c))) (hs.2.2.1 side)
      (kernelStepConstants model μ half ρ ρinv n child) rfl state i
    exact h.trans (congrFun ((operand_program_correct model (-ρ) n).1 (fun j => state (.inl (side, j)))) i)

theorem kernel_copy_correct : Statements.KernelCopyCorrect (R := R) (S := S) := by
  intro model μ half ρ ρinv n child minus side state i
  have h := placed_array_execution
    (fun i => (Sum.inr (if minus then kernelMinusFrame model μ half ρ ρinv n child (.inl i)
      else kernelPlusFrame model μ half ρ ρinv n child (.inl i)) :
        (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child))
    (kernelOperandRegister model μ half ρ ρinv n child side) (Fin.elim0 : Fin 0 → _)
    (kernel_operand_copy_placement model μ half ρ ρinv n child minus side)
    (kernelStepConstants model μ half ρ ρinv n child) Finset.univ.toList
    (fun i => (InputOperation.copy i : InputOperation (CoefficientIndex model n) (Fin 0))) state i
  simpa only [kernelCopyOperand, Finset.mem_toList, Finset.mem_univ, ite_true, InputOperation.eval] using h

theorem kernel_save_correct : Statements.KernelSaveCorrect (R := R) (S := S) := by
  intro model μ half ρ ρinv n child state i
  have h := placed_array_execution
    (fun i => (Sum.inr (kernelChildFrame model μ half ρ ρinv n child (.inl i)) :
      (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child))
    (kernelSavedRegister model μ half ρ ρinv n child) (Fin.elim0 : Fin 0 → _)
    (kernel_save_placement model μ half ρ ρinv n child)
    (kernelStepConstants model μ half ρ ρinv n child) Finset.univ.toList
    (fun i => (InputOperation.copy i : InputOperation (CoefficientIndex model n) (Fin 0))) state i
  simpa only [kernelSavePlus, Finset.mem_toList, Finset.mem_univ, ite_true, InputOperation.eval] using h

theorem kernel_call_counts : Statements.KernelCallCounts (R := R) (S := S) := by
  intro model μ half ρ ρinv n child
  have hb := placed_program_call_counts (nonrecursiveExtensionProgram model μ n)
    (Sum.inl : (Bool × CoefficientIndex model (n + 1)) →
      (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child)
    (kernelNonrecursiveFrame model μ half ρ ρinv n child)
    (Sum.inl : CallPool (nonrecursiveExtensionProgram model μ n) → KernelStepPool model μ half ρ ρinv n child)
  have hp (side : Bool) := placed_program_call_counts (operandProgram model ρ n)
    (fun i => .inl (side, i)) (kernelPlusFrame model μ half ρ ρinv n child)
    (fun c => (Sum.inr (Sum.inl c) : KernelStepPool model μ half ρ ρinv n child))
  have hm (side : Bool) := placed_program_call_counts (operandProgram model (-ρ) n)
    (fun i => .inl (side, i)) (kernelMinusFrame model μ half ρ ρinv n child)
    (fun c => (Sum.inr (Sum.inr (Sum.inl c)) : KernelStepPool model μ half ρ ρinv n child))
  have hc := placed_program_call_counts child
    (fun j : Bool × CoefficientIndex model n => (Sum.inr (kernelOperandRegister model μ half ρ ρinv n child j.1 j.2) :
      (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child))
    (kernelChildFrame model μ half ρ ρinv n child)
    (fun c => (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))) : KernelStepPool model μ half ρ ρinv n child))
  have hr := placed_program_call_counts (recombinationProgram model half ρinv n)
    (kernelRecombinationInputs model μ half ρ ρinv n child) (kernelRecombinationFrame model μ half ρ ρinv n child)
    (fun c => (Sum.inr (Sum.inr (Sum.inr (Sum.inr c))) : KernelStepPool model μ half ρ ρinv n child))
  have hB := nonrecursive_extension_counts model μ n
  have hP := operand_program_correct model ρ n
  have hM := operand_program_correct model (-ρ) n
  have hR := recombination_program_correct model half ρinv n
  exact ⟨⟨hb.1.trans hB.2.1, hb.2.trans hB.2.2.1⟩,
    (fun side => ⟨(hp side).1.trans hP.2.2.1, (hp side).2.trans hP.2.2.2.1⟩),
    (fun side => ⟨(hm side).1.trans hM.2.2.1, (hm side).2.trans hM.2.2.2.1⟩),
    hc, ⟨hr.1.trans hR.2.2.1, hr.2.trans hR.2.2.2.1⟩⟩

theorem kernel_copy_counts : Statements.KernelCopyCounts (R := R) (S := S) := by
  intro model μ half ρ ρinv n child minus side
  have hc := placed_array_counts
    (fun i => (Sum.inr (if minus then kernelMinusFrame model μ half ρ ρinv n child (.inl i)
      else kernelPlusFrame model μ half ρ ρinv n child (.inl i)) :
        (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child))
    (kernelOperandRegister model μ half ρ ρinv n child side)
    (Fin.elim0 : Fin 0 → KernelStepPool model μ half ρ ρinv n child) Finset.univ.toList
    (fun i => (InputOperation.copy i : InputOperation (CoefficientIndex model n) (Fin 0)))
  have hs := placed_array_counts
    (fun i => (Sum.inr (kernelChildFrame model μ half ρ ρinv n child (.inl i)) :
      (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child))
    (kernelSavedRegister model μ half ρ ρinv n child)
    (Fin.elim0 : Fin 0 → KernelStepPool model μ half ρ ρinv n child) Finset.univ.toList
    (fun i => (InputOperation.copy i : InputOperation (CoefficientIndex model n) (Fin 0)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [kernelCopyOperand, InputOperation.cost] using hc.1
  · simpa [kernelCopyOperand, InputOperation.variableProducts] using hc.2
  · simpa [kernelSavePlus, InputOperation.cost] using hs.1
  · simpa [kernelSavePlus, InputOperation.variableProducts] using hs.2

theorem kernel_prepare_counts : Statements.KernelPrepareCounts (R := R) (S := S) := by
  intro model μ half ρ ρinv n child minus
  have hc := kernel_call_counts model μ half ρ ρinv n child
  have hp := hc.2.1
  have hm := hc.2.2.1
  have hcopy := kernel_copy_counts model μ half ρ ρinv n child
  constructor
  · cases minus <;> simp only [kernelPrepareOperands, Bool.false_eq_true, ite_false, ite_true, (schedule_append_counts _ _).1,
      (hp _).1, (hm _).1, (hcopy _ _).1, Nat.add_zero] <;> ring
  · cases minus <;> simp only [kernelPrepareOperands, Bool.false_eq_true, ite_false, ite_true, (schedule_append_counts _ _).2,
      (hp _).2, (hm _).2, (hcopy _ _).2.1, Nat.add_zero]

theorem kernel_step_schedule_counts : Statements.KernelStepScheduleCounts (R := R) (S := S) := by
  intro model μ half ρ ρinv n child
  have hc := kernel_call_counts model μ half ρ ρinv n child
  have hp := kernel_prepare_counts model μ half ρ ρinv n child
  have hs := (kernel_copy_counts model μ half ρ ρinv n child false false).2.2
  constructor
  · simp only [kernelStepSchedule, (schedule_append_counts _ _).1, hc.1.1, (hp _).1,
      hc.2.2.2.1.1, hs.1, hc.2.2.2.2.1, Nat.add_zero]
    ring
  · simp only [kernelStepSchedule, (schedule_append_counts _ _).2, hc.1.2, (hp _).2,
      hc.2.2.2.1.2, hs.2, hc.2.2.2.2.2, Nat.add_zero]
    ring

theorem kernel_step_storage : Statements.KernelStepStorage (R := R) (S := S) := by
  intro model μ half ρ ρinv n child
  have hc := assemble_program_counts (Fintype.equivFin (KernelStepRegisters model μ half ρ ρinv n child))
    (Fintype.equivFin (KernelStepPool model μ half ρ ρinv n child))
    (kernelStepConstants model μ half ρ ρinv n child) (kernelStepSchedule model μ half ρ ρinv n child)
    (fun i => .inr (kernelRecombinationFrame model μ half ρ ρinv n child (.inl i)))
  apply hc.2.2.trans
  have hB := (nonrecursive_extension_counts model μ n).2.2.2
  have hP := (operand_program_correct model ρ n).2.2.2.2
  have hM := (operand_program_correct model (-ρ) n).2.2.2.2
  have hR := (recombination_program_correct model half ρinv n).2.2.2.2
  simp only [KernelStepPool, KernelStepRegisters, CallPool, CallRegisters, CoefficientIndex,
    Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_fin, pow_succ]
  dsimp only [Program.auxiliaryStorage] at hB hP hM hR ⊢
  nlinarith

theorem kernel_preparation_call_outside : Statements.KernelPreparationCallOutside (R := R) (S := S) := by
  intro model μ half ρ ρinv n child minus side state r hplus hminus
  cases minus
  · exact placed_program_call_outside (operandProgram model ρ n) (fun i => .inl (side, i))
      (kernelPlusFrame model μ half ρ ρinv n child) (fun c => .inr (.inl c))
      (kernelStepConstants model μ half ρ ρinv n child) state r hplus
  · exact placed_program_call_outside (operandProgram model (-ρ) n) (fun i => .inl (side, i))
      (kernelMinusFrame model μ half ρ ρinv n child) (fun c => .inr (.inr (.inl c)))
      (kernelStepConstants model μ half ρ ρinv n child) state r hminus

theorem kernel_copy_outside : Statements.KernelCopyOutside (R := R) (S := S) := by
  intro model μ half ρ ρinv n child minus side state r hr
  exact placed_array_outside
    (fun i => (Sum.inr (if minus then kernelMinusFrame model μ half ρ ρinv n child (.inl i)
      else kernelPlusFrame model μ half ρ ρinv n child (.inl i)) :
        (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child))
    (kernelOperandRegister model μ half ρ ρinv n child side) (Fin.elim0 : Fin 0 → _)
    (kernelStepConstants model μ half ρ ρinv n child) Finset.univ.toList
    (fun i => (InputOperation.copy i : InputOperation (CoefficientIndex model n) (Fin 0))) state r hr

theorem kernel_save_outside : Statements.KernelSaveOutside (R := R) (S := S) := by
  intro model μ half ρ ρinv n child state r hr
  exact placed_array_outside
    (fun i => (Sum.inr (kernelChildFrame model μ half ρ ρinv n child (.inl i)) :
      (Bool × CoefficientIndex model (n + 1)) ⊕ KernelStepRegisters model μ half ρ ρinv n child))
    (kernelSavedRegister model μ half ρ ρinv n child) (Fin.elim0 : Fin 0 → _)
    (kernelStepConstants model μ half ρ ρinv n child) Finset.univ.toList
    (fun i => (InputOperation.copy i : InputOperation (CoefficientIndex model n) (Fin 0))) state r hr

theorem kernel_prepare_correct : Statements.KernelPrepareCorrect (R := R) (S := S) := by
  intro model μ half ρ ρinv n child minus side state i
  let c := kernelStepConstants model μ half ρ ρinv n child
  let first := if minus then kernelMinusCall model μ half ρ ρinv n child false
    else kernelPlusCall model μ half ρ ρinv n child false
  let second := if minus then kernelMinusCall model μ half ρ ρinv n child true
    else kernelPlusCall model μ half ρ ρinv n child true
  let s₁ := Schedule.execute c first state
  let s₂ := Schedule.execute c (kernelCopyOperand model μ half ρ ρinv n child minus false) s₁
  let s₃ := Schedule.execute c second s₂
  let s₄ := Schedule.execute c (kernelCopyOperand model μ half ρ ρinv n child minus true) s₃
  have hcall : s₃ (.inr (kernelOperandRegister model μ half ρ ρinv n child false i)) =
      s₂ (.inr (kernelOperandRegister model μ half ρ ρinv n child false i)) := by
    apply kernel_preparation_call_outside model μ half ρ ρinv n child minus true s₂
    · intro s h; cases Sum.inr_injective h
    · intro s h; cases Sum.inr_injective h
  have hcopy : s₄ (.inr (kernelOperandRegister model μ half ρ ρinv n child false i)) =
      s₃ (.inr (kernelOperandRegister model μ half ρ ρinv n child false i)) := by
    apply kernel_copy_outside model μ half ρ ρinv n child minus true s₃
    intro j h
    have he := congrArg Prod.fst (Sum.inl_injective (Sum.inl_injective (Sum.inr_injective h)))
    cases he
  have hfalse : s₄ (.inr (kernelOperandRegister model μ half ρ ρinv n child false i)) =
      kernelOperandMap model ρ n minus (fun j => state (.inl (false, j))) i :=
    hcopy.trans (hcall.trans ((kernel_copy_correct model μ half ρ ρinv n child minus false s₁ i).trans
      (kernel_preparation_call_correct model μ half ρ ρinv n child minus false state i)))
  have hread : (fun j => s₂ (.inl (true, j))) = (fun j => state (.inl (true, j))) := by
    funext j
    dsimp only [s₂, s₁]
    rw [execute_input, execute_input]
  have htrue : s₄ (.inr (kernelOperandRegister model μ half ρ ρinv n child true i)) =
      kernelOperandMap model ρ n minus (fun j => state (.inl (true, j))) i :=
    (kernel_copy_correct model μ half ρ ρinv n child minus true s₃ i).trans
      ((kernel_preparation_call_correct model μ half ρ ρinv n child minus true s₂ i).trans
        (congrArg (fun input => kernelOperandMap model ρ n minus input i) hread))
  simp only [kernelPrepareOperands, execute_append]
  change s₄ (.inr (kernelOperandRegister model μ half ρ ρinv n child side i)) = _
  cases side
  · exact hfalse
  · exact htrue

theorem kernel_prepare_outside : Statements.KernelPrepareOutside (R := R) (S := S) := by
  intro model μ half ρ ρinv n child minus state r hp hm hb
  have hcall (side : Bool) (s : ((Bool × CoefficientIndex model (n + 1)) ⊕
      KernelStepRegisters model μ half ρ ρinv n child) → R) :=
    kernel_preparation_call_outside model μ half ρ ρinv n child minus side s r hp hm
  have hcopy (side : Bool) (s : ((Bool × CoefficientIndex model (n + 1)) ⊕
      KernelStepRegisters model μ half ρ ρinv n child) → R) :=
    kernel_copy_outside model μ half ρ ρinv n child minus side s r (hb side)
  simp only [kernelPrepareOperands, execute_append]
  rw [hcopy, hcall, hcopy, hcall]

theorem kernel_recursive_call_correct : Statements.KernelRecursiveCallCorrect (R := R) (S := S) := by
  intro model μ half ρ ρinv n child state i
  exact placed_program_call_correct child
    (fun j => .inr (kernelOperandRegister model μ half ρ ρinv n child j.1 j.2))
    (kernelChildFrame model μ half ρ ρinv n child) (fun c => .inr (.inr (.inr (.inl c))))
    (kernel_call_placements model μ half ρ ρinv n child).2.2.2.1
    (kernelStepConstants model μ half ρ ρinv n child) rfl state i

theorem kernel_nonrecursive_call_correct : Statements.KernelNonrecursiveCallCorrect (R := R) (S := S) := by
  intro model μ half ρ ρinv n child state i
  exact placed_program_call_correct (nonrecursiveExtensionProgram model μ n) Sum.inl
    (kernelNonrecursiveFrame model μ half ρ ρinv n child) Sum.inl
    (kernel_call_placements model μ half ρ ρinv n child).1
    (kernelStepConstants model μ half ρ ρinv n child) rfl state i

theorem kernel_recombination_call_correct : Statements.KernelRecombinationCallCorrect (R := R) (S := S) := by
  intro model μ half ρ ρinv n child state i
  exact placed_program_call_correct (recombinationProgram model half ρinv n)
    (kernelRecombinationInputs model μ half ρ ρinv n child)
    (kernelRecombinationFrame model μ half ρ ρinv n child) (fun c => .inr (.inr (.inr (.inr c))))
    (kernel_call_placements model μ half ρ ρinv n child).2.2.2.2
    (kernelStepConstants model μ half ρ ρinv n child) rfl state i

theorem kernel_step_schedule_correct : Statements.KernelStepScheduleCorrect (R := R) (S := S) := by
  intro model μ half ρ ρinv n child state i
  let c := kernelStepConstants model μ half ρ ρinv n child
  let sB := Schedule.execute c (kernelNonrecursiveCall model μ half ρ ρinv n child) state
  let sP := Schedule.execute c (kernelPrepareOperands model μ half ρ ρinv n child false) sB
  let sC₁ := Schedule.execute c (kernelRecursiveCall model μ half ρ ρinv n child) sP
  let sSave := Schedule.execute c (kernelSavePlus model μ half ρ ρinv n child) sC₁
  let sM := Schedule.execute c (kernelPrepareOperands model μ half ρ ρinv n child true) sSave
  let sC₂ := Schedule.execute c (kernelRecursiveCall model μ half ρ ρinv n child) sM
  have hreadB (side : Bool) : (fun j => sB (.inl (side, j))) = (fun j => state (.inl (side, j))) := by
    funext j
    exact execute_input c _ state (side, j)
  have hreadSave (side : Bool) : (fun j => sSave (.inl (side, j))) = (fun j => state (.inl (side, j))) := by
    funext j
    dsimp only [sSave, sC₁, sP, sB]
    simp only [execute_input]
  have hinputP : (fun a : Bool × CoefficientIndex model n =>
      sP (.inr (kernelOperandRegister model μ half ρ ρinv n child a.1 a.2))) =
      (fun a => kernelOperandMap model ρ n false (fun j => state (.inl (a.1, j))) a.2) := by
    funext a
    exact (kernel_prepare_correct model μ half ρ ρinv n child false a.1 sB a.2).trans
      (congrArg (fun input => kernelOperandMap model ρ n false input a.2) (hreadB a.1))
  have hinputM : (fun a : Bool × CoefficientIndex model n =>
      sM (.inr (kernelOperandRegister model μ half ρ ρinv n child a.1 a.2))) =
      (fun a => kernelOperandMap model ρ n true (fun j => state (.inl (a.1, j))) a.2) := by
    funext a
    exact (kernel_prepare_correct model μ half ρ ρinv n child true a.1 sSave a.2).trans
      (congrArg (fun input => kernelOperandMap model ρ n true input a.2) (hreadSave a.1))
  have hchildOutside (s : ((Bool × CoefficientIndex model (n + 1)) ⊕
      KernelStepRegisters model μ half ρ ρinv n child) → R) (r)
      (hr : ∀ v, r ≠ .inr (kernelChildFrame model μ half ρ ρinv n child v)) :=
    placed_program_call_outside child
      (fun j => .inr (kernelOperandRegister model μ half ρ ρinv n child j.1 j.2))
      (kernelChildFrame model μ half ρ ρinv n child) (fun c => .inr (.inr (.inr (.inl c)))) c s r hr
  have hF (j : CoefficientIndex model (n + 1)) :
      sC₂ (.inr (kernelNonrecursiveFrame model μ half ρ ρinv n child (.inl j))) =
        (nonrecursiveExtensionProgram model μ n).run (fun j => state (.inl j)) j := by
    have hCF (s) := hchildOutside s (.inr (kernelNonrecursiveFrame model μ half ρ ρinv n child (.inl j)))
      (by intro v h; cases Sum.inr_injective (Sum.inr_injective h))
    have hPF (minus : Bool) (s) := kernel_prepare_outside model μ half ρ ρinv n child minus s
      (.inr (kernelNonrecursiveFrame model μ half ρ ρinv n child (.inl j)))
      (by intro v h; cases Sum.inr_injective (Sum.inr_injective h))
      (by intro v h; cases Sum.inr_injective (Sum.inr_injective h))
      (by intro side v h; cases Sum.inr_injective h)
    have hSF (s) := kernel_save_outside model μ half ρ ρinv n child s
      (.inr (kernelNonrecursiveFrame model μ half ρ ρinv n child (.inl j)))
      (by intro v h; cases Sum.inr_injective h)
    exact (hCF sM).trans ((hPF true sSave).trans ((hSF sC₁).trans
      ((hCF sP).trans ((hPF false sB).trans (kernel_nonrecursive_call_correct model μ half ρ ρinv n child state j)))))
  have hPlus (j : CoefficientIndex model n) : sC₂ (.inr (kernelSavedRegister model μ half ρ ρinv n child j)) =
      child.run (fun a => kernelOperandMap model ρ n false (fun k => state (.inl (a.1, k))) a.2) j := by
    have hC := hchildOutside sM (.inr (kernelSavedRegister model μ half ρ ρinv n child j))
      (by intro v h; cases Sum.inr_injective h)
    have hP := kernel_prepare_outside model μ half ρ ρinv n child true sSave
      (.inr (kernelSavedRegister model μ half ρ ρinv n child j))
      (by intro v h; cases Sum.inr_injective h)
      (by intro v h; cases Sum.inr_injective h)
      (by intro side v h; cases Sum.inl_injective (Sum.inr_injective h))
    have hrun := kernel_recursive_call_correct model μ half ρ ρinv n child sP j
    rw [hinputP] at hrun
    exact hC.trans (hP.trans ((kernel_save_correct model μ half ρ ρinv n child sC₁ j).trans hrun))
  have hMinus (j : CoefficientIndex model n) : sC₂ (.inr (kernelChildFrame model μ half ρ ρinv n child (.inl j))) =
      child.run (fun a => kernelOperandMap model ρ n true (fun k => state (.inl (a.1, k))) a.2) j := by
    have hrun := kernel_recursive_call_correct model μ half ρ ρinv n child sM j
    rw [hinputM] at hrun
    exact hrun
  have hdata : (fun j => sC₂ (kernelRecombinationInputs model μ half ρ ρinv n child j)) =
      kernelStepData model μ half ρ ρinv n child (fun j => state (.inl j)) := by
    funext j
    rcases j with ⟨j, h⟩
    cases j with
    | inl j => exact hF (j, h)
    | inr j =>
      rcases j with ⟨side, j⟩
      cases side
      · exact hPlus (j, h)
      · exact hMinus (j, h)
  have hfinal := kernel_recombination_call_correct model μ half ρ ρinv n child sC₂ i
  rw [hdata] at hfinal
  simpa only [kernelStepSchedule, kernelStepResult, execute_append, sC₂, sM, sSave, sC₁, sP, sB, c] using hfinal

theorem kernel_step_program_correct : Statements.KernelStepProgramCorrect (R := R) (S := S) := by
  intro model μ half ρ ρinv n child
  have h := assemble_program_correct (Fintype.equivFin (KernelStepRegisters model μ half ρ ρinv n child))
    (Fintype.equivFin (KernelStepPool model μ half ρ ρinv n child))
    (kernelStepConstants model μ half ρ ρinv n child) (kernelStepSchedule model μ half ρ ρinv n child)
    (fun i => .inr (kernelRecombinationFrame model μ half ρ ρinv n child (.inl i)))
  have hc := assemble_program_counts (Fintype.equivFin (KernelStepRegisters model μ half ρ ρinv n child))
    (Fintype.equivFin (KernelStepPool model μ half ρ ρinv n child))
    (kernelStepConstants model μ half ρ ρinv n child) (kernelStepSchedule model μ half ρ ρinv n child)
    (fun i => .inr (kernelRecombinationFrame model μ half ρ ρinv n child (.inl i)))
  refine ⟨?_, hc.1.trans (kernel_step_schedule_counts model μ half ρ ρinv n child).1,
    hc.2.1.trans (kernel_step_schedule_counts model μ half ρ ρinv n child).2⟩
  intro input
  funext i
  exact (congrFun (h input) i).trans (kernel_step_schedule_correct model μ half ρ ρinv n child _ i)

theorem kernel_step_separated : Statements.KernelStepSeparated (R := R) (S := S) := by
  intro model μ half ρ ρinv n child hchild
  let Src := Bool × CoefficientIndex model (n + 1)
  let Reg := KernelStepRegisters model μ half ρ ρinv n child
  let Coef := KernelStepPool model μ half ρ ρinv n child
  let c := kernelStepConstants model μ half ρ ρinv n child
  let B := kernelNonrecursiveCall model μ half ρ ρinv n child
  let P := kernelPrepareOperands model μ half ρ ρinv n child
  let C := kernelRecursiveCall model μ half ρ ρinv n child
  let Save := kernelSavePlus model μ half ρ ρinv n child
  let Rec := kernelRecombinationCall model μ half ρ ρinv n child
  let states (x y : CoefficientIndex model (n + 1) → R) : (Src ⊕ Reg) → R :=
    Sum.elim (fun j => if j.1 then y j.2 else x j.2) (fun _ => 0)
  have hsafe := kernel_call_placements model μ half ρ ρinv n child
  have hcounts := kernel_call_counts model μ half ρ ρinv n child
  have hB : Schedule.SeparatedFrom c B states := by
    apply placed_program_call_separated_from (nonrecursiveExtensionProgram model μ n) Sum.inl
      (kernelNonrecursiveFrame model μ half ρ ρinv n child) Sum.inl
      (nonrecursive_extension_counts model μ n).1 hsafe.1 c rfl
      (LinearMap.id : (CoefficientIndex model (n + 1) → R) →ₗ[R] _) LinearMap.id states
    intro x y j
    exact ⟨rfl, rfl⟩
  have hP (minus : Bool) (prelude : Schedule Src Reg Coef) :
      Schedule.SeparatedFrom c (P minus) (fun x y => Schedule.execute c prelude (states x y)) :=
    separated_from_no_products c (P minus) _ (kernel_prepare_counts model μ half ρ ρinv n child minus).2
  have hSave (prelude : Schedule Src Reg Coef) :
      Schedule.SeparatedFrom c Save (fun x y => Schedule.execute c prelude (states x y)) :=
    separated_from_no_products c Save _ (kernel_copy_counts model μ half ρ ρinv n child false false).2.2.2
  have hRec (prelude : Schedule Src Reg Coef) :
      Schedule.SeparatedFrom c Rec (fun x y => Schedule.execute c prelude (states x y)) :=
    separated_from_no_products c Rec _ hcounts.2.2.2.2.2
  have hC (minus : Bool) (prelude : Schedule Src Reg Coef) :
      Schedule.SeparatedFrom c C (fun x y => Schedule.execute c (prelude ++ P minus) (states x y)) := by
    apply placed_program_call_separated_from child
      (fun j => .inr (kernelOperandRegister model μ half ρ ρinv n child j.1 j.2))
      (kernelChildFrame model μ half ρ ρinv n child) (fun c => .inr (.inr (.inr (.inl c))))
      hchild hsafe.2.2.2.1 c rfl (kernelOperandMap model ρ n minus) (kernelOperandMap model ρ n minus)
      (fun x y => Schedule.execute c (prelude ++ P minus) (states x y))
    intro x y j
    have hbuf (side : Bool) : Schedule.execute c (prelude ++ P minus) (states x y)
        (.inr (kernelOperandRegister model μ half ρ ρinv n child side j)) =
        kernelOperandMap model ρ n minus (if side then y else x) j := by
      rw [execute_append]
      have hprep := kernel_prepare_correct model μ half ρ ρinv n child minus side
        (Schedule.execute c prelude (states x y)) j
      have hread : (fun k => Schedule.execute c prelude (states x y) (.inl (side, k))) =
          (if side then y else x) := by
        funext k
        rw [execute_input]
        cases side <;> rfl
      exact hprep.trans (congrArg (fun f => kernelOperandMap model ρ n minus f j) hread)
    exact ⟨hbuf false, hbuf true⟩
  have h₁ := separated_from_append c B (P false) states hB (hP false B)
  have h₂ := separated_from_append c (B ++ P false) C states h₁ (hC false B)
  have h₃ := separated_from_append c (B ++ P false ++ C) Save states h₂ (hSave (B ++ P false ++ C))
  have h₄ := separated_from_append c (B ++ P false ++ C ++ Save) (P true) states h₃ (hP true (B ++ P false ++ C ++ Save))
  have h₅ := separated_from_append c (B ++ P false ++ C ++ Save ++ P true) C states h₄ (hC true (B ++ P false ++ C ++ Save))
  have h₆ := separated_from_append c (B ++ P false ++ C ++ Save ++ P true ++ C) Rec states h₅
    (hRec (B ++ P false ++ C ++ Save ++ P true ++ C))
  have hraw : Schedule.SeparatedProducts c (kernelStepSchedule model μ half ρ ρinv n child) :=
    (separated_from_zero c _).2 h₆
  exact assemble_program_separated (Fintype.equivFin (KernelStepRegisters model μ half ρ ρinv n child))
    (Fintype.equivFin (KernelStepPool model μ half ρ ρinv n child)) c (kernelStepSchedule model μ half ρ ρinv n child)
    (fun i => .inr (kernelRecombinationFrame model μ half ρ ρinv n child (.inl i))) hraw

theorem kernel_step_decode_result : Statements.KernelStepDecodeResult (R := R) (S := S) := by
  intro model μ half ρ ρinv n child F hchild input
  let x := decodeArray model (fun i => input (false, i))
  let y := decodeArray model (fun i => input (true, i))
  have hplus : decodeArray model
      (child.run (fun a => kernelOperandMap model ρ n false (fun k => input (a.1, k)) a.2)) =
      F (left x + ρ • imaginaryPart (right x)) (left y + ρ • imaginaryPart (right y)) := by
    have h := hchild (fun a => kernelOperandMap model ρ n false (fun k => input (a.1, k)) a.2)
    have hx := operand_linear_map_decode model ρ n (fun k => input (false, k))
    have hy := operand_linear_map_decode model ρ n (fun k => input (true, k))
    rw [show decodeArray model (fun i => kernelOperandMap model ρ n false (fun k => input (false, k)) i) =
      left x + ρ • imaginaryPart (right x) from hx] at h
    rw [show decodeArray model (fun i => kernelOperandMap model ρ n false (fun k => input (true, k)) i) =
      left y + ρ • imaginaryPart (right y) from hy] at h
    exact h
  have hminus : decodeArray model
      (child.run (fun a => kernelOperandMap model ρ n true (fun k => input (a.1, k)) a.2)) =
      F (left x + (-ρ) • imaginaryPart (right x)) (left y + (-ρ) • imaginaryPart (right y)) := by
    have h := hchild (fun a => kernelOperandMap model ρ n true (fun k => input (a.1, k)) a.2)
    have hx := operand_linear_map_decode model (-ρ) n (fun k => input (false, k))
    have hy := operand_linear_map_decode model (-ρ) n (fun k => input (true, k))
    rw [show decodeArray model (fun i => kernelOperandMap model ρ n true (fun k => input (false, k)) i) =
      left x + (-ρ) • imaginaryPart (right x) from hx] at h
    rw [show decodeArray model (fun i => kernelOperandMap model ρ n true (fun k => input (true, k)) i) =
      left y + (-ρ) • imaginaryPart (right y) from hy] at h
    exact h
  have hB := nonrecursive_extension_correct model μ n input
  have hdata : decodeArray model (kernelStepData model μ half ρ ρinv n child input) =
      (fun j : RecombinationInput n => match j with
        | .inl i => nonrecursive (fun k => algebraMap R S (μ k)) n x y i
        | .inr (false, i) => F (left x + ρ • imaginaryPart (right x)) (left y + ρ • imaginaryPart (right y)) i
        | .inr (true, i) => F (left x + (-ρ) • imaginaryPart (right x)) (left y + (-ρ) • imaginaryPart (right y)) i) := by
    funext j
    cases j with
    | inl i => exact congrFun hB i
    | inr j =>
      rcases j with ⟨side, i⟩
      cases side
      · exact congrFun hplus i
      · exact congrFun hminus i
  have h := (recombination_program_correct model half ρinv n).2.1 (kernelStepData model μ half ρ ρinv n child input)
  rw [hdata] at h
  exact h

theorem kernel_step_value_recursion (μ : ℕ → S) (half : S) (ρ ρinv : ℕ → S) :
    Statements.KernelStepValueRecursion μ half ρ ρinv := by
  intro n x y
  rfl

end MachineProofs.CayleyDickson.Proofs

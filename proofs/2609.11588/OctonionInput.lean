module

public import specs.«2609.11588».OctonionInput
public import proofs.Arithmetic.ReadArrays
public import proofs.Arithmetic.FineFrames
public import proofs.Arithmetic.LinearCounts
public import proofs.«2609.11588».Octonion

/-! Proofs of the actual real octonion preparation in
`specs/2609.11588/OctonionInput.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs

theorem octonion_shared_sum_addresses : Statements.OctonionSharedSumAddresses := by
  constructor
  · intro j k
    fin_cases j <;> fin_cases k <;> decide
  · intro x
    rfl

theorem octonion_input_read_model : Statements.OctonionInputReadModel := by
  intro input side j k part
  fin_cases j <;> fin_cases k <;> cases part <;>
    simp [octonionLeafRead, octonionInputRead, octonionInputModel, octonionBaseValue,
      octonionTailValue, octonionComponent, octonionLeafMap, octonionOperand,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem octonion_input_frozen : Statements.OctonionInputFrozen := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i r hr j _
    rcases i with ⟨side, part⟩
    cases part <;> simp [octonionPRows, InputOperation.reads] at hr <;> subst r <;>
      simp [octonionInputRead]
  · intro i r hr j _
    rcases i with ⟨side, k, part⟩
    cases part <;> fin_cases k <;> simp [octonionBaseRows, InputOperation.reads] at hr <;>
      rcases hr with rfl | rfl <;> simp [octonionInputRead]
  · intro i r hr j _
    rcases i with ⟨side, k, part⟩
    cases part <;> fin_cases k <;> simp [octonionTailRows, InputOperation.reads] at hr <;>
      rcases hr with rfl | rfl <;> simp [octonionInputRead]
  · intro i r hr j _
    rcases i with ⟨side, k⟩
    fin_cases k <;> simp [octonionSumRows, octonionSumKey, octonionLeafRead,
      InputOperation.reads] at hr <;> rcases hr with rfl | rfl <;> simp [octonionInputRead]

theorem octonion_input_row_models : Statements.OctonionInputRowModels := by
  intro input
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨side, part⟩
    cases part <;>
      simp [octonionPRows, InputOperation.eval, octonionInputConstants, octonionInputRead,
        octonionInputModel, octonionComponent, octonionOperand, Complex.mul_re, Complex.mul_im]
  · rintro ⟨side, k, part⟩
    cases part <;> fin_cases k <;>
      simp [octonionBaseRows, InputOperation.eval, octonionInputRead, octonionInputModel,
        octonionBaseValue, octonionComponent, octonionOperand, Complex.mul_re, Complex.mul_im] <;> ring
  · rintro ⟨side, k, part⟩
    cases part <;> fin_cases k <;>
      simp [octonionTailRows, InputOperation.eval, octonionInputRead, octonionInputModel,
        octonionBaseValue, octonionTailValue, octonionComponent, octonionOperand,
        Complex.mul_re, Complex.mul_im]; ring
  · rintro ⟨side, k⟩
    simp only [octonionSumRows, InputOperation.eval, octonion_input_read_model]
    rfl

theorem octonion_input_schedule_correct : Statements.OctonionInputScheduleCorrect := by
  intro input state hin r
  let m := Sum.elim input (octonionInputModel input)
  let s1 := Schedule.execute octonionInputConstants octonionPCode state
  let s2 := Schedule.execute octonionInputConstants octonionBaseCode s1
  let s3 := Schedule.execute octonionInputConstants octonionTailCode s2
  let s4 := Schedule.execute octonionInputConstants octonionSumCode s3
  have hrows := octonion_input_row_models input
  have hf := octonion_input_frozen
  have hdP : Function.Injective (Sum.inl : Bool × Bool → OctonionInputRegisters) := Sum.inl_injective
  have hdB : Function.Injective (fun k : Bool × (Fin 5 × Bool) => (.inr (.inl k) : OctonionInputRegisters)) :=
    Sum.inr_injective.comp Sum.inl_injective
  have hdT : Function.Injective (fun k : Bool × (Fin 4 × Bool) => (.inr (.inr (.inl k)) : OctonionInputRegisters)) :=
    Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inl_injective)
  have hdS : Function.Injective (fun k : Bool × Fin 11 => (.inr (.inr (.inr k)) : OctonionInputRegisters)) :=
    Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inr_injective)
  have hp (k : Bool × Bool) : s1 (.inr (.inl k)) = m (.inr (.inl k)) := by
    apply read_array_model_execution octonionInputConstants Finset.univ.toList Sum.inl octonionPRows hdP hf.1 m state hrows.1
    · rintro ⟨side, part⟩ a ha
      cases part <;> simp [octonionPRows, InputOperation.reads] at ha <;> subst a <;> exact hin _
    · simp
  have hin1 (a : OctonionRealInput) : s1 (.inl a) = input a :=
    (execute_input octonionInputConstants octonionPCode state a).trans (hin a)
  have hb (k : Bool × (Fin 5 × Bool)) : s2 (.inr (.inr (.inl k))) = m (.inr (.inr (.inl k))) := by
    apply read_array_model_execution octonionInputConstants Finset.univ.toList
      (fun k => .inr (.inl k)) octonionBaseRows hdB hf.2.1 m s1 hrows.2.1
    · rintro ⟨side, k, part⟩ a ha
      cases part <;> fin_cases k <;> simp [octonionBaseRows, InputOperation.reads] at ha <;>
        rcases ha with rfl | rfl <;> first | exact hin1 _ | exact hp _
    · simp
  have hin2 (a : OctonionRealInput) : s2 (.inl a) = input a :=
    (execute_input octonionInputConstants octonionBaseCode s1 a).trans (hin1 a)
  have ht (k : Bool × (Fin 4 × Bool)) : s3 (.inr (.inr (.inr (.inl k)))) = m (.inr (.inr (.inr (.inl k)))) := by
    apply read_array_model_execution octonionInputConstants Finset.univ.toList
      (fun k => .inr (.inr (.inl k))) octonionTailRows hdT hf.2.2.1 m s2 hrows.2.2.1
    · rintro ⟨side, k, part⟩ a ha
      cases part <;> fin_cases k <;> simp [octonionTailRows, InputOperation.reads] at ha <;>
        rcases ha with rfl | rfl <;> first | exact hin2 _ | exact hb _
    · simp
  have hin3 (a : OctonionRealInput) : s3 (.inl a) = input a :=
    (execute_input octonionInputConstants octonionTailCode s2 a).trans (hin2 a)
  have hp2 (k : Bool × Bool) : s2 (.inr (.inl k)) = m (.inr (.inl k)) := by
    exact (read_array_outside octonionInputConstants Finset.univ.toList
      (fun k => .inr (.inl k)) octonionBaseRows s1 (.inr (.inl k)) (by intros; simp)).trans (hp k)
  have hp3 (k : Bool × Bool) : s3 (.inr (.inl k)) = m (.inr (.inl k)) := by
    exact (read_array_outside octonionInputConstants Finset.univ.toList
      (fun k => .inr (.inr (.inl k))) octonionTailRows s2 (.inr (.inl k)) (by intros; simp)).trans (hp2 k)
  have hb3 (k : Bool × (Fin 5 × Bool)) : s3 (.inr (.inr (.inl k))) = m (.inr (.inr (.inl k))) := by
    exact (read_array_outside octonionInputConstants Finset.univ.toList
      (fun k => .inr (.inr (.inl k))) octonionTailRows s2 (.inr (.inr (.inl k))) (by intros; simp)).trans (hb k)
  have hs (k : Bool × Fin 11) : s4 (.inr (.inr (.inr (.inr k)))) = m (.inr (.inr (.inr (.inr k)))) := by
    apply read_array_model_execution octonionInputConstants Finset.univ.toList
      (fun k => .inr (.inr (.inr k))) octonionSumRows hdS hf.2.2.2 m s3 hrows.2.2.2
    · rintro ⟨side, k⟩ a ha
      fin_cases k <;> simp [octonionSumRows, octonionSumKey, octonionLeafRead, InputOperation.reads] at ha <;>
        rcases ha with rfl | rfl <;> first | exact hin3 _ | exact hp3 _ | exact hb3 _ | exact ht _
    · simp
  simp only [octonionInputCode, execute_append]
  change s4 (.inr r) = m (.inr r)
  rcases r with k | (k | (k | k))
  · exact (read_array_outside octonionInputConstants Finset.univ.toList
      (fun k => .inr (.inr (.inr k))) octonionSumRows s3 (.inr (.inl k)) (by intros; simp)).trans (hp3 k)
  · exact (read_array_outside octonionInputConstants Finset.univ.toList
      (fun k => .inr (.inr (.inr k))) octonionSumRows s3 (.inr (.inr (.inl k))) (by intros; simp)).trans (hb3 k)
  · exact (read_array_outside octonionInputConstants Finset.univ.toList
      (fun k => .inr (.inr (.inr k))) octonionSumRows s3 (.inr (.inr (.inr (.inl k)))) (by intros; simp)).trans (ht k)
  · exact hs k

theorem octonion_input_schedule_counts : Statements.OctonionInputScheduleCounts := by
  have hp (k : Bool × Bool) : (octonionPRows k).variableProducts = 0 ∧
      (octonionPRows k).additions = 0 ∧ (octonionPRows k).fineFixedScalarProducts octonionInputConstants = 0 := by
    rcases k with ⟨side, part⟩
    cases part <;> simp [octonionPRows, InputOperation.variableProducts, InputOperation.additions,
      InputOperation.fineFixedScalarProducts, octonionInputConstants, fineScalarCost]
  have hb (k : Bool × (Fin 5 × Bool)) : (octonionBaseRows k).variableProducts = 0 ∧
      (octonionBaseRows k).additions = 1 ∧ (octonionBaseRows k).fineFixedScalarProducts octonionInputConstants = 0 := by
    rcases k with ⟨side, j, part⟩
    cases part <;> fin_cases j <;> exact ⟨rfl, rfl, rfl⟩
  have ht (k : Bool × (Fin 4 × Bool)) : (octonionTailRows k).variableProducts = 0 ∧
      (octonionTailRows k).additions = 1 ∧ (octonionTailRows k).fineFixedScalarProducts octonionInputConstants = 0 := by
    rcases k with ⟨side, j, part⟩
    cases part <;> fin_cases j <;> exact ⟨rfl, rfl, rfl⟩
  have hs (k : Bool × Fin 11) : (octonionSumRows k).variableProducts = 0 ∧
      (octonionSumRows k).additions = 1 ∧ (octonionSumRows k).fineFixedScalarProducts octonionInputConstants = 0 :=
    ⟨rfl, rfl, rfl⟩
  have hpcode : octonionPCode.variableProducts = 0 ∧ octonionPCode.additions = 0 ∧
      octonionPCode.fineFixedScalarProducts octonionInputConstants = 0 := by
    have h := read_array_counts octonionInputConstants Finset.univ.toList
      (Sum.inl : Bool × Bool → OctonionInputRegisters) octonionPRows
    exact ⟨h.1.trans (by simp [fun k => (hp k).1]), h.2.1.trans (by simp [fun k => (hp k).2.1]),
      h.2.2.trans (by simp [fun k => (hp k).2.2])⟩
  have hbcode : octonionBaseCode.variableProducts = 0 ∧ octonionBaseCode.additions = 20 ∧
      octonionBaseCode.fineFixedScalarProducts octonionInputConstants = 0 := by
    have h := read_array_counts octonionInputConstants Finset.univ.toList
      (fun k => (.inr (.inl k) : OctonionInputRegisters)) octonionBaseRows
    exact ⟨h.1.trans (by simp [fun k => (hb k).1]), h.2.1.trans (by simp [fun k => (hb k).2.1]),
      h.2.2.trans (by simp [fun k => (hb k).2.2])⟩
  have htcode : octonionTailCode.variableProducts = 0 ∧ octonionTailCode.additions = 16 ∧
      octonionTailCode.fineFixedScalarProducts octonionInputConstants = 0 := by
    have h := read_array_counts octonionInputConstants Finset.univ.toList
      (fun k => (.inr (.inr (.inl k)) : OctonionInputRegisters)) octonionTailRows
    exact ⟨h.1.trans (by simp [fun k => (ht k).1]), h.2.1.trans (by simp [fun k => (ht k).2.1]),
      h.2.2.trans (by simp [fun k => (ht k).2.2])⟩
  have hscode : octonionSumCode.variableProducts = 0 ∧ octonionSumCode.additions = 22 ∧
      octonionSumCode.fineFixedScalarProducts octonionInputConstants = 0 := by
    have h := read_array_counts octonionInputConstants Finset.univ.toList
      (fun k => (.inr (.inr (.inr k)) : OctonionInputRegisters)) octonionSumRows
    exact ⟨h.1.trans (by simp [fun k => (hs k).1]), h.2.1.trans (by simp [fun k => (hs k).2.1]),
      h.2.2.trans (by simp [fun k => (hs k).2.2])⟩
  have hm : octonionInputCode.variableProducts = 0 := by
    simp only [octonionInputCode, (fun a b => (schedule_append_counts a b).2),
      hpcode.1, hbcode.1, htcode.1, hscode.1, Nat.add_zero]
  have ha : octonionInputCode.additions = 58 := by
    simp only [octonionInputCode, (fun a b => (schedule_linear_counts_append a b).1),
      hpcode.2.1, hbcode.2.1, htcode.2.1, hscode.2.1]
  have he : octonionInputCode.fineFixedScalarProducts octonionInputConstants = 0 := by
    simp only [octonionInputCode, (fun a b => (fine_schedule_append octonionInputConstants a b).2),
      hpcode.2.2, hbcode.2.2, htcode.2.2, hscode.2.2, Nat.add_zero]
  refine ⟨hbcode.2.1, htcode.2.1, hscode.2.1, hm, ha, he, ?_⟩
  rw [fine_schedule_cost_parts, hm, ha, he]

theorem octonion_input_program_correct : Statements.OctonionInputProgramCorrect := by
  intro input
  funext o
  have h := assemble_program_correct (Fintype.equivFin OctonionInputRegisters) (Equiv.refl (Fin 1))
    octonionInputConstants octonionInputCode octonionInputOutputs input
  rw [show octonionInputProgram.run input = _ from h]
  rcases o with ⟨side, (⟨j, k, part⟩ | i)⟩
  · have hexec (a : OctonionRealInput ⊕ OctonionInputRegisters) :
        Schedule.execute octonionInputConstants octonionInputCode (Sum.elim input (fun _ => 0)) a =
          (Sum.elim input (octonionInputModel input)) a := by
      rcases a with a | r
      · exact execute_input octonionInputConstants octonionInputCode _ a
      · exact octonion_input_schedule_correct input _ (fun _ => rfl) r
    change Schedule.execute octonionInputConstants octonionInputCode (Sum.elim input (fun _ => 0))
      (octonionLeafRead side j k part) = _
    rw [hexec, octonion_input_read_model]
    rfl
  · exact octonion_input_schedule_correct input _ (fun _ => rfl) _

theorem octonion_input_program_counts : Statements.OctonionInputProgramCounts := by
  have hs := octonion_input_schedule_counts
  have hc := assemble_program_counts (Fintype.equivFin OctonionInputRegisters) (Equiv.refl (Fin 1))
    octonionInputConstants octonionInputCode octonionInputOutputs
  have hl := assemble_program_linear_counts (Fintype.equivFin OctonionInputRegisters) (Equiv.refl (Fin 1))
    octonionInputConstants octonionInputCode octonionInputOutputs
  have hf := fine_assemble_program_counts (Fintype.equivFin OctonionInputRegisters) (Equiv.refl (Fin 1))
    octonionInputConstants octonionInputCode octonionInputOutputs
  refine ⟨hc.2.1.trans hs.2.2.2.1, hl.1.trans hs.2.2.2.2.1,
    hf.2.trans hs.2.2.2.2.2.1, hf.1.trans hs.2.2.2.2.2.2, ?_⟩
  calc
    octonionInputProgram.auxiliaryStorage = 1 + Fintype.card OctonionInputRegisters := hc.2.2
    _ = 63 := by simp only [OctonionInputRegisters, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]

end MachineProofs.CayleyDickson.Proofs

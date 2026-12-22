module

public import specs.«2609.11588».PreparedWeights
public import proofs.«2609.11588».WeightsSchedule
public import proofs.Arithmetic.LinearCounts

/-! Proofs of executed preparation and pool installation specified
in `specs/2609.11588/PreparedWeights.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v w
variable {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}

omit [CommRing R] in
theorem weight_phase_linear_counts : Statements.WeightPhaseLinearCounts := by
  intro n
  have hc := placed_array_linear_counts
    (fun j => (Sum.inr (weightChild n (weightOutput n j)) : Empty ⊕ WeightRegisters (n + 1)))
    (fun j => weightOutput (n + 1) (Fin.cons false j))
    (id : WeightPool (n + 1) → WeightPool (n + 1)) Finset.univ.toList
    (fun j => (InputOperation.copy j : InputOperation (Fin n → Bool) (WeightPool (n + 1))))
  have hs := placed_array_linear_counts
    (fun j => (Sum.inr (weightChild n (weightOutput n j)) : Empty ⊕ WeightRegisters (n + 1)))
    (weightBuffer n) (id : WeightPool (n + 1) → WeightPool (n + 1)) Finset.univ.toList
    (fun j => (InputOperation.scale (.inl (Fin.last n)) j : InputOperation (Fin n → Bool) (WeightPool (n + 1))))
  have hn := placed_array_linear_counts (weightNegateInputs n)
    (fun j => weightOutput (n + 1) (Fin.cons true j))
    (id : WeightPool (n + 1) → WeightPool (n + 1)) Finset.univ.toList
    (fun j => (InputOperation.subtract none (some j) : InputOperation (Option (Fin n → Bool)) (WeightPool (n + 1))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [weightCopy, InputOperation.additions] using hc.1
  · simpa [weightCopy, InputOperation.fixedScalarProducts] using hc.2
  · simpa [weightScale, InputOperation.additions] using hs.1
  · simpa [weightScale, InputOperation.fixedScalarProducts] using hs.2
  · simpa [weightNegate, InputOperation.additions] using hn.1
  · simpa [weightNegate, InputOperation.fixedScalarProducts] using hn.2

omit [CommRing R] in
theorem weight_schedule_linear_counts : Statements.WeightScheduleLinearCounts := by
  intro n
  induction n with
  | zero =>
    have h := tabulated_linear_counts (Finset.univ.toList : List (Fin 0 → Bool))
      (id : (Fin 0 → Bool) → WeightRegisters 0)
      (fun _ => (InputOperation.constant (.inr true) : InputOperation Empty (WeightPool 0)))
    constructor
    · have ha : (weightSchedule 0).additions = 0 := h.1.trans (by simp [InputOperation.additions])
      rw [ha]
      decide
    · have he : (weightSchedule 0).fixedScalarProducts = 0 := h.2.trans (by simp [InputOperation.fixedScalarProducts])
      rw [he]
      decide
  | succ n ih =>
    have hh := schedule_placed_linear_counts (Empty.elim : Empty → Empty ⊕ WeightRegisters (n + 1))
      (weightChild n) (weightPoolEmbedding n) (weightSchedule n)
    have hp := weight_phase_linear_counts n
    have hza : Schedule.additions
        ([.constant (weightZero n) (.inr false)] : Schedule Empty (WeightRegisters (n + 1)) (WeightPool (n + 1))) = 0 := rfl
    have hze : Schedule.fixedScalarProducts
        ([.constant (weightZero n) (.inr false)] : Schedule Empty (WeightRegisters (n + 1)) (WeightPool (n + 1))) = 0 := rfl
    constructor
    · simp only [weightSchedule, (schedule_linear_counts_append _ _).1, hp.1, hp.2.2.1, hp.2.2.2.2.1,
        weightChildCall, hh.1, hza, Nat.add_zero]
      rw [pow_succ]
      omega
    · simp only [weightSchedule, (schedule_linear_counts_append _ _).2, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.2,
        weightChildCall, hh.2, hze, Nat.add_zero]
      rw [pow_succ]
      omega

theorem weights_program_linear_counts : Statements.WeightsProgramLinearCounts (R := R) := by
  intro μ n
  have h := assemble_program_linear_counts (Fintype.equivFin (WeightRegisters n))
    (Fintype.equivFin (WeightPool n)) (weightConstants μ n) (weightSchedule n)
    (fun i => .inr (weightOutput n i))
  have hs := weight_schedule_linear_counts n
  change (weightsProgram μ n).additions = (weightSchedule n).additions ∧
    (weightsProgram μ n).fixedScalarProducts = (weightSchedule n).fixedScalarProducts at h
  constructor <;> omega

theorem weight_ancestor_value : Statements.WeightAncestorValue (R := R) := by
  intro μ lower distance i
  induction distance with
  | zero => rfl
  | succ distance ih =>
    change pairingWeights μ (lower + distance) (weightAncestor lower distance i) = _
    exact ih

theorem weight_lower_in_top : Statements.WeightLowerInTop (R := R) := by
  intro μ lower n hn i
  obtain ⟨distance, rfl⟩ : ∃ distance, n = lower + distance := ⟨n - lower, by omega⟩
  exact ⟨weightAncestor lower distance i, weight_ancestor_value μ lower distance i⟩

theorem weight_constant_address_correct : Statements.WeightConstantAddressCorrect (R := R) (ι := ι) (ο := ο) := by
  classical
  intro μ n p c
  by_cases hex : ∃ i : Fin n → Bool, p.constants c = pairingWeights μ n i
  · have ha : weightConstantAddress μ n p c = some (Classical.choose hex) := by simp [weightConstantAddress, hex]
    constructor
    · intro i hi
      rw [ha] at hi
      cases Option.some.inj hi
      exact Classical.choose_spec hex
    · intro he
      rw [ha] at he
      cases he
  · have ha : weightConstantAddress μ n p c = none := by simp [weightConstantAddress, hex]
    constructor
    · intro i hi
      rw [ha] at hi
      cases hi
    · intro _ i hi
      exact hex ⟨i, hi⟩

theorem weight_constant_prepared_origin : Statements.WeightConstantPreparedOrigin (R := R) (ι := ι) (ο := ο) := by
  intro μ n p c lower hn i hi
  obtain ⟨k, hk⟩ := weight_lower_in_top μ lower n hn i
  have hc := weight_constant_address_correct μ n p c
  cases ha : weightConstantAddress μ n p c with
  | none => exact ((hc.2 ha k) (hi.trans hk.symm)).elim
  | some j =>
    refine ⟨j, rfl, (hc.1 j ha).symm.trans hi, ?_, ?_⟩
    · simp [weightInstallRow, ha]
    · simp [weightOtherConstant, ha]

theorem weight_install_program_correct : Statements.WeightInstallProgramCorrect (R := R) (ι := ι) (ο := ο) := by
  intro μ n p
  have hc := tabulate_program_correct p.constantCount (weightOtherConstant μ n p) (weightInstallRow μ n p)
  have hm := tabulate_program_counts p.constantCount (weightOtherConstant μ n p) (weightInstallRow μ n p)
  have hl := tabulate_program_linear_counts p.constantCount (weightOtherConstant μ n p) (weightInstallRow μ n p)
  have hz (c : Fin p.constantCount) : (weightInstallRow μ n p c).variableProducts = 0 := by
    unfold weightInstallRow
    split <;> rfl
  have ha (c : Fin p.constantCount) : (weightInstallRow μ n p c).additions = 0 := by
    unfold weightInstallRow
    split <;> rfl
  have he (c : Fin p.constantCount) : (weightInstallRow μ n p c).fixedScalarProducts = 0 := by
    unfold weightInstallRow
    split <;> rfl
  have hM : (weightInstallProgram μ n p).variableProducts = 0 := by
    simpa [weightInstallProgram, hz] using hm.2.1
  have hA : (weightInstallProgram μ n p).additions = 0 := by
    simpa [weightInstallProgram, ha] using hl.1
  have hE : (weightInstallProgram μ n p).fixedScalarProducts = 0 := by
    simpa [weightInstallProgram, he] using hl.2
  refine ⟨?_, hM, hA, hE, ?_, rfl⟩
  · intro prepared
    funext c
    refine (congrFun (hc prepared) c).trans ?_
    cases hi : weightConstantAddress μ n p c <;> simp [weightInstallRow, hi, InputOperation.eval]
  · rw [program_cost_parts, hM, hA, hE]

theorem weight_installed_constants : Statements.WeightInstalledConstants (R := R) (ι := ι) (ο := ο) := by
  intro μ n p
  rw [(weight_install_program_correct μ n p).1, (weights_program_correct μ n).1 Empty.elim]
  funext c
  change (weightConstantAddress μ n p c).elim (weightOtherConstant μ n p c) (pairingWeights μ n) = p.constants c
  cases ha : weightConstantAddress μ n p c with
  | none => simp [weightOtherConstant, ha]
  | some i => exact ((weight_constant_address_correct μ n p c).1 i ha).symm

theorem weight_prepared_program_eq : Statements.WeightPreparedProgramEq (R := R) (ι := ι) (ο := ο) := by
  intro μ n p
  unfold weightPreparedProgram
  rw [weight_installed_constants]

theorem weight_prepared_counts : Statements.WeightPreparedCounts (R := R) (ι := ι) (ο := ο) := by
  intro μ n p
  have h := weights_program_correct μ n
  have hl := weights_program_linear_counts μ n
  have hi := weight_install_program_correct μ n p
  have hp : 1 ≤ 2 ^ n := by have : 0 < 2 ^ n := pow_pos (by decide) n; omega
  have ht : (weightsProgram μ n).cost = 2 * (2 ^ n - 1) := by omega
  unfold weightPreparedVariableProducts weightPreparedAdditions weightPreparedFixedProducts weightPreparedCost
  rw [weight_prepared_program_eq, h.2.2.1, hl.1, hl.2, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, ht]
  omega

theorem weight_prepared_storage_bound : Statements.WeightPreparedStorageBound (R := R) (ι := ι) (ο := ο) := by
  intro μ n p
  unfold weightPreparedStorage
  rw [(weight_install_program_correct μ n p).2.2.2.2.2, weight_prepared_program_eq]
  have h := (weights_program_correct μ n).2.2.2
  have hc : p.constantCount ≤ p.auxiliaryStorage := by unfold Program.auxiliaryStorage; omega
  omega

theorem weight_prepared_cost_parts : Statements.WeightPreparedCostParts (R := R) (ι := ι) (ο := ο) := by
  intro μ n p
  unfold weightPreparedCost weightPreparedVariableProducts weightPreparedAdditions weightPreparedFixedProducts
  rw [program_cost_parts (weightsProgram μ n), program_cost_parts (weightInstallProgram μ n p),
    program_cost_parts (weightPreparedProgram μ n p)]
  omega

end MachineProofs.CayleyDickson.Proofs

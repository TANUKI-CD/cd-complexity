module

public import specs.«2609.11588».WeightsSchedule
public import proofs.«2609.11588».PairingSchedule

/-! Proofs of concrete weight preparation, its shared pool, and its
linear bounds specified in `specs/2609.11588/WeightsSchedule.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem weight_register_bound : Statements.WeightRegisterBound := by
  intro n
  induction n with
  | zero => change Fintype.card (Fin 0 → Bool) ≤ 4 * 2 ^ 0; simp
  | succ n ih =>
    have hc : Fintype.card (WeightRegisters (n + 1)) =
        2 ^ (n + 1) + (2 ^ n + (1 + Fintype.card (WeightRegisters n))) := by
      simp [WeightRegisters, Fintype.card_sum]
    have hp : 0 < 2 ^ n := pow_pos (by decide) n
    rw [hc, pow_succ]
    omega

theorem weight_pool_bound : Statements.WeightPoolBound := by
  intro n
  have hcard (k : ℕ) : Fintype.card (WeightPool k) = k + 2 := by
    simp [WeightPool, Fintype.card_sum]
  rw [hcard]
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < 2 ^ n := pow_pos (by decide) n
    rw [pow_succ]
    omega

theorem weight_child_correct (μ : ℕ → R) : Statements.WeightChildCorrect μ := by
  intro n child hc state i
  have hs : SafePlacement (Empty.elim : Empty → Empty ⊕ WeightRegisters (n + 1)) (weightChild n) := by
    refine ⟨?_, ?_⟩
    · intro a b h
      exact Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))
    · intro j; exact j.elim
  have h := congrFun (placed_execution _ _ (weightPoolEmbedding n) hs (weightConstants μ (n + 1))
    child state) (.inr (weightOutput n i))
  have he : weightConstants μ (n + 1) ∘ weightPoolEmbedding n = weightConstants μ n := by
    funext c
    cases c <;> rfl
  rw [he] at h
  exact h.trans (hc _ i)

theorem weight_copy_correct (μ : ℕ → R) : Statements.WeightCopyCorrect μ := by
  intro n state i
  have hs : SafePlacement
      (fun j => (Sum.inr (weightChild n (weightOutput n j)) : Empty ⊕ WeightRegisters (n + 1)))
      (fun j => weightOutput (n + 1) (Fin.cons false j)) := by
    refine ⟨?_, ?_⟩
    · intro a b h
      exact (Fin.cons_inj.mp (Sum.inl_injective h)).2
    · intro a b h
      cases Sum.inr_injective h
  have h := placed_array_execution _ _ (id : WeightPool (n + 1) → WeightPool (n + 1)) hs
    (weightConstants μ (n + 1)) Finset.univ.toList
    (fun j => (InputOperation.copy j : InputOperation (Fin n → Bool) (WeightPool (n + 1)))) state i
  simpa [weightCopy, InputOperation.eval] using h

theorem weight_scale_correct (μ : ℕ → R) : Statements.WeightScaleCorrect μ := by
  intro n state i
  have hs : SafePlacement
      (fun j => (Sum.inr (weightChild n (weightOutput n j)) : Empty ⊕ WeightRegisters (n + 1)))
      (weightBuffer n) := by
    refine ⟨?_, ?_⟩
    · intro a b h
      exact Sum.inl_injective (Sum.inr_injective h)
    · intro a b h
      cases Sum.inr_injective (Sum.inr_injective h)
  have h := placed_array_execution _ _ (id : WeightPool (n + 1) → WeightPool (n + 1)) hs
    (weightConstants μ (n + 1)) Finset.univ.toList
    (fun j => (InputOperation.scale (.inl (Fin.last n)) j :
      InputOperation (Fin n → Bool) (WeightPool (n + 1)))) state i
  simpa [weightScale, InputOperation.eval, weightConstants] using h

theorem weight_negate_correct (μ : ℕ → R) : Statements.WeightNegateCorrect μ := by
  intro n state i
  have hs : SafePlacement (weightNegateInputs n)
      (fun j => weightOutput (n + 1) (Fin.cons true j)) := by
    refine ⟨?_, ?_⟩
    · intro a b h
      exact (Fin.cons_inj.mp (Sum.inl_injective h)).2
    · intro a b h
      cases a <;> cases Sum.inr_injective h
  have h := placed_array_execution _ _ (id : WeightPool (n + 1) → WeightPool (n + 1)) hs
    (weightConstants μ (n + 1)) Finset.univ.toList
    (fun j => (InputOperation.subtract none (some j) :
      InputOperation (Option (Fin n → Bool)) (WeightPool (n + 1)))) state i
  simpa [weightNegate, InputOperation.eval, weightNegateInputs] using h

theorem weight_phase_preservation (μ : ℕ → R) : Statements.WeightPhasePreservation μ := by
  intro n state i
  have hc (r : Empty ⊕ WeightRegisters (n + 1))
      (hr : ∀ j : Fin n → Bool, r ≠ .inr (weightOutput (n + 1) (Fin.cons false j))) :=
    placed_array_outside
      (fun j => (Sum.inr (weightChild n (weightOutput n j)) : Empty ⊕ WeightRegisters (n + 1)))
      (fun j => weightOutput (n + 1) (Fin.cons false j))
      (id : WeightPool (n + 1) → WeightPool (n + 1)) (weightConstants μ (n + 1)) Finset.univ.toList
      (fun j => (InputOperation.copy j : InputOperation (Fin n → Bool) (WeightPool (n + 1)))) state r hr
  have hs (r : Empty ⊕ WeightRegisters (n + 1))
      (hr : ∀ j : Fin n → Bool, r ≠ .inr (weightBuffer n j)) :=
    placed_array_outside
      (fun j => (Sum.inr (weightChild n (weightOutput n j)) : Empty ⊕ WeightRegisters (n + 1)))
      (weightBuffer n) (id : WeightPool (n + 1) → WeightPool (n + 1))
      (weightConstants μ (n + 1)) Finset.univ.toList
      (fun j => (InputOperation.scale (.inl (Fin.last n)) j :
        InputOperation (Fin n → Bool) (WeightPool (n + 1)))) state r hr
  refine ⟨hc _ ?_, hc _ ?_, hs _ ?_, hs _ ?_, ?_⟩
  · intro j h; cases Sum.inr_injective h
  · intro j h; cases Sum.inr_injective h
  · intro j h; cases Sum.inr_injective (Sum.inr_injective h)
  · intro j h; cases Sum.inr_injective h
  · apply placed_array_outside (weightNegateInputs n)
      (fun j => weightOutput (n + 1) (Fin.cons true j))
      (id : WeightPool (n + 1) → WeightPool (n + 1)) (weightConstants μ (n + 1)) Finset.univ.toList
      _ state (.inr (weightOutput (n + 1) (Fin.cons false i)))
    intro j h
    have he := congrArg (fun k : Fin (n + 1) → Bool => k 0)
      (Sum.inl_injective (Sum.inr_injective h))
    simp at he

theorem weight_phases_preserve_child (μ : ℕ → R) : Statements.WeightPhasesPreserveChild μ := by
  intro n state r
  refine ⟨?_, ?_, ?_⟩
  · apply placed_array_outside
      (fun j => (Sum.inr (weightChild n (weightOutput n j)) : Empty ⊕ WeightRegisters (n + 1)))
      (fun j => weightOutput (n + 1) (Fin.cons false j))
      (id : WeightPool (n + 1) → WeightPool (n + 1)) (weightConstants μ (n + 1)) Finset.univ.toList
      _ state (.inr (weightChild n r))
    intro j h
    cases Sum.inr_injective h
  · apply placed_array_outside
      (fun j => (Sum.inr (weightChild n (weightOutput n j)) : Empty ⊕ WeightRegisters (n + 1)))
      (weightBuffer n) (id : WeightPool (n + 1) → WeightPool (n + 1))
      (weightConstants μ (n + 1)) Finset.univ.toList _ state (.inr (weightChild n r))
    intro j h
    cases Sum.inr_injective (Sum.inr_injective h)
  · apply placed_array_outside (weightNegateInputs n)
      (fun j => weightOutput (n + 1) (Fin.cons true j))
      (id : WeightPool (n + 1) → WeightPool (n + 1)) (weightConstants μ (n + 1)) Finset.univ.toList
      _ state (.inr (weightChild n r))
    intro j h
    cases Sum.inr_injective h

theorem weight_schedule_child_state (μ : ℕ → R) : Statements.WeightScheduleChildState μ := by
  intro n state r
  simp only [weightSchedule, execute_append]
  rw [(weight_phases_preserve_child μ n _ r).2.2,
    (weight_phases_preserve_child μ n _ r).2.1, (weight_phases_preserve_child μ n _ r).1]
  change Function.update
    (Schedule.execute (weightConstants μ (n + 1)) (weightChildCall n (weightSchedule n)) state)
    (Sum.inr (weightZero n)) 0 (Sum.inr (weightChild n r)) = _
  apply Function.update_of_ne
  intro h
  cases Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))

theorem weight_phase_counts : Statements.WeightPhaseCounts := by
  intro n
  have hc := placed_array_counts
    (fun j => (Sum.inr (weightChild n (weightOutput n j)) : Empty ⊕ WeightRegisters (n + 1)))
    (fun j => weightOutput (n + 1) (Fin.cons false j))
    (id : WeightPool (n + 1) → WeightPool (n + 1)) Finset.univ.toList
    (fun j => (InputOperation.copy j : InputOperation (Fin n → Bool) (WeightPool (n + 1))))
  have hs := placed_array_counts
    (fun j => (Sum.inr (weightChild n (weightOutput n j)) : Empty ⊕ WeightRegisters (n + 1)))
    (weightBuffer n) (id : WeightPool (n + 1) → WeightPool (n + 1)) Finset.univ.toList
    (fun j => (InputOperation.scale (.inl (Fin.last n)) j :
      InputOperation (Fin n → Bool) (WeightPool (n + 1))))
  have hn := placed_array_counts (weightNegateInputs n)
    (fun j => weightOutput (n + 1) (Fin.cons true j))
    (id : WeightPool (n + 1) → WeightPool (n + 1)) Finset.univ.toList
    (fun j => (InputOperation.subtract none (some j) :
      InputOperation (Option (Fin n → Bool)) (WeightPool (n + 1))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [weightCopy, InputOperation.cost] using hc.1
  · simpa [weightCopy, InputOperation.variableProducts] using hc.2
  · simpa [weightScale, InputOperation.cost] using hs.1
  · simpa [weightScale, InputOperation.variableProducts] using hs.2
  · simpa [weightNegate, InputOperation.cost] using hn.1
  · simpa [weightNegate, InputOperation.variableProducts] using hn.2

theorem weight_schedule_counts : Statements.WeightScheduleCounts := by
  intro n
  induction n with
  | zero =>
    have h := tabulated_counts (Finset.univ.toList : List (Fin 0 → Bool))
      (id : (Fin 0 → Bool) → WeightRegisters 0)
      (fun _ => (InputOperation.constant (.inr true) : InputOperation Empty (WeightPool 0)))
    have hc : Schedule.cost (weightSchedule 0) = 0 := h.1.trans (by simp [InputOperation.cost])
    exact ⟨by rw [hc]; decide, h.2.trans (by simp [InputOperation.variableProducts])⟩
  | succ n ih =>
    have hh := placed_schedule_counts (Empty.elim : Empty → Empty ⊕ WeightRegisters (n + 1))
      (weightChild n) (weightPoolEmbedding n) (weightSchedule n)
    rcases weight_phase_counts n with ⟨hc, hcm, hs, hsm, hn, hnm⟩
    have hz : Schedule.cost
        ([.constant (weightZero n) (.inr false)] : Schedule Empty (WeightRegisters (n + 1)) (WeightPool (n + 1))) = 0 := rfl
    constructor
    · simp only [weightSchedule, (schedule_append_counts _ _).1, hc, hs, hn,
        weightChildCall, hh.1, hz, Nat.add_zero]
      rw [pow_succ]
      omega
    · simp only [weightSchedule, (schedule_append_counts _ _).2, hcm, hsm, hnm,
        weightChildCall, hh.2, ih.2]
      simp [Schedule.variableProducts, Instruction.variableProducts]

theorem weight_schedule_correct (μ : ℕ → R) : Statements.WeightScheduleCorrect μ := by
  intro n
  induction n with
  | zero =>
    intro state i
    have h := tabulated_execution (ο := WeightRegisters 0) (weightConstants μ 0)
      (Finset.univ.toList : List (Fin 0 → Bool)) (id : (Fin 0 → Bool) → WeightRegisters 0)
      (fun _ => (InputOperation.constant (.inr true) : InputOperation Empty (WeightPool 0)))
      Function.injective_id state i
    simpa only [weightSchedule, weightOutput, pairingWeights, Finset.mem_toList, Finset.mem_univ,
      ite_true, InputOperation.eval, weightConstants, Sum.elim_inr, id_eq] using h
  | succ n ih =>
    intro state i
    let constants := weightConstants μ (n + 1)
    let s₁ := Schedule.execute constants (weightChildCall n (weightSchedule n)) state
    let s₂ := Function.update s₁ (.inr (weightZero n)) 0
    let s₃ := Schedule.execute constants (weightCopy n) s₂
    let s₄ := Schedule.execute constants (weightScale n) s₃
    let s₅ := Schedule.execute constants (weightNegate n) s₄
    have hchild (j : Fin n → Bool) : s₂ (.inr (weightChild n (weightOutput n j))) = pairingWeights μ n j := by
      have hinit : s₂ (.inr (weightChild n (weightOutput n j))) = s₁ (.inr (weightChild n (weightOutput n j))) := by
        apply Function.update_of_ne
        intro h
        cases Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))
      exact hinit.trans (weight_child_correct μ n (weightSchedule n) ih state j)
    have hleft (j : Fin n → Bool) : s₅ (.inr (weightOutput (n + 1) (Fin.cons false j))) = pairingWeights μ n j := by
      exact (weight_phase_preservation μ n s₄ j).2.2.2.2 |>.trans
        ((weight_phase_preservation μ n s₃ j).2.2.2.1.trans
          ((weight_copy_correct μ n s₂ j).trans (hchild j)))
    have hzero : s₄ (.inr (weightZero n)) = 0 := by
      exact (weight_phase_preservation μ n s₃ (fun _ => false)).2.2.1 |>.trans
        ((weight_phase_preservation μ n s₂ (fun _ => false)).2.1.trans (Function.update_self _ _ _))
    have hbuffer (j : Fin n → Bool) : s₄ (.inr (weightBuffer n j)) = μ (n + 1) * pairingWeights μ n j := by
      exact (weight_scale_correct μ n s₃ j).trans (congrArg (fun r => μ (n + 1) * r)
        ((weight_phase_preservation μ n s₂ j).1.trans (hchild j)))
    have hright (j : Fin n → Bool) : s₅ (.inr (weightOutput (n + 1) (Fin.cons true j))) =
        (-μ (n + 1)) * pairingWeights μ n j := by
      have h := weight_negate_correct μ n s₄ j
      rw [hzero, hbuffer] at h
      simpa only [zero_sub, neg_mul] using h
    simp only [weightSchedule, execute_append]
    change s₅ (.inr (weightOutput (n + 1) i)) = _
    rcases (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective i with ⟨⟨side, j⟩, rfl⟩
    cases side
    · change s₅ (.inr (weightOutput (n + 1) (Fin.cons false j))) = pairingWeights μ n j
      exact hleft j
    · change s₅ (.inr (weightOutput (n + 1) (Fin.cons true j))) = (-μ (n + 1)) * pairingWeights μ n j
      exact hright j

theorem weights_program_correct (μ : ℕ → R) : Statements.WeightsProgramCorrect μ := by
  intro n
  have h := assemble_program_correct (Fintype.equivFin (WeightRegisters n))
    (Fintype.equivFin (WeightPool n)) (weightConstants μ n) (weightSchedule n)
    (fun i => .inr (weightOutput n i))
  have hc := assemble_program_counts (Fintype.equivFin (WeightRegisters n))
    (Fintype.equivFin (WeightPool n)) (weightConstants μ n) (weightSchedule n)
    (fun i => .inr (weightOutput n i))
  refine ⟨?_, ?_, hc.2.1.trans (weight_schedule_counts n).2, ?_⟩
  · intro input
    funext i
    exact (congrFun (h input) i).trans (weight_schedule_correct μ n _ i)
  · exact (congrArg (· + 2) hc.1).trans (weight_schedule_counts n).1
  · apply hc.2.2.trans_le
    have hr := weight_register_bound n
    have hp := weight_pool_bound n
    omega

theorem weight_all_levels_correct (μ : ℕ → R) : Statements.WeightAllLevelsCorrect μ := by
  intro lower distance
  induction distance with
  | zero => exact weight_schedule_correct μ lower
  | succ distance ih =>
    intro state i
    change Schedule.execute (weightConstants μ (lower + distance + 1))
      (weightSchedule (lower + distance + 1)) state
      (.inr (weightChild (lower + distance) (weightDescendant lower distance i))) = _
    rw [weight_schedule_child_state]
    have hs : SafePlacement
        (Empty.elim : Empty → Empty ⊕ WeightRegisters (lower + distance + 1))
        (weightChild (lower + distance)) := by
      refine ⟨?_, ?_⟩
      · intro a b h
        exact Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))
      · intro j; exact j.elim
    have h := congrFun (placed_execution _ _ (weightPoolEmbedding (lower + distance)) hs
      (weightConstants μ (lower + distance + 1)) (weightSchedule (lower + distance)) state)
      (.inr (weightDescendant lower distance i))
    have he : weightConstants μ (lower + distance + 1) ∘ weightPoolEmbedding (lower + distance) =
        weightConstants μ (lower + distance) := by
      funext c
      cases c <;> rfl
    rw [he] at h
    exact h.trans (ih _ i)

end MachineProofs.CayleyDickson.Proofs

module

public import specs.Arithmetic.LinearFormCombinations

/-! Proofs of the counted weighted-sum traces in
`specs/Arithmetic/LinearFormCombinations.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

theorem linear_form_program_retains_inputs : Statements.LinearFormProgramRetainsInputs (V := V) := by
  intro initial values count trace
  induction trace with
  | start => exact List.Subset.refl _
  | copy previous value hv ih => exact List.Subset.trans ih (List.subset_append_left ..)
  | scale previous a value hv ih => exact List.Subset.trans ih (List.subset_append_left ..)
  | zero previous ih => exact List.Subset.trans ih (List.subset_append_left ..)
  | add previous left right hl hr ih => exact List.Subset.trans ih (List.subset_append_left ..)
  | subtract previous left right hl hr ih => exact List.Subset.trans ih (List.subset_append_left ..)

theorem linear_form_program_combination {κ : Type v} :
    Statements.LinearFormProgramCombination (V := V) (κ := κ) := by
  classical
  intro initial values count trace support term weight havailable
  revert havailable
  induction support using Finset.induction_on with
  | empty =>
    intro havailable
    refine ⟨values ++ [0], ?_, List.subset_append_left .., ?_⟩
    · simpa using LinearFormProgram.zero trace
    · simp
  | @insert i support hi ih =>
    intro havailable
    by_cases he : support = ∅
    · subst support
      refine ⟨values ++ [weight i • term i], ?_, List.subset_append_left .., ?_⟩
      · simpa using LinearFormProgram.scale trace (weight i) (term i) (havailable i (by simp))
      · simp
    · obtain ⟨after, hafter, hretain, hsum⟩ := ih (fun j hj => havailable j (Finset.mem_insert_of_mem hj))
      have hiavailable : term i ∈ after := hretain (havailable i (Finset.mem_insert_self _ _))
      have hscale := LinearFormProgram.scale hafter (weight i) (term i) hiavailable
      have hadd := LinearFormProgram.add hscale (weight i • term i)
        (∑ j ∈ support, weight j • term j) (by simp) (List.mem_append_left _ hsum)
      refine ⟨(after ++ [weight i • term i]) ++
        [weight i • term i + ∑ j ∈ support, weight j • term j], ?_, ?_, ?_⟩
      · have hcard : 0 < support.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
        have hc : count + (support.card - 1) + 1 = count + ((insert i support).card - 1) := by
          rw [Finset.card_insert_of_notMem hi]
          omega
        exact hc ▸ hadd
      · exact List.Subset.trans hretain
          (List.Subset.trans (List.subset_append_left ..) (List.subset_append_left ..))
      · simp [Finset.sum_insert hi]

theorem linear_form_program_combination_batch {κ : Type v} {ο : Type w} :
    Statements.LinearFormProgramCombinationBatch (V := V) (κ := κ) (ο := ο) := by
  classical
  intro initial values count trace rows support term weight havailable
  revert havailable
  induction rows using Finset.induction_on with
  | empty =>
    intro havailable
    exact ⟨values, by simpa using trace, List.Subset.refl _, by simp⟩
  | @insert o rows ho ih =>
    intro havailable
    obtain ⟨after, hafter, hretain, hrows⟩ := ih
      (fun p hp i hi => havailable p (Finset.mem_insert_of_mem hp) i hi)
    obtain ⟨final, hfinal, hretainFinal, hrow⟩ := linear_form_program_combination
      initial after (count + ∑ p ∈ rows, ((support p).card - 1)) hafter
      (support o) (term o) (weight o)
      (fun i hi => hretain (havailable o (Finset.mem_insert_self _ _) i hi))
    refine ⟨final, ?_, List.Subset.trans hretain hretainFinal, ?_⟩
    · simpa only [Finset.sum_insert ho, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfinal
    · intro p hp
      rcases Finset.mem_insert.mp hp with he | hp
      · simpa only [he] using hrow
      · exact hretainFinal (hrows p hp)

end MachineProofs.Arithmetic.Proofs

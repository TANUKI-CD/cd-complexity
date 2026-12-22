module

public import specs.Arithmetic.LinearFormPrograms
public import proofs.Arithmetic.CoordinateForms

/-! Proofs of the source linear-program addition bounds in
`specs/Arithmetic/LinearFormPrograms.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v
variable {V : Type u} [AddCommGroup V] [Module ℝ V] {κ : Type v}

theorem generated_form_count_bound [Fintype κ] :
    Statements.GeneratedFormCountBound (V := V) (κ := κ) := by
  intro targets hnonzero hdistinct initial values count trace
  induction trace with
  | start => omega
  | @copy values count previous value hv ih =>
    rw [seen_form_copy targets values value hv]
    exact ih
  | @scale values count previous a value hv ih =>
    calc
      (seenFormIndices targets (values ++ [a • value])).card ≤
          (seenFormIndices targets (values ++ [value])).card := Finset.card_le_card (seen_form_scale targets values a value)
      _ = (seenFormIndices targets values).card := congrArg Finset.card (seen_form_copy targets values value hv)
      _ ≤ _ := ih
  | @zero values count previous ih =>
    rw [seen_form_zero targets hnonzero values]
    exact ih
  | @add values count previous left right hl hr ih =>
    have h := seen_form_append_card targets hnonzero hdistinct values (left + right)
    omega
  | @subtract values count previous left right hl hr ih =>
    have h := seen_form_append_card targets hnonzero hdistinct values (left - right)
    omega

theorem generated_form_addition_lower_bound [Fintype κ] :
    Statements.GeneratedFormAdditionLowerBound (V := V) (κ := κ) := by
  classical
  intro targets hnonzero hdistinct initial values count trace hinitial hcomplete
  have hc := generated_form_count_bound targets hnonzero hdistinct initial values count trace
  have he : seenFormIndices targets values = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomplete i⟩
  rw [he, hinitial, Finset.card_univ, Finset.card_empty, zero_add] at hc
  exact hc

omit [AddCommGroup V] [Module ℝ V] in
theorem coordinate_sum_addition_lower_bound [Fintype κ] [DecidableEq κ] :
    Statements.CoordinateSumAdditionLowerBound (κ := κ) := by
  classical
  intro values count trace hcomplete
  have hnonzero (i : κ) : coordinatePairForm (false, i) ≠ 0 := coordinate_pair_form_nonzero _
  have hdistinct (i j : κ) (hij : i ≠ j) :
      ¬formMultiple (coordinatePairForm (false, i)) (coordinatePairForm (false, j)) :=
    coordinate_pair_forms_distinct _ _ (by intro he; exact hij (congrArg Prod.snd he))
  have hinitial : seenFormIndices (fun i : κ => coordinatePairForm (false, i)) coordinateInputForms = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hw := (Finset.mem_filter.mp hi).2
    have hfull : (false, i) ∈ seenFormIndices (coordinatePairForm (κ := κ)) coordinateInputForms :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    rw [coordinate_pair_forms_initially_absent] at hfull
    simp at hfull
  exact generated_form_addition_lower_bound _ hnonzero hdistinct _ values count trace hinitial hcomplete

omit [AddCommGroup V] [Module ℝ V] in
theorem coordinate_pair_addition_lower_bound [Fintype κ] [DecidableEq κ] :
    Statements.CoordinatePairAdditionLowerBound (κ := κ) := by
  intro values count trace hcomplete
  have h := generated_form_addition_lower_bound (coordinatePairForm (κ := κ))
    coordinate_pair_form_nonzero coordinate_pair_forms_distinct _ values count trace
    coordinate_pair_forms_initially_absent hcomplete
  simpa only [Fintype.card_prod, Fintype.card_bool] using h

end MachineProofs.Arithmetic.Proofs

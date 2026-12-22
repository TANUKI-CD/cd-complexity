module

public import specs.Arithmetic.CoordinateForms
public import proofs.Arithmetic.NewForms
public import Mathlib.Tactic.Linarith

/-! Proofs of the source coordinate-form independence in
`specs/Arithmetic/CoordinateForms.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v
variable {κ : Type v}

theorem coordinate_pair_form_nonzero [DecidableEq κ] : Statements.CoordinatePairFormNonzero (κ := κ) := by
  rintro ⟨s, i⟩ hi
  have h := congrArg (fun f : (Bool × κ → ℝ) →ₗ[ℝ] ℝ => f (Pi.single (false, i) 1)) hi
  cases s <;> norm_num [coordinatePairForm] at h

theorem coordinate_pair_forms_distinct [DecidableEq κ] : Statements.CoordinatePairFormsDistinct (κ := κ) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ hij ⟨a, ha⟩
  by_cases hidx : i = j
  · subst j
    have hsign : s ≠ t := by intro he; subst t; exact hij rfl
    have h0 := congrArg (fun f : (Bool × κ → ℝ) →ₗ[ℝ] ℝ => f (Pi.single (false, i) 1)) ha
    have ha1 : a = 1 := by
      cases s <;> cases t <;> simpa [coordinatePairForm] using h0.symm
    have h1 := congrArg (fun f : (Bool × κ → ℝ) →ₗ[ℝ] ℝ => f (Pi.single (true, i) 1)) ha
    cases s <;> cases t
    all_goals first | exact hsign rfl | norm_num [coordinatePairForm, ha1] at h1
  · have h0 := congrArg (fun f : (Bool × κ → ℝ) →ₗ[ℝ] ℝ => f (Pi.single (false, i) 1)) ha
    cases s <;> cases t <;> norm_num [coordinatePairForm, hidx, Ne.symm hidx] at h0

theorem coordinate_pair_form_not_input [DecidableEq κ] : Statements.CoordinatePairFormNotInput (κ := κ) := by
  rintro ⟨s, i⟩ port ⟨a, ha⟩
  by_cases hp : port = (false, i)
  · subst port
    have h := congrArg (fun f : (Bool × κ → ℝ) →ₗ[ℝ] ℝ => f (Pi.single (true, i) 1)) ha
    cases s <;> norm_num [coordinatePairForm] at h
  · have h := congrArg (fun f : (Bool × κ → ℝ) →ₗ[ℝ] ℝ => f (Pi.single (false, i) 1)) ha
    cases s <;> norm_num [coordinatePairForm, hp] at h

theorem coordinate_pair_forms_initially_absent [Fintype κ] [DecidableEq κ] :
    Statements.CoordinatePairFormsInitiallyAbsent (κ := κ) := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  change i ∈ Finset.univ.filter (fun j => ∃ value ∈ coordinateInputForms, formMultiple (coordinatePairForm j) value) at hi
  obtain ⟨value, hv, hm⟩ := (Finset.mem_filter.mp hi).2
  rcases List.mem_cons.mp hv with he | hv
  · subst value
    obtain ⟨a, ha⟩ := hm
    exact coordinate_pair_form_nonzero i (by simpa only [smul_zero] using ha)
  · obtain ⟨port, _, rfl⟩ := List.mem_map.mp hv
    exact coordinate_pair_form_not_input i port hm

end MachineProofs.Arithmetic.Proofs

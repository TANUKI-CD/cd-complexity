module

public import specs.Arithmetic.NewForms

/-! Proofs of the source new-form counting primitives in
`specs/Arithmetic/NewForms.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v
variable {V : Type u} [AddCommGroup V] [Module ℝ V] {κ : Type v}

theorem form_multiple_nonzero_scale : Statements.FormMultipleNonzeroScale (V := V) := by
  intro a ha target value
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨a⁻¹ * b, ?_⟩
    have h := congrArg (fun z : V => a⁻¹ • z) hb
    simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h
  · rintro ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    rw [hb, smul_smul]

theorem seen_form_append [Fintype κ] : Statements.SeenFormAppend (V := V) (κ := κ) := by
  classical
  intro targets values value
  ext i
  simp [seenFormIndices, or_and_right, exists_or]

theorem seen_form_append_card [Fintype κ] : Statements.SeenFormAppendCard (V := V) (κ := κ) := by
  classical
  intro targets hnonzero hdistinct values value
  have hc : (Finset.univ.filter (fun i => formMultiple (targets i) value)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hj).2
    have hbn : b ≠ 0 := by
      intro he
      exact hnonzero j (by rw [hb, he, zero_smul])
    apply hdistinct i j hij
    refine ⟨a / b, ?_⟩
    rw [ha, hb, smul_smul, div_mul_cancel₀ a hbn]
  rw [seen_form_append]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hc _)

theorem seen_form_scale [Fintype κ] : Statements.SeenFormScale (V := V) (κ := κ) := by
  classical
  intro targets values a value
  rw [seen_form_append, seen_form_append]
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact Finset.mem_union_left _ hi
  · obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hi).2
    apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b * a, by simpa only [smul_smul] using hb⟩

theorem seen_form_zero [Fintype κ] : Statements.SeenFormZero (V := V) (κ := κ) := by
  classical
  intro targets hnonzero values
  have he : Finset.univ.filter (fun i => formMultiple (targets i) (0 : V)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
    exact hnonzero i (by simpa only [smul_zero] using ha)
  rw [seen_form_append, he, Finset.union_empty]

theorem seen_form_copy [Fintype κ] : Statements.SeenFormCopy (V := V) (κ := κ) := by
  classical
  intro targets values value hv
  rw [seen_form_append]
  apply Finset.union_eq_left.mpr
  intro i hi
  have hm := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, value, hv, hm⟩

end MachineProofs.Arithmetic.Proofs

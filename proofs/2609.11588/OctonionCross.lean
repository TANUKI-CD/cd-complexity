module

public import specs.«2609.11588».OctonionCross
public import proofs.«2609.11588».OctonionInput
public import proofs.«2609.11588».OctonionRank

/-! Proofs of the actual real cross stages specified in
`specs/2609.11588/OctonionCross.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs

theorem octonion_cross_fusion : Statements.OctonionCrossFusion := by
  intro x y k
  fin_cases k <;> constructor <;> simp [cross3, Complex.mul_re, Complex.mul_im] <;> ring

theorem octonion_cross_prepared_reads : Statements.OctonionCrossPreparedReads := by
  intro input side j mode k
  fin_cases j <;> fin_cases mode <;> fin_cases k <;> rfl

theorem octonion_cross_row_models : Statements.OctonionCrossRowModels := by
  intro input
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, mode, e⟩
    rfl
  · rintro ⟨j, mode, k⟩
    fin_cases k <;> rfl
  · intro i
    rfl
  · intro i
    rfl
  · intro i
    rfl

theorem octonion_cross_frozen : Statements.OctonionCrossFrozen := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i r hr j _
    simp only [octonionCrossProductRows, InputOperation.reads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp
  · intro i r hr j _
    simp only [octonionCrossDifferenceRows, InputOperation.reads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp
  · intro i r hr j _
    simp only [octonionCrossRealRows, InputOperation.reads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [octonionRealCrossRead]
  · intro i r hr j _
    simp only [octonionCrossTemporaryRows, InputOperation.reads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [octonionRealCrossRead]
  · intro i r hr j _
    simp only [octonionCrossImaginaryRows, InputOperation.reads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [octonionRealCrossRead]

theorem octonion_cross_schedule_correct : Statements.OctonionCrossScheduleCorrect := by
  intro input state hin r
  let m := Sum.elim input (octonionCrossModel input)
  let s1 := Schedule.execute Fin.elim0 octonionCrossProductCode state
  let s2 := Schedule.execute Fin.elim0 octonionCrossDifferenceCode s1
  let s3 := Schedule.execute Fin.elim0 octonionCrossRealCode s2
  let s4 := Schedule.execute Fin.elim0 octonionCrossTemporaryCode s3
  let s5 := Schedule.execute Fin.elim0 octonionCrossImaginaryCode s4
  have hrows := octonion_cross_row_models input
  have hf := octonion_cross_frozen
  have hp (k : Fin 4 × (Fin 3 × Fin 6)) : s1 (.inr (.inl k)) = m (.inr (.inl k)) := by
    apply read_array_model_execution (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList Sum.inl
      octonionCrossProductRows Sum.inl_injective hf.1 m state hrows.1
    · intro k a ha
      simp only [octonionCrossProductRows, InputOperation.reads, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hin _
    · simp
  have hd (k : Fin 4 × (Fin 3 × Fin 3)) : s2 (.inr (.inr (.inl k))) = m (.inr (.inr (.inl k))) := by
    apply read_array_model_execution (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList (fun k => .inr (.inl k))
      octonionCrossDifferenceRows (Sum.inr_injective.comp Sum.inl_injective) hf.2.1 m s1 hrows.2.1
    · intro k a ha
      simp only [octonionCrossDifferenceRows, InputOperation.reads, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hp _
    · simp
  have hreal (i : Fin 10) : s3 (.inr (.inr (.inr (.inl (i, false))))) = m (.inr (.inr (.inr (.inl (i, false))))) := by
    apply read_array_model_execution (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
      (fun k => .inr (.inr (.inl (k, false)))) octonionCrossRealRows
      (by intro i j h; simpa using h) hf.2.2.1 m s2 hrows.2.2.1
    · intro k a ha
      simp only [octonionCrossRealRows, InputOperation.reads, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hd _
    · simp
  have hd3 (k : Fin 4 × (Fin 3 × Fin 3)) : s3 (.inr (.inr (.inl k))) = m (.inr (.inr (.inl k))) := by
    exact (read_array_outside (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
      (fun i => .inr (.inr (.inl (i, false)))) octonionCrossRealRows s2 (.inr (.inr (.inl k)))
      (by intros; simp)).trans (hd k)
  have htmp (i : Fin 10) : s4 (.inr (.inr (.inr (.inr i)))) = m (.inr (.inr (.inr (.inr i)))) := by
    apply read_array_model_execution (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
      (fun k => .inr (.inr (.inr k))) octonionCrossTemporaryRows
      (Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inr_injective)) hf.2.2.2.1 m s3 hrows.2.2.2.1
    · intro k a ha
      simp only [octonionCrossTemporaryRows, InputOperation.reads, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hd3 _
    · simp
  have hd4 (k : Fin 4 × (Fin 3 × Fin 3)) : s4 (.inr (.inr (.inl k))) = m (.inr (.inr (.inl k))) := by
    exact (read_array_outside (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
      (fun i => .inr (.inr (.inr i))) octonionCrossTemporaryRows s3 (.inr (.inr (.inl k)))
      (by intros; simp)).trans (hd3 k)
  have himag (i : Fin 10) : s5 (.inr (.inr (.inr (.inl (i, true))))) = m (.inr (.inr (.inr (.inl (i, true))))) := by
    apply read_array_model_execution (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
      (fun k => .inr (.inr (.inl (k, true)))) octonionCrossImaginaryRows
      (by intro i j h; simpa using h) hf.2.2.2.2 m s4 hrows.2.2.2.2
    · intro k a ha
      simp only [octonionCrossImaginaryRows, InputOperation.reads, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact htmp _
      · exact hd4 _
    · simp
  simp only [octonionCrossCode, execute_append]
  change s5 (.inr r) = m (.inr r)
  rcases r with k | (k | (⟨i, part⟩ | i))
  · have h5 : s5 (.inr (.inl k)) = s4 (.inr (.inl k)) :=
      read_array_outside (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
        (fun i : Fin 10 => (.inr (.inr (.inl (i, true))) : OctonionCrossRegisters))
        octonionCrossImaginaryRows s4 (.inr (.inl k)) (by intros; simp)
    have h4 : s4 (.inr (.inl k)) = s3 (.inr (.inl k)) :=
      read_array_outside (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
        (fun i : Fin 10 => (.inr (.inr (.inr i)) : OctonionCrossRegisters))
        octonionCrossTemporaryRows s3 (.inr (.inl k)) (by intros; simp)
    have h3 : s3 (.inr (.inl k)) = s2 (.inr (.inl k)) :=
      read_array_outside (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
        (fun i : Fin 10 => (.inr (.inr (.inl (i, false))) : OctonionCrossRegisters))
        octonionCrossRealRows s2 (.inr (.inl k)) (by intros; simp)
    have h2 : s2 (.inr (.inl k)) = s1 (.inr (.inl k)) :=
      read_array_outside (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
        (fun i : Fin 4 × (Fin 3 × Fin 3) => (.inr (.inl i) : OctonionCrossRegisters))
        octonionCrossDifferenceRows s1 (.inr (.inl k)) (by intros; simp)
    exact h5.trans (h4.trans (h3.trans (h2.trans (hp k))))
  · exact (read_array_outside (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
      (fun i => .inr (.inr (.inl (i, true)))) octonionCrossImaginaryRows s4 _ (by intros; simp)).trans (hd4 k)
  · cases part
    · have h4 := read_array_outside (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
        (fun k => .inr (.inr (.inr k))) octonionCrossTemporaryRows s3
        (.inr (.inr (.inr (.inl (i, false))))) (by intros; simp)
      exact (read_array_outside (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
        (fun k => .inr (.inr (.inl (k, true)))) octonionCrossImaginaryRows s4 _
        (by intros; simp)).trans (h4.trans (hreal i))
    · exact himag i
  · exact (read_array_outside (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
      (fun k => .inr (.inr (.inl (k, true)))) octonionCrossImaginaryRows s4 _ (by intros; simp)).trans (htmp i)

theorem octonion_cross_schedule_counts : Statements.OctonionCrossScheduleCounts := by
  have hp : octonionCrossProductCode.variableProducts = 72 ∧ octonionCrossProductCode.additions = 0 ∧
      octonionCrossProductCode.fineFixedScalarProducts (Fin.elim0 : Fin 0 → ℝ) = 0 := by
    have h := read_array_counts (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
      (Sum.inl : Fin 4 × (Fin 3 × Fin 6) → OctonionCrossRegisters) octonionCrossProductRows
    refine ⟨h.1.trans ?_, h.2.1.trans ?_, h.2.2.trans ?_⟩ <;>
      simp [octonionCrossProductRows, InputOperation.variableProducts, InputOperation.additions,
        InputOperation.fineFixedScalarProducts]
  have hd : octonionCrossDifferenceCode.variableProducts = 0 ∧ octonionCrossDifferenceCode.additions = 36 ∧
      octonionCrossDifferenceCode.fineFixedScalarProducts (Fin.elim0 : Fin 0 → ℝ) = 0 := by
    have h := read_array_counts (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
      (fun k => (.inr (.inl k) : OctonionCrossRegisters)) octonionCrossDifferenceRows
    refine ⟨h.1.trans ?_, h.2.1.trans ?_, h.2.2.trans ?_⟩ <;>
      simp [octonionCrossDifferenceRows, InputOperation.variableProducts, InputOperation.additions,
        InputOperation.fineFixedScalarProducts]
  have hr : octonionCrossRealCode.variableProducts = 0 ∧ octonionCrossRealCode.additions = 10 ∧
      octonionCrossRealCode.fineFixedScalarProducts (Fin.elim0 : Fin 0 → ℝ) = 0 := by
    have h := read_array_counts (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
      (fun k => (.inr (.inr (.inl (k, false))) : OctonionCrossRegisters)) octonionCrossRealRows
    refine ⟨h.1.trans ?_, h.2.1.trans ?_, h.2.2.trans ?_⟩ <;>
      simp [octonionCrossRealRows, InputOperation.variableProducts, InputOperation.additions,
        InputOperation.fineFixedScalarProducts]
  have ht : octonionCrossTemporaryCode.variableProducts = 0 ∧ octonionCrossTemporaryCode.additions = 10 ∧
      octonionCrossTemporaryCode.fineFixedScalarProducts (Fin.elim0 : Fin 0 → ℝ) = 0 := by
    have h := read_array_counts (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
      (fun k => (.inr (.inr (.inr k)) : OctonionCrossRegisters)) octonionCrossTemporaryRows
    refine ⟨h.1.trans ?_, h.2.1.trans ?_, h.2.2.trans ?_⟩ <;>
      simp [octonionCrossTemporaryRows, InputOperation.variableProducts, InputOperation.additions,
        InputOperation.fineFixedScalarProducts]
  have hi : octonionCrossImaginaryCode.variableProducts = 0 ∧ octonionCrossImaginaryCode.additions = 10 ∧
      octonionCrossImaginaryCode.fineFixedScalarProducts (Fin.elim0 : Fin 0 → ℝ) = 0 := by
    have h := read_array_counts (Fin.elim0 : Fin 0 → ℝ) Finset.univ.toList
      (fun k => (.inr (.inr (.inl (k, true))) : OctonionCrossRegisters)) octonionCrossImaginaryRows
    refine ⟨h.1.trans ?_, h.2.1.trans ?_, h.2.2.trans ?_⟩ <;>
      simp [octonionCrossImaginaryRows, InputOperation.variableProducts, InputOperation.additions,
        InputOperation.fineFixedScalarProducts]
  have hm : octonionCrossCode.variableProducts = 72 := by
    simp only [octonionCrossCode, (fun a b => (schedule_append_counts a b).2),
      hp.1, hd.1, hr.1, ht.1, hi.1, Nat.add_zero]
  have ha : octonionCrossCode.additions = 66 := by
    simp only [octonionCrossCode, (fun a b => (schedule_linear_counts_append a b).1),
      hp.2.1, hd.2.1, hr.2.1, ht.2.1, hi.2.1]
  have he : octonionCrossCode.fineFixedScalarProducts (Fin.elim0 : Fin 0 → ℝ) = 0 := by
    simp only [octonionCrossCode, (fun a b => (fine_schedule_append (Fin.elim0 : Fin 0 → ℝ) a b).2),
      hp.2.2, hd.2.2, hr.2.2, ht.2.2, hi.2.2, Nat.add_zero]
  refine ⟨hm, ha, he, ?_⟩
  rw [fine_schedule_cost_parts, hm, ha, he]

theorem octonion_cross_program_correct : Statements.OctonionCrossProgramCorrect := by
  intro input
  funext o
  have h := assemble_program_correct (Fintype.equivFin OctonionCrossRegisters) (Equiv.refl (Fin 0))
    (Fin.elim0 : Fin 0 → ℝ) octonionCrossCode octonionCrossOutputs input
  rw [show octonionCrossProgram.run input = _ from h]
  rcases o with ⟨j, mode⟩ | ⟨i, part⟩ <;>
    exact octonion_cross_schedule_correct input _ (fun _ => rfl) _

theorem octonion_cross_source_correct : Statements.OctonionCrossSourceCorrect := by
  intro input i part
  have h := congrFun (octonion_cross_program_correct (octonionPreparedValue input)) (.inr (i, part))
  change octonionCrossProgram.run (octonionPreparedValue input) (.inr (i, part)) =
    octonionKeptValue (octonionPreparedValue input) i part at h
  rw [h]
  let j := (octonionKeptKey i).1
  let k := (octonionKeptKey i).2
  have h0 (side : Bool) : octonionCrossVector (octonionPreparedValue input) side j 0 =
      fun k => (octonionLeafMap Complex.I j (octonionOperand input side) k).re := by
    funext k
    exact octonion_cross_prepared_reads input side j 0 k
  have h1 (side : Bool) : octonionCrossVector (octonionPreparedValue input) side j 1 =
      fun k => (octonionLeafMap Complex.I j (octonionOperand input side) k).im := by
    funext k
    exact octonion_cross_prepared_reads input side j 1 k
  have h2 (side : Bool) : octonionCrossVector (octonionPreparedValue input) side j 2 =
      fun k => (octonionLeafMap Complex.I j (octonionOperand input side) k).re +
        (octonionLeafMap Complex.I j (octonionOperand input side) k).im := by
    funext k
    exact octonion_cross_prepared_reads input side j 2 k
  have hf := octonion_cross_fusion (octonionLeafMap Complex.I j (octonionOperand input false))
    (octonionLeafMap Complex.I j (octonionOperand input true)) k
  cases part
  · change octonionRealCrossValue (octonionPreparedValue input) j 0 k -
      octonionRealCrossValue (octonionPreparedValue input) j 1 k = _
    simpa [octonionRealCrossValue, h0, h1, octonionComponent] using hf.1.symm
  · change octonionRealCrossValue (octonionPreparedValue input) j 2 k -
      octonionRealCrossValue (octonionPreparedValue input) j 0 k -
      octonionRealCrossValue (octonionPreparedValue input) j 1 k = _
    simpa [octonionRealCrossValue, h0, h1, h2, octonionComponent] using hf.2.symm

theorem octonion_cross_program_counts : Statements.OctonionCrossProgramCounts := by
  have hs := octonion_cross_schedule_counts
  have hc := assemble_program_counts (Fintype.equivFin OctonionCrossRegisters) (Equiv.refl (Fin 0))
    (Fin.elim0 : Fin 0 → ℝ) octonionCrossCode octonionCrossOutputs
  have hl := assemble_program_linear_counts (Fintype.equivFin OctonionCrossRegisters) (Equiv.refl (Fin 0))
    (Fin.elim0 : Fin 0 → ℝ) octonionCrossCode octonionCrossOutputs
  have hf := fine_assemble_program_counts (Fintype.equivFin OctonionCrossRegisters) (Equiv.refl (Fin 0))
    (Fin.elim0 : Fin 0 → ℝ) octonionCrossCode octonionCrossOutputs
  refine ⟨hc.2.1.trans hs.1, hl.1.trans hs.2.1, hf.2.trans hs.2.2.1, hf.1.trans hs.2.2.2, ?_⟩
  calc
    octonionCrossProgram.auxiliaryStorage = 0 + Fintype.card OctonionCrossRegisters := hc.2.2
    _ = 138 := by simp only [OctonionCrossRegisters, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]

end MachineProofs.CayleyDickson.Proofs

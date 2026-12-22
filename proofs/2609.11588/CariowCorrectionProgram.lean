module

public import specs.«2609.11588».CariowCorrectionProgram
public import proofs.«2609.11588».CariowCorrections
public import proofs.Arithmetic.CopySums

/-! Proofs of the actual sparse correction program in
`specs/2609.11588/CariowCorrectionProgram.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs LoopAlgebras
universe u
variable {R : Type u} [CommRing R]

omit [CommRing R] in
theorem cariow_correction_keys_length : Statements.CariowCorrectionKeysLength := by
  intro n k
  simp [cariowCorrectionKeys]

theorem cariow_correction_program_correct : Statements.CariowCorrectionProgramCorrect (R := R) := by
  intro n input
  have hp := product_program_correct (copySumProgram (R := R) (cariowCorrectionKeys n))
    (fun t => t.2.val) (fun t => xorIndex t.2.val t.1)
  apply (hp.1 input).trans
  have hs := copy_sum_program_correct (R := R) (cariowCorrectionKeys n)
  apply (hs _).trans
  funext k
  simp only [cariowCorrectionKeys, List.map_map, Finset.sum_map_toList, Function.comp_apply]
  exact Finset.sum_coe_sort (f := fun i : Index n => input (false, i) * input (true, xorIndex i k))
    (s := cariowCorrectionSet n k)

omit [CommRing R] in
theorem cariow_active_counts : Statements.CariowActiveCounts := by
  constructor
  · have he : Finset.univ.filter (fun k : Index 1 => (cariowCorrectionSet 1 k).Nonempty) = {indexZero 1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, cariow_corrections_small.2]
    change (Finset.univ.filter (fun k : Index 1 => (cariowCorrectionSet 1 k).Nonempty)).card = 1
    rw [he]
    rfl
  · intro n hn
    simp [cariowActiveCount, cariow_corrections_nonempty n hn, Index]

omit [CommRing R] in
theorem cariow_sum_addition_count : Statements.CariowSumAdditionCount := by
  intro n
  have ht : Fintype.card (CariowCorrectionTerm n) = ∑ k : Index n, (cariowCorrectionSet n k).card := by
    simp [CariowCorrectionTerm]
  have ha : (∑ k : Index n, if (cariowCorrectionSet n k).Nonempty then 1 else 0) = cariowActiveCount n := by
    simp [cariowActiveCount]
  have hp (k : Index n) : (cariowCorrectionSet n k).card - 1 +
      (if (cariowCorrectionSet n k).Nonempty then 1 else 0) = (cariowCorrectionSet n k).card := by
    by_cases hk : (cariowCorrectionSet n k).Nonempty
    · have h := Finset.card_pos.mpr hk
      simp only [hk, ite_true]
      omega
    · have he : cariowCorrectionSet n k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hk
      simp [he]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Index n))) rfl (fun k _ => hp k)
  rw [Finset.sum_add_distrib, ha, ← ht] at hs
  exact hs

theorem cariow_correction_program_counts : Statements.CariowCorrectionProgramCounts (R := R) := by
  intro n
  have hs := copy_sum_program_counts (R := R) (cariowCorrectionKeys n)
  have hp := product_program_correct (copySumProgram (R := R) (cariowCorrectionKeys n))
    (fun t => t.2.val) (fun t => xorIndex t.2.val t.1)
  have hl := product_program_linear_counts (copySumProgram (R := R) (cariowCorrectionKeys n))
    (fun t => t.2.val) (fun t => xorIndex t.2.val t.1)
  have hf := product_program_fine_counts (copySumProgram (R := R) (cariowCorrectionKeys n))
    (fun t => t.2.val) (fun t => xorIndex t.2.val t.1)
  have hm : (cariowCorrectionProgram (R := R) n).variableProducts = Fintype.card (CariowCorrectionTerm n) :=
    hp.2.2.2.1.trans (by rw [hs.1, Nat.add_zero])
  have ha : (cariowCorrectionProgram (R := R) n).additions =
      ∑ k : Index n, ((cariowCorrectionSet n k).card - 1) := by
    exact hl.1.trans (hs.2.1.trans (by simp only [cariow_correction_keys_length]))
  have he : (cariowCorrectionProgram (R := R) n).fineFixedScalarProducts = 0 := hf.1.trans hs.2.2.1
  have hsum := cariow_sum_addition_count n
  have ht := (fine_program_counts (cariowCorrectionProgram (R := R) n)).1
  refine ⟨hm, by omega, he, by omega, ?_⟩
  calc
    (cariowCorrectionProgram (R := R) n).auxiliaryStorage =
        (copySumProgram (R := R) (cariowCorrectionKeys n)).auxiliaryStorage +
          Fintype.card (CariowCorrectionTerm n) + Fintype.card (Index n) + 1 := hp.2.2.2.2
    _ = _ := by rw [hs.2.2.2.2]; simp [Index]; ring

theorem cariow_correction_program_separated : Statements.CariowCorrectionProgramSeparated (R := R) := by
  intro n
  exact (product_program_correct (copySumProgram (R := R) (cariowCorrectionKeys n))
    (fun t => t.2.val) (fun t => xorIndex t.2.val t.1)).2.1 (copy_sum_program_counts _).1

end MachineProofs.CayleyDickson.Proofs

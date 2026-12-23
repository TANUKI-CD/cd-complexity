module

public import OctonionRank.Sharpness.Family
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Specialization of the conic, adapted from the certificate project's
FamilySpecialization.lean. The excluded parameters are 0, 1, -1, ι and -ι. -/

namespace OctonionRank.Sharpness

variable {F : Type*} [Field F]

theorem of_parameter (ι u : F) (h₂ : (2:F) ≠ 0) (hi : ι^2 = -1)
    (hu : u ≠ 0) (hm : u^2 - 1 ≠ 0) (hp : u^2 + 1 ≠ 0) :
    tensorRank (zornTensor : Tensor 8 8 8 F) ≤ 20 := by
  refine rank_le_of_conic ι ((u^2-1)/(2*u)) ((u^2+1)/(2*u)) h₂ hi
    (div_ne_zero hm (mul_ne_zero h₂ hu)) (div_ne_zero hp (mul_ne_zero h₂ hu)) ?_
  field_simp [h₂, hu]
  ring

def excluded (ι : F) : Fin 5 → F := ![0, 1, -1, ι, -ι]

theorem of_avoids (ι u : F) (h₂ : (2:F) ≠ 0) (hi : ι^2 = -1)
    (ha : ∀ t, u ≠ excluded ι t) :
    tensorRank (zornTensor : Tensor 8 8 8 F) ≤ 20 := by
  refine of_parameter ι u h₂ hi (ha 0) ?_ ?_
  · intro hz
    have hs : u^2 = (1:F)^2 := by linear_combination hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · exact ha 1 h
    · exact ha 2 h
  · intro hz
    have hs : u^2 = ι^2 := by linear_combination hz - hi
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · exact ha 3 h
    · exact ha 4 h

theorem infinite_le [Infinite F] (ι : F) (h₂ : (2:F) ≠ 0) (hi : ι^2 = -1) :
    tensorRank (zornTensor : Tensor 8 8 8 F) ≤ 20 := by
  classical
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (Finset.univ.image (excluded ι))
  apply of_avoids ι u h₂ hi
  exact fun t h => hu (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, h.symm⟩)

theorem finite_le [Fintype F] (ι : F) (h₂ : (2:F) ≠ 0) (hi : ι^2 = -1)
    (hc : 5 < Fintype.card F) :
    tensorRank (zornTensor : Tensor 8 8 8 F) ≤ 20 := by
  classical
  let bad := Finset.univ.image (excluded ι)
  have hb : bad.card ≤ 5 := by
    simpa using Finset.card_image_le (s := Finset.univ) (f := excluded ι)
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show bad.card < (Finset.univ : Finset F).card by simpa using hb.trans_lt hc)
  apply of_avoids ι u h₂ hi
  exact fun t h => hu (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, h.symm⟩)

end OctonionRank.Sharpness

module

public import proofs.Octonions.RankBridge
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OctonionRank.Sharpness.DyadicTable
public import OctonionRank.Sharpness.Family
import OctonionRank.Sharpness.Dyadic
import OctonionRank.Sharpness.Parameter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The split octonion multiplication admits a twenty-term family on the conic
`b² = h² + 1` and a twenty-one-term dyadic decomposition. The archived identities
use the coefficient data `D20_Qi_family.json` and `D21_Zhalf.json`. -/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Octonions.Proofs

open Arithmetic
open scoped BigOperators

universe u

variable {R : Type u} [CommRing R] {F : Type u} [Field F]

private theorem dyadic_identity_in_ring (i j k : Fin 8) :
    (∑ t : Fin 21, (OctonionRank.Sharpness.dyadicA t i : R) *
        (OctonionRank.Sharpness.dyadicB t j : R) * (OctonionRank.Sharpness.dyadicC t k : R)) =
      8 * OctonionRank.zornTensor i j k := by
  have h := congrArg (Int.castRingHom R) (OctonionRank.Sharpness.dyadic_integer_identity i j k)
  simp only [map_sum, map_mul, map_ofNat, OctonionRank.map_zornTensor (Int.castRingHom R)] at h
  simpa only [Int.coe_castRingHom] using h

/-- The dyadic coefficients give an exact twenty-one-term decomposition when two is invertible. -/
def dyadicCoefficientDecomposition (half : R) (hhalf : half * 2 = 1) :
    OctonionRank.Decomposition (OctonionRank.zornTensor : OctonionRank.Tensor 8 8 8 R) 21 where
  a t i := half ^ 2 * (OctonionRank.Sharpness.dyadicA t i : R)
  b t j := OctonionRank.Sharpness.dyadicB t j
  c t k := half * (OctonionRank.Sharpness.dyadicC t k : R)
  coefficients i j k := by
    have hscale : half ^ 3 * (8 : R) = 1 := by
      calc
        _ = (half * 2) ^ 3 := by ring
        _ = 1 := by rw [hhalf, one_pow]
    calc
      _ = (half ^ 3 * 8) * OctonionRank.zornTensor i j k := by rw [hscale, one_mul]
      _ = half ^ 3 * (∑ t : Fin 21, (OctonionRank.Sharpness.dyadicA t i : R) *
          (OctonionRank.Sharpness.dyadicB t j : R) * (OctonionRank.Sharpness.dyadicC t k : R)) := by
        rw [dyadic_identity_in_ring, mul_assoc]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring

/-- The four order-four orbits and the four additional terms give the conic decomposition. -/
def familyCoefficientDecomposition (ι h b : F) (h₂ : (2 : F) ≠ 0)
    (hι : ι ^ 2 = -1) (hh : h ≠ 0) (hb : b ≠ 0) (hconic : b ^ 2 = h ^ 2 + 1) :
    OctonionRank.Decomposition (OctonionRank.zornTensor : OctonionRank.Tensor 8 8 8 F) 20 := by
  let e : OctonionRank.Sharpness.Index ≃ Fin 20 :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin 4))).trans finSumFinEquiv
  let scale : F := 4 * OctonionRank.Sharpness.scalar h b
  have hscale : scale ≠ 0 := by
    have h₄ : (4 : F) = 2 ^ 2 := by norm_num
    have h₂₅₆ : (256 : F) = 2 ^ 8 := by norm_num
    dsimp only [scale, OctonionRank.Sharpness.scalar]
    rw [h₄, h₂₅₆]
    exact mul_ne_zero (pow_ne_zero _ h₂) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₂) hh) (pow_ne_zero _ hb))
  refine ⟨fun t => OctonionRank.Sharpness.vecA ι h b (e.symm t),
    fun t => OctonionRank.Sharpness.vecB ι h b (e.symm t),
    fun t k => OctonionRank.Sharpness.vecC ι h b (e.symm t) k / scale, ?_⟩
  intro i j k
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply, ← mul_div_assoc, ← Finset.sum_div,
    OctonionRank.Sharpness.family_identity ι h b hι hconic]
  change OctonionRank.zornTensor i j k = (scale * OctonionRank.zornTensor i j k) / scale
  rw [mul_comm scale, mul_div_cancel_right₀ _ hscale]

private theorem split_has_bilinear_rank_of_coefficients {r : ℕ}
    (d : OctonionRank.Decomposition (OctonionRank.zornTensor : OctonionRank.Tensor 8 8 8 R) r) :
    HasBilinearRankAtMost (R := R) (splitMultiply (R := R)) r := by
  have h (i j k : Fin 8) : splitMultiplyBilinear (R := R) (Pi.single i 1) (Pi.single j 1) k =
      ∑ t, d.a t i * d.b t j * d.c t k := by
    rw [splitMultiply_bilinear, splitMultiply_eq_zorn]
    exact d.coefficients i j k
  simpa only [splitMultiply_bilinear] using
    has_bilinear_rank_at_most_of_coefficients splitMultiplyBilinear d.a d.b d.c h

/-- The dyadic witness gives a bilinear formula over any ring with a half of one. -/
theorem split_has_bilinear_rank_at_most_twenty_one_of_half (half : R) (hhalf : half * 2 = 1) :
    HasBilinearRankAtMost (R := R) (splitMultiply (R := R)) 21 :=
  split_has_bilinear_rank_of_coefficients (dyadicCoefficientDecomposition half hhalf)

/-- The dyadic witness computes the split product over a field of characteristic other than two. -/
theorem split_has_bilinear_rank_at_most_twenty_one (h₂ : (2 : F) ≠ 0) :
    HasBilinearRankAtMost (R := F) (splitMultiply (R := F)) 21 :=
  split_has_bilinear_rank_at_most_twenty_one_of_half (2 : F)⁻¹ (inv_mul_cancel₀ h₂)

/-- The conic witness computes the split product when its normalization is invertible. -/
theorem split_has_bilinear_rank_at_most_twenty (ι h b : F) (h₂ : (2 : F) ≠ 0)
    (hι : ι ^ 2 = -1) (hh : h ≠ 0) (hb : b ≠ 0) (hconic : b ^ 2 = h ^ 2 + 1) :
    HasBilinearRankAtMost (R := F) (splitMultiply (R := F)) 20 :=
  split_has_bilinear_rank_of_coefficients (familyCoefficientDecomposition ι h b h₂ hι hh hb hconic)

/-- The admissible parameter `u` gives conic coordinates `(u² - 1) / (2u)` and `(u² + 1) / (2u)`. -/
theorem split_has_bilinear_rank_at_most_twenty_of_parameter (ι u : F) (h₂ : (2 : F) ≠ 0)
    (hι : ι ^ 2 = -1) (hu : u ≠ 0) (hm : u ^ 2 - 1 ≠ 0) (hp : u ^ 2 + 1 ≠ 0) :
    HasBilinearRankAtMost (R := F) (splitMultiply (R := F)) 20 := by
  refine split_has_bilinear_rank_at_most_twenty ι ((u ^ 2 - 1) / (2 * u)) ((u ^ 2 + 1) / (2 * u)) h₂ hι
    (div_ne_zero hm (mul_ne_zero h₂ hu)) (div_ne_zero hp (mul_ne_zero h₂ hu)) ?_
  field_simp [h₂, hu]
  ring

private theorem admissible_of_avoids (ι u : F) (hι : ι ^ 2 = -1)
    (hu : ∀ t : Fin 5, u ≠ OctonionRank.Sharpness.excluded ι t) :
    u ≠ 0 ∧ u ^ 2 - 1 ≠ 0 ∧ u ^ 2 + 1 ≠ 0 := by
  refine ⟨hu 0, ?_, ?_⟩
  · intro hz
    have hs : u ^ 2 = (1 : F) ^ 2 := by linear_combination hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
    · exact hu 1 he
    · exact hu 2 he
  · intro hz
    have hs : u ^ 2 = ι ^ 2 := by linear_combination hz - hι
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
    · exact hu 3 he
    · exact hu 4 he

/-- An infinite field has an admissible conic parameter. -/
theorem exists_family_parameter_of_infinite [Infinite F] (ι : F) (hι : ι ^ 2 = -1) :
    ∃ u : F, u ≠ 0 ∧ u ^ 2 - 1 ≠ 0 ∧ u ^ 2 + 1 ≠ 0 := by
  classical
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (Finset.univ.image (OctonionRank.Sharpness.excluded ι))
  exact ⟨u, admissible_of_avoids ι u hι fun t he =>
    hu (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, he.symm⟩)⟩

/-- A finite field with more than five elements has an admissible conic parameter. -/
theorem exists_family_parameter_of_finite [Finite F] (ι : F) (hι : ι ^ 2 = -1)
    (hcard : 5 < Nat.card F) : ∃ u : F, u ≠ 0 ∧ u ^ 2 - 1 ≠ 0 ∧ u ^ 2 + 1 ≠ 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let bad := Finset.univ.image (OctonionRank.Sharpness.excluded ι)
  have hbad : bad.card ≤ 5 := by
    simpa [bad] using Finset.card_image_le (s := Finset.univ) (f := OctonionRank.Sharpness.excluded ι)
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show bad.card < (Finset.univ : Finset F).card by
      rw [Finset.card_univ, Fintype.card_eq_nat_card]
      exact hbad.trans_lt hcard)
  exact ⟨u, admissible_of_avoids ι u hι fun t he =>
    hu (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, he.symm⟩)⟩

/-- An infinite field of characteristic other than two containing a square root of minus one
admits the twenty-term split octonion decomposition. -/
theorem split_has_bilinear_rank_at_most_twenty_of_infinite [Infinite F] (ι : F)
    (h₂ : (2 : F) ≠ 0) (hι : ι ^ 2 = -1) : HasBilinearRankAtMost (R := F) (splitMultiply (R := F)) 20 := by
  obtain ⟨u, hu, hm, hp⟩ := exists_family_parameter_of_infinite ι hι
  exact split_has_bilinear_rank_at_most_twenty_of_parameter ι u h₂ hι hu hm hp

/-- A finite field with more than five elements containing a square root of minus one
admits the twenty-term split octonion decomposition when its characteristic is odd. -/
theorem split_has_bilinear_rank_at_most_twenty_of_finite [Finite F] (ι : F)
    (h₂ : (2 : F) ≠ 0) (hι : ι ^ 2 = -1) (hcard : 5 < Nat.card F) :
    HasBilinearRankAtMost (R := F) (splitMultiply (R := F)) 20 := by
  obtain ⟨u, hu, hm, hp⟩ := exists_family_parameter_of_finite ι hι hcard
  exact split_has_bilinear_rank_at_most_twenty_of_parameter ι u h₂ hι hu hm hp

/-- A finite field of size greater than five and congruent to one modulo four admits the family. -/
theorem split_has_bilinear_rank_at_most_twenty_of_card_mod_four [Finite F]
    (hcard : 5 < Nat.card F) (hmod : Nat.card F % 4 = 1) :
    HasBilinearRankAtMost (R := F) (splitMultiply (R := F)) 20 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hmod' : Fintype.card F % 4 = 1 := by rwa [Fintype.card_eq_nat_card]
  have hchar : ringChar F ≠ 2 := by
    intro hc
    have he := FiniteField.even_card_of_char_two (F := F) hc
    omega
  have hm : Fintype.card F % 4 ≠ 3 := by rw [hmod']; decide
  obtain ⟨ι, hι⟩ := FiniteField.isSquare_neg_one_iff.mpr hm
  exact split_has_bilinear_rank_at_most_twenty_of_finite ι (Ring.two_ne_zero hchar)
    (by simpa [pow_two] using hι.symm) hcard

/-- The split octonion product has a twenty-term decomposition over an algebraically closed
field of characteristic other than two. -/
theorem split_has_bilinear_rank_at_most_twenty_of_isAlgClosed [IsAlgClosed F] (h₂ : (2 : F) ≠ 0) :
    HasBilinearRankAtMost (R := F) (splitMultiply (R := F)) 20 := by
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : F) (n := 2) (by decide)
  exact split_has_bilinear_rank_at_most_twenty_of_infinite ι h₂ hι

end MachineProofs.Octonions.Proofs

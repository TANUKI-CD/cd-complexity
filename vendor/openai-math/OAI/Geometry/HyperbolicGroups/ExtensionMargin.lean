-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.FiniteFlatFacets
import OAI.Geometry.HyperbolicGroups.StarModelFurther
import OAI.Geometry.HyperbolicGroups.Budget

-- OAI/Geometry/HyperbolicGroups/Cost.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace SparsePattern.Pattern
variable {F R : Type*} [Fintype F] [Fintype R] [DecidableEq F]
  (P : SparsePattern.Pattern F R)

lemma cost_subset (J : Finset R) :
    (∑ r ∈ J, P.cost r) ≤ ∑ r, if P.support r ⊆ J.biUnion P.support then P.cost r else 0 := by
  classical
  calc
    _ = ∑ r ∈ J, if P.support r ⊆ J.biUnion P.support then P.cost r else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [ite_eq_left (Finset.subset_biUnion_of_mem P.support hr)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      (fun r _ _ => by split_ifs <;> simp [P.nonneg])

/-- Pinning zero or one named field leaves a full unit on any active row overlap. -/
lemma pinned_overlap_margin (supports : ∀ r, 3 ≤ (P.support r).card)
    (budget : ∀ W : Finset F, (min 2 W.card : ℕ) ≤ P.exponent W)
    {J : Finset R} (hJ : J.Nonempty) (I : Finset F) (hI : I.card ≤ 1) :
    1 ≤ ((J.biUnion P.support \ I).card : ℤ) - ∑ r ∈ J, P.cost r := by
  obtain ⟨r,hr⟩ := hJ
  have hc : 3 ≤ (J.biUnion P.support).card :=
    (supports r).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem P.support hr))
  have hb := budget (J.biUnion P.support)
  have hm : min 2 (J.biUnion P.support).card = 2 := by omega
  rw [hm] at hb
  unfold exponent at hb
  have hs := P.cost_subset J
  have hi : (J.biUnion P.support ∩ I).card ≤ I.card := Finset.card_le_card Finset.inter_subset_right
  have he := Finset.card_sdiff_add_card_inter (J.biUnion P.support) I
  omega

end SparsePattern.Pattern

namespace IncidenceTemplate
/-- Exact increases from critical to actual array-entry costs. -/
def rowSurcharge (α β δ : ℝ) : Row → ℝ
  | Sum.inl _ => α
  | Sum.inr (Sum.inl _) => β - 7 * α
  | Sum.inr (Sum.inr _) => δ

/-- Source Equation (sample:eq-costs), with the critical integer cost displayed. -/
def actualRowCost (α β δ : ℝ) (r : Row) : ℝ := rowCost r + rowSurcharge α β δ r

lemma rowSurcharge_nonneg {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (r : Row) : 0 ≤ rowSurcharge α β δ r := by
  rcases r with i | (_ | τ)
  · exact ha
  · exact sub_nonneg.mpr hb
  · exact hd

lemma rowSurcharge_sum (α β δ : ℝ) : (∑ r, rowSurcharge α β δ r) = β + 90 * δ := by
  simp [rowSurcharge, Fintype.sum_sum_type, card_twoPaths]
  ring

lemma rowSurcharge_subset {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (J : Finset Row) : (∑ r ∈ J, rowSurcharge α β δ r) ≤ β + 90 * δ := by
  rw [← rowSurcharge_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    (fun r _ _ => rowSurcharge_nonneg ha hb hd r)

lemma actualRowCost_nonneg {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (r : Row) : 0 ≤ actualRowCost α β δ r := by
  have hc : (0 : ℝ) ≤ rowCost r := by exact_mod_cast pattern.nonneg r
  exact add_nonneg hc (rowSurcharge_nonneg ha hb hd r)

lemma actual_pinned_overlap {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    {J : Finset Row} (hJ : J.Nonempty) (I : Finset Field) (hI : I.card ≤ 1) :
    1 - (β + 90 * δ) ≤ ((J.biUnion rowSupport \ I).card : ℝ) -
      ∑ r ∈ J, actualRowCost α β δ r := by
  have hc := pattern.pinned_overlap_margin rowSupport_card
    (fun W => by rw [pattern_exponent]; exact criticalExponent_lower W) hJ I hI
  have hc' : (1 : ℝ) ≤ ((J.biUnion rowSupport \ I).card : ℝ) - ∑ r ∈ J, (rowCost r : ℝ) := by
    exact_mod_cast hc
  have hs := rowSurcharge_subset ha hb hd J
  simp only [actualRowCost, Finset.sum_add_distrib]
  linarith

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Concentration.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

lemma powerProbability_mem {N : ℝ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    N ^ (-c) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact (Real.rpow_pos_of_pos (by linarith) _).le
  · simpa using Real.rpow_le_rpow_of_exponent_le hN (show -c ≤ 0 by linarith)

lemma powerProbability_pos {N : ℝ} (hN : 1 ≤ N) (c : ℝ) : 0 < N ^ (-c) :=
  Real.rpow_pos_of_pos (by linarith) _

omit [Fintype R] [DecidableEq R] in
lemma inverse_cost_product {N : ℝ} (hN : 1 ≤ N) (c : R → ℝ) (hc : ∀ r, 0 ≤ c r)
    (J : Finset R) :
    (∏ r ∈ J, ((N ^ (-c r))⁻¹ - 1)) ≤ N ^ (∑ r ∈ J, c r) := by
  have hN0 : 0 < N := by linarith
  have he (r : R) : (N ^ (-c r))⁻¹ = N ^ (c r) := by
    rw [Real.rpow_neg hN0.le, inv_inv]
  simp_rw [he]
  rw [Real.rpow_sum_of_pos hN0]
  apply Finset.prod_le_prod₀
  · intro r _
    exact sub_nonneg.mpr (Real.one_le_rpow hN (hc r))
  · intro r _
    linarith

omit [Fintype R] [DecidableEq R] in
lemma cost_term_bound {N ε : ℝ} (hN : 1 ≤ N) (c : R → ℝ) (hc : ∀ r, 0 ≤ c r)
    (support : R → Finset F) (I : Finset F) (J : Finset R)
    (gap : ε ≤ ((J.biUnion support \ I).card : ℝ) - ∑ r ∈ J, c r) :
    N ^ (Fintype.card F - (J.biUnion support ∪ I).card) *
      (∏ r ∈ J, ((N ^ (-c r))⁻¹ - 1)) ≤
        N ^ (Fintype.card F - I.card) * N ^ (-ε) := by
  have hN0 : 0 < N := by linarith
  have hi := Finset.card_le_univ I
  have hu := Finset.card_le_univ (J.biUnion support ∪ I)
  have hcard := Finset.card_union_add_card_inter (J.biUnion support) I
  have hs := Finset.card_sdiff_add_card_inter (J.biUnion support) I
  have he : (Fintype.card F - (J.biUnion support ∪ I).card) +
      (J.biUnion support \ I).card = Fintype.card F - I.card := by omega
  have he' : ((Fintype.card F - (J.biUnion support ∪ I).card : ℕ) : ℝ) +
      (J.biUnion support \ I).card = (Fintype.card F - I.card : ℕ) := by exact_mod_cast he
  calc
    _ ≤ N ^ (Fintype.card F - (J.biUnion support ∪ I).card) * N ^ (∑ r ∈ J, c r) :=
      mul_le_mul_of_nonneg_left (inverse_cost_product hN c hc J) (by positivity)
    _ = N ^ (((Fintype.card F - (J.biUnion support ∪ I).card : ℕ) : ℝ) + ∑ r ∈ J, c r) := by
      rw [Real.rpow_add hN0, Real.rpow_natCast]
    _ ≤ N ^ (((Fintype.card F - I.card : ℕ) : ℝ) + -ε) :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    _ = _ := by rw [Real.rpow_add hN0, Real.rpow_natCast]

/-- A uniform, explicit finite relative-variance bound for pinned master matches.
No numerical values of the pinned letters occur in this bound. -/
theorem variance_pinned_power [Nonempty A] (support : R → Finset F) (c : R → ℝ)
    (hc : ∀ r, 0 ≤ c r) (I : Finset F) (ξ : F → A) {ε : ℝ}
    (gap : ∀ J : Finset R, J.Nonempty →
      ε ≤ ((J.biUnion support \ I).card : ℝ) - ∑ r ∈ J, c r) :
    let N : ℝ := Fintype.card A
    let hp := fun r => powerProbability_mem (show 1 ≤ N by change (1 : ℝ) ≤ Fintype.card A; exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)) (hc r)
    let μ := law support (fun r => N ^ (-c r)) hp
    let X := fun w => (candidateCount support (pinCandidates I ξ) w : ℝ)
    μ.variance X ≤ Fintype.card (Finset R) * N ^ (-ε) * μ.expect X ^ 2 := by
  classical
  dsimp only
  have hn : (1 : ℝ) ≤ Fintype.card A := by
    exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
  let p (r : R) := (Fintype.card A : ℝ) ^ (-c r)
  let hp := fun r => powerProbability_mem hn (hc r)
  change (law support p hp).variance _ ≤ _
  rw [variance_pinCount support p hp (fun r => powerProbability_pos hn (c r)),
    expect_candidateCount, card_pinCandidates]
  have hs : (∑ J ∈ (Finset.univ : Finset (Finset R)).erase ∅,
      (Fintype.card A : ℝ) ^ (Fintype.card F - (J.biUnion support ∪ I).card) *
        ∏ r ∈ J, ((p r)⁻¹ - 1)) ≤
      Fintype.card (Finset R) * (Fintype.card A : ℝ) ^ (Fintype.card F - I.card) *
        (Fintype.card A : ℝ) ^ (-ε) := by
    calc
      _ ≤ ∑ _J ∈ (Finset.univ : Finset (Finset R)).erase ∅,
          (Fintype.card A : ℝ) ^ (Fintype.card F - I.card) * (Fintype.card A : ℝ) ^ (-ε) := by
        apply Finset.sum_le_sum
        intro J hJ
        exact cost_term_bound hn c hc support I J
          (gap J (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1))
      _ ≤ ∑ _J : Finset R,
          (Fintype.card A : ℝ) ^ (Fintype.card F - I.card) * (Fintype.card A : ℝ) ^ (-ε) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by positivity)
      _ = _ := by simp; ring
  calc
    _ ≤ (∏ r, p r) ^ 2 * (Fintype.card A : ℝ) ^ (Fintype.card F - I.card) *
      (Fintype.card (Finset R) * (Fintype.card A : ℝ) ^ (Fintype.card F - I.card) *
        (Fintype.card A : ℝ) ^ (-ε)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by dsimp [p]; ring

end TableModel
namespace IncidenceTemplate

/-- Source single-copy concentration, also for every singleton-pinned count,
with a common actual-parameter half-unit margin. -/
theorem master_variance_bound {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (hsmall : β + 90 * δ ≤ 1 / 2) (I : Finset Field) (hI : I.card ≤ 1) (ξ : Field → A) :
    let N : ℝ := Fintype.card A
    let c := actualRowCost α β δ
    let hp := fun r => TableModel.powerProbability_mem
      (show 1 ≤ N by change (1 : ℝ) ≤ Fintype.card A; exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)) (actualRowCost_nonneg ha hb hd r)
    let μ := TableModel.law rowSupport (fun r => N ^ (-c r)) hp
    let X := fun w => (TableModel.candidateCount rowSupport (TableModel.pinCandidates I ξ) w : ℝ)
    μ.variance X ≤ Fintype.card (Finset Row) * N ^ (-(1 / 2 : ℝ)) * μ.expect X ^ 2 := by
  apply TableModel.variance_pinned_power rowSupport (actualRowCost α β δ)
    (actualRowCost_nonneg ha hb hd) I ξ
  intro J hJ
  have hh := actual_pinned_overlap ha hb hd hJ I hI
  linarith

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/GenericMoment.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace BernoulliCandidates
variable {V S I A : Type*} [Fintype V] [Fintype S] [Fintype I] [Fintype A]
  [DecidableEq V] [DecidableEq S] [DecidableEq I] [DecidableEq A]

omit [Fintype S] [DecidableEq S] in
lemma overlap_power_bound {N ε : ℝ} (hN : 1 ≤ N) (support : S → Finset V)
    (c : S → ℝ) (J : Finset S)
    (gap : ε ≤ ((J.biUnion support).card : ℝ) - ∑ s ∈ J, c s) :
    N ^ (Fintype.card V - (J.biUnion support).card) * (∏ s ∈ J, N ^ (-c s))⁻¹ ≤
      N ^ Fintype.card V * N ^ (-ε) := by
  have hN0 : 0 < N := by linarith
  have he : (∏ s ∈ J, N ^ (-c s))⁻¹ = N ^ (∑ s ∈ J, c s) := by
    rw [← Real.rpow_sum_of_pos hN0, Finset.sum_neg_distrib, Real.rpow_neg hN0.le, inv_inv]
  have hc := Finset.card_le_univ (J.biUnion support)
  rw [he, ← Real.rpow_natCast N (Fintype.card V - (J.biUnion support).card),
    ← Real.rpow_natCast N (Fintype.card V), ← Real.rpow_add hN0, ← Real.rpow_add hN0]
  apply Real.rpow_le_rpow_of_exponent_le hN
  rw [Nat.cast_sub hc]
  linarith

omit [Fintype I] in
lemma sum_inverse_overlap_power [Nonempty A] (row : (V → A) → S → I)
    (support : S → Finset V)
    (read : ∀ σ τ s, row σ s = row τ s → ∀ v ∈ support s, σ v = τ v)
    (C : Finset (V → A)) (σ : V → A) (c : S → ℝ) {ε : ℝ}
    (gap : ∀ J : Finset S, J.Nonempty →
      ε ≤ ((J.biUnion support).card : ℝ) - ∑ s ∈ J, c s) :
    (∑ τ ∈ C, ((∏ s ∈ shared row σ τ, (Fintype.card A : ℝ) ^ (-c s))⁻¹ - 1)) ≤
      Fintype.card (OverlapType S) * (Fintype.card A : ℝ) ^ Fintype.card V *
        (Fintype.card A : ℝ) ^ (-ε) := by
  classical
  have hn : (1 : ℝ) ≤ Fintype.card A := by
    exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
  calc
    _ ≤ ∑ τ ∈ C, ∑ o : OverlapType S, if OverlapEvent row σ τ o then
        (∏ s ∈ o.1.val, (Fintype.card A : ℝ) ^ (-c s))⁻¹ else 0 := by
      apply Finset.sum_le_sum
      intro τ _
      exact inverse_overlap_le row σ τ _ (fun s => TableModel.powerProbability_pos hn (c s))
    _ = ∑ o : OverlapType S, (∑ τ ∈ C, if OverlapEvent row σ τ o then (1 : ℝ) else 0) *
        (∏ s ∈ o.1.val, (Fintype.card A : ℝ) ^ (-c s))⁻¹ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro o _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro τ _
      split_ifs <;> simp
    _ ≤ ∑ o : OverlapType S,
        (Fintype.card A : ℝ) ^ (Fintype.card V - (o.1.val.biUnion support).card) *
        (∏ s ∈ o.1.val, (Fintype.card A : ℝ) ^ (-c s))⁻¹ := by
      apply Finset.sum_le_sum
      intro o _
      exact mul_le_mul_of_nonneg_right (overlap_assignment_count row support read C σ o) (by positivity)
    _ ≤ ∑ _o : OverlapType S, (Fintype.card A : ℝ) ^ Fintype.card V *
        (Fintype.card A : ℝ) ^ (-ε) := by
      apply Finset.sum_le_sum
      intro o _
      exact overlap_power_bound hn support c o.1.val (gap _ o.1.property)
    _ = _ := by simp; ring

/-- The complete overlap-counting rule for row positions in possibly repeated
arrays, before substituting a candidate-cardinality lower bound. -/
theorem variance_power [Nonempty A] (row : (V → A) → S → I)
    (support : S → Finset V)
    (read : ∀ σ τ s, row σ s = row τ s → ∀ v ∈ support s, σ v = τ v)
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (C : Finset (V → A))
    (hi : ∀ σ ∈ C, Function.Injective (row σ)) (c : S → ℝ)
    (hq : ∀ σ ∈ C, ∀ s, p (row σ s) = (Fintype.card A : ℝ) ^ (-c s))
    {ε : ℝ} (gap : ∀ J : Finset S, J.Nonempty →
      ε ≤ ((J.biUnion support).card : ℝ) - ∑ s ∈ J, c s) :
    (FiniteLaw.bernoulliProduct p hp).variance (fun w => (count row C w : ℝ)) ≤
      (∏ s, (Fintype.card A : ℝ) ^ (-c s)) ^ 2 * C.card *
      (Fintype.card (OverlapType S) * (Fintype.card A : ℝ) ^ Fintype.card V *
        (Fintype.card A : ℝ) ^ (-ε)) := by
  have hn : (1 : ℝ) ≤ Fintype.card A := by
    exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
  rw [variance_count row p hp C hi _ (fun s => TableModel.powerProbability_pos hn (c s)) hq]
  calc
    _ ≤ (∏ s, (Fintype.card A : ℝ) ^ (-c s)) ^ 2 *
        ∑ _σ ∈ C, (Fintype.card (OverlapType S) * (Fintype.card A : ℝ) ^ Fintype.card V *
          (Fintype.card A : ℝ) ^ (-ε)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Finset.sum_le_sum fun σ _ => sum_inverse_overlap_power row support read C σ c gap
    _ = _ := by simp; ring

/-- Explicit relative variance; the lower cardinality is proved below from
fieldwise injectivity, not assumed as a sampling conclusion. -/
theorem relative_variance_power [Nonempty A] (row : (V → A) → S → I)
    (support : S → Finset V)
    (read : ∀ σ τ s, row σ s = row τ s → ∀ v ∈ support s, σ v = τ v)
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (C : Finset (V → A))
    (hi : ∀ σ ∈ C, Function.Injective (row σ)) (c : S → ℝ)
    (hq : ∀ σ ∈ C, ∀ s, p (row σ s) = (Fintype.card A : ℝ) ^ (-c s))
    (hC : ((Fintype.card A : ℝ) / 2) ^ Fintype.card V ≤ C.card)
    {ε : ℝ} (gap : ∀ J : Finset S, J.Nonempty →
      ε ≤ ((J.biUnion support).card : ℝ) - ∑ s ∈ J, c s) :
    (FiniteLaw.bernoulliProduct p hp).variance (fun w => (count row C w : ℝ)) ≤
      Fintype.card (OverlapType S) * 2 ^ Fintype.card V * (Fintype.card A : ℝ) ^ (-ε) *
      ((FiniteLaw.bernoulliProduct p hp).expect (fun w => (count row C w : ℝ))) ^ 2 := by
  have hpow : (Fintype.card A : ℝ) ^ Fintype.card V ≤ (2 : ℝ) ^ Fintype.card V * C.card := by
    calc
      _ = (2 : ℝ) ^ Fintype.card V * ((Fintype.card A : ℝ) / 2) ^ Fintype.card V := by
        rw [← mul_pow]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
  rw [expect_count row p hp C hi _ hq]
  refine (variance_power row support read p hp C hi c hq gap).trans ?_
  calc
    _ ≤ (∏ s, (Fintype.card A : ℝ) ^ (-c s)) ^ 2 * C.card *
        (Fintype.card (OverlapType S) * ((2 : ℝ) ^ Fintype.card V * C.card) *
          (Fintype.card A : ℝ) ^ (-ε)) := by
      gcongr
    _ = _ := by ring

end BernoulliCandidates
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Chernoff.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α : Type*} [Fintype α]

lemma prob_mono (μ : FiniteLaw α) {E F : α → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ a, E a → F a) : μ.prob E ≤ μ.prob F := by
  apply μ.expect_mono
  intro a
  by_cases he : E a
  · simp [he,h a he]
  · simp [he]
    split_ifs <;> norm_num

lemma prob_or_le (μ : FiniteLaw α) (E F : α → Prop) [DecidablePred E] [DecidablePred F] :
    μ.prob (fun a => E a ∨ F a) ≤ μ.prob E + μ.prob F := by
  rw [prob, prob, prob, ← μ.expect_add]
  apply μ.expect_mono
  intro a
  by_cases he : E a <;> by_cases hf : F a <;> simp [he,hf]

lemma bernoulli_centered_exp_le {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : |t| ≤ 1) :
    (1-p)*Real.exp (t*(0-p)) + p*Real.exp (t*(1-p)) ≤ Real.exp (p*t^2) := by
  have he : Real.exp t - 1 - t ≤ t^2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ht)
  calc
    _ = Real.exp (-t*p) * (1+p*(Real.exp t-1)) := by
      rw [show t*(1-p) = -t*p+t by ring, show t*(0-p) = -t*p by ring, Real.exp_add]
      ring
    _ ≤ Real.exp (-t*p) * Real.exp (p*(Real.exp t-1)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hh := Real.add_one_le_exp (p*(Real.exp t-1))
      linarith
    _ = Real.exp (p*(Real.exp t-1-t)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hp.1)

/-- The centered Bernoulli count in a specified trial set. Trials belonging to
other table entries are integrated out, not made dependent. -/
def centeredCount {I : Type*} [Fintype I] (p : I → ℝ) (S : Finset I) (w : I → Bool) : ℝ :=
  ∑ i ∈ S, ((if w i then (1:ℝ) else 0) - p i)

lemma centeredCount_mgf {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (S : Finset I) {t : ℝ} (ht : |t| ≤ 1) :
    (bernoulliProduct p hp).expect (fun w => Real.exp (t*centeredCount p S w)) ≤
      Real.exp ((∑ i ∈ S, p i)*t^2) := by
  classical
  have hx (w : I → Bool) : Real.exp (t*centeredCount p S w) =
      ∏ i, Real.exp (t*(if i ∈ S then (if w i then (1:ℝ) else 0)-p i else 0)) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [centeredCount,Finset.mul_sum,mul_ite,mul_zero]
    simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp_rw [hx]
  rw [bernoulliProduct_expect_product p hp
    (fun i (b : Bool) => Real.exp (t*(if i ∈ S then (if b then (1:ℝ) else 0)-p i else 0)))]
  calc
    _ ≤ ∏ i, Real.exp (if i ∈ S then p i*t^2 else 0) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hp i).2) (Real.exp_pos _).le)
          (mul_nonneg (hp i).1 (Real.exp_pos _).le)
      · intro i _
        by_cases hi : i ∈ S
        · simpa [hi] using bernoulli_centered_exp_le (hp i) ht
        · simp [hi]
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp [Finset.sum_mul]

/-- Two-sided multiplicative Chernoff estimate, with an explicit constant 4.
It suffices for the simultaneous six-letter pair counts. -/
theorem centeredCount_chernoff {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (S : Finset I)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    (bernoulliProduct p hp).prob (fun w => ε*(∑ i ∈ S, p i) ≤ |centeredCount p S w|) ≤
      2*Real.exp (-ε^2*(∑ i ∈ S, p i)/4) := by
  classical
  let μ := bernoulliProduct p hp
  let m := ∑ i ∈ S, p i
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have htail (s : ℝ) (hs : |s| = t) :
      μ.prob (fun w => t*ε*m ≤ s*centeredCount p S w) ≤ Real.exp (-ε^2*m/4) := by
    have hh := μ.markov (fun w => Real.exp (s*centeredCount p S w))
      (fun _ => (Real.exp_pos _).le) (Real.exp_pos (t*ε*m))
    have hm := centeredCount_mgf p hp S (show |s| ≤ 1 by rw [hs]; exact ht1)
    have hsq : s^2 = t^2 := by rw [← sq_abs,hs]
    have he : μ.prob (fun w => t*ε*m ≤ s*centeredCount p S w) =
        μ.prob (fun w => Real.exp (t*ε*m) ≤ Real.exp (s*centeredCount p S w)) := by
      congr 1; funext w; exact propext Real.exp_le_exp.symm
    rw [he]
    apply hh.trans
    apply (div_le_div_of_nonneg_right hm (Real.exp_pos _).le).trans
    rw [← Real.exp_sub,hsq]
    apply le_of_eq
    congr 1
    dsimp [t,m]
    ring
  have hu := htail t (abs_of_pos ht)
  have hl := htail (-t) (by rw [abs_neg,abs_of_pos ht])
  have hh : μ.prob (fun w => ε*m ≤ |centeredCount p S w|) ≤
      μ.prob (fun w => t*ε*m ≤ t*centeredCount p S w ∨ t*ε*m ≤ -t*centeredCount p S w) := by
    apply μ.prob_mono
    intro w hw
    rcases le_abs.mp hw with h | h
    · left; nlinarith
    · right; nlinarith
  exact hh.trans ((μ.prob_or_le _ _).trans (by linarith))

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SixCounts.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace SixTable
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

abbrev PairPositions := {rq : Fin 6 × Fin 6 // rq.1 ≠ rq.2}
instance : Fintype PairPositions :=
  inferInstanceAs (Fintype {positions : Fin 6 × Fin 6 // positions.1 ≠ positions.2})
lemma card_pairPositions : Fintype.card PairPositions = 30 := by decide

def pairTrials (r q : Fin 6) (u v : A) : Finset (Fin 6 → A) :=
  TableModel.pinCandidates {r,q} (fun i => if i = r then u else v)

omit [Nonempty A] in
lemma mem_pairTrials {r q : Fin 6} (h : r ≠ q) (u v : A) (x : Fin 6 → A) :
    x ∈ pairTrials r q u v ↔ x r = u ∧ x q = v := by
  simp [pairTrials,TableModel.pinCandidates,Ne.symm h]

omit [Nonempty A] in
lemma card_pairTrials {r q : Fin 6} (h : r ≠ q) (u v : A) :
    ((pairTrials r q u v).card : ℝ) = (Fintype.card A : ℝ)^4 := by
  rw [pairTrials,TableModel.card_pinCandidates]
  simp [h,Finset.card_insert_of_notMem]

def count (r q : Fin 6) (u v : A) (w : (Fin 6 → A) → Bool) : ℝ :=
  ∑ x ∈ pairTrials r q u v, if w x then 1 else 0

def probability (δ : ℝ) : ℝ := (Fintype.card A : ℝ)^(-3-δ)

omit [DecidableEq A] in
lemma probability_mem {δ : ℝ} (hδ : 0 ≤ δ) : probability (A := A) δ ∈ Set.Icc (0:ℝ) 1 := by
  unfold probability
  convert TableModel.powerProbability_mem
    (show (1:ℝ) ≤ Fintype.card A by exact_mod_cast Fintype.card_pos (α := A))
    (show (0:ℝ) ≤ 3+δ by linarith) using 1
  congr 1
  ring

def law (δ : ℝ) (hδ : 0 ≤ δ) : FiniteLaw ((Fin 6 → A) → Bool) :=
  FiniteLaw.bernoulliProduct (fun _ => probability (A := A) δ) (fun _ => probability_mem hδ)

lemma pair_mean (δ : ℝ) {r q : Fin 6} (h : r ≠ q) (u v : A) :
    (∑ _ ∈ pairTrials r q u v, probability (A := A) δ) = (Fintype.card A : ℝ)^(1-δ) := by
  rw [Finset.sum_const,nsmul_eq_mul,card_pairTrials h]
  have hn : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  rw [probability,← Real.rpow_natCast,← Real.rpow_add hn]
  congr 1
  ring

lemma centered_eq (δ : ℝ) {r q : Fin 6} (h : r ≠ q) (u v : A) (w : (Fin 6 → A) → Bool) :
    FiniteLaw.centeredCount (fun _ => probability (A := A) δ) (pairTrials r q u v) w =
      count r q u v w - (Fintype.card A : ℝ)^(1-δ) := by
  simp only [FiniteLaw.centeredCount,Finset.sum_sub_distrib,count,pair_mean δ h]

lemma count_chernoff {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε2 : ε ≤ 2)
    {r q : Fin 6} (h : r ≠ q) (u v : A) :
    (law (A := A) δ hδ).prob (fun w => ε*(Fintype.card A : ℝ)^(1-δ) ≤
      |count r q u v w - (Fintype.card A : ℝ)^(1-δ)|) ≤
      2*Real.exp (-ε^2*(Fintype.card A : ℝ)^(1-δ)/4) := by
  simpa only [law,centered_eq δ h,pair_mean δ h] using
    FiniteLaw.centeredCount_chernoff (fun _ : Fin 6 → A => probability (A := A) δ)
      (fun _ => probability_mem hδ) (pairTrials r q u v) hε hε2

abbrev BadPairs (δ ε : ℝ) (w : (Fin 6 → A) → Bool) : Prop :=
  ∃ rq : PairPositions, ∃ u v : A, ε*(Fintype.card A : ℝ)^(1-δ) ≤
    |count rq.val.1 rq.val.2 u v w - (Fintype.card A : ℝ)^(1-δ)|

/-- Simultaneous control of all ordered pairs in the actual single six-letter
array. No independence of different pair counts is used. -/
theorem badPairs_bound {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε2 : ε ≤ 2) :
    (law (A := A) δ hδ).prob (BadPairs δ ε) ≤
      60*(Fintype.card A : ℝ)^2*Real.exp (-ε^2*(Fintype.card A : ℝ)^(1-δ)/4) := by
  classical
  apply (FiniteLaw.prob_exists_le (J := PairPositions) (law (A := A) δ hδ)
    (fun rq w => ∃ u v : A, ε*(Fintype.card A : ℝ)^(1-δ) ≤
      |count rq.val.1 rq.val.2 u v w - (Fintype.card A : ℝ)^(1-δ)|)).trans
  calc
    _ ≤ ∑ rq : PairPositions, ∑ u : A, ∑ v : A,
        2*Real.exp (-ε^2*(Fintype.card A : ℝ)^(1-δ)/4) := by
      apply Finset.sum_le_sum
      intro rq _
      apply (FiniteLaw.prob_exists_le (J := A) (law (A := A) δ hδ)
        (fun u w => ∃ v : A, ε*(Fintype.card A : ℝ)^(1-δ) ≤
          |count rq.val.1 rq.val.2 u v w - (Fintype.card A : ℝ)^(1-δ)|)).trans
      apply Finset.sum_le_sum
      intro u _
      apply (FiniteLaw.prob_exists_le (J := A) (law (A := A) δ hδ)
        (fun v w => ε*(Fintype.card A : ℝ)^(1-δ) ≤
          |count rq.val.1 rq.val.2 u v w - (Fintype.card A : ℝ)^(1-δ)|)).trans
      exact Finset.sum_le_sum fun v _ => count_chernoff hδ hε hε2 rq.property u v
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_pairPositions]; ring

lemma badPairs_rate_tendsto {δ ε : ℝ} (hδ : δ < 1) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => 60*(N:ℝ)^2*Real.exp (-ε^2*(N:ℝ)^(1-δ)/4)) atTop (𝓝 0) := by
  have ha : 0 < 1-δ := sub_pos.mpr hδ
  have hb : 0 < ε^2/4 := by positivity
  have hn := (tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2/(1-δ)) (ε^2/4) hb).comp hn
  have he (N : ℕ) : (((N:ℝ)^(1-δ))^(2/(1-δ))) = (N:ℝ)^2 := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    rw [show (1-δ)*(2/(1-δ)) = 2 by field_simp]
    norm_cast
  have hh' := hh.const_mul 60
  simp only [mul_zero] at hh'
  apply hh'.congr
  intro N
  dsimp only [Function.comp_def]
  rw [he]
  rw [show -(ε^2/4)*(N:ℝ)^(1-δ) = -ε^2*(N:ℝ)^(1-δ)/4 by ring]
  ring

end SixTable
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SixRows.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace SixTable
variable {A : Type*} [Fintype A] [DecidableEq A]

abbrev Rows (w : (Fin 6 → A) → Bool) (u : A) :=
  {x : Fin 6 → A // x 0 = u ∧ w x = true}

instance (w : (Fin 6 → A) → Bool) (u : A) : Fintype (Rows w u) :=
  inferInstanceAs (Fintype {entry : Fin 6 → A // entry 0 = u ∧ w entry = true})

def row (w : (Fin 6 → A) → Bool) (u : A) (x : Rows w u) (j : Fin 5) : A := x.val j.succ

lemma card_row_fiber (w : (Fin 6 → A) → Bool) (u v : A) (j : Fin 5) :
    (Fintype.card {x : Rows w u // row w u x j = v} : ℝ) = count 0 j.succ u v w := by
  classical
  let e : {x : Rows w u // row w u x j = v} ≃
      {x : Fin 6 → A // x 0 = u ∧ x j.succ = v ∧ w x = true} :=
    { toFun x := ⟨x.val.val, x.val.property.1, x.property, x.val.property.2⟩
      invFun x := ⟨⟨x.val,x.property.1,x.property.2.2⟩,x.property.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  unfold count
  rw [← Finset.sum_filter]
  simp only [Nat.cast_sum,Nat.cast_one,Finset.card_eq_sum_ones]
  apply Finset.sum_congr
  · ext x
    simp [mem_pairTrials (Ne.symm (Fin.succ_ne_zero j)), and_assoc]
  · simp

lemma row_card_sum (w : (Fin 6 → A) → Bool) (u : A) (j : Fin 5) :
    (Fintype.card (Rows w u) : ℝ) = ∑ v : A, count 0 j.succ u v w := by
  simp_rw [← card_row_fiber]
  rw [← Nat.cast_sum,FiniteLaw.card_fibers]

lemma count_bounds {δ τ : ℝ} {w : (Fin 6 → A) → Bool} (h : ¬BadPairs δ τ w)
    {r q : Fin 6} (hr : r ≠ q) (u v : A) :
    (1-τ)*(Fintype.card A:ℝ)^(1-δ) < count r q u v w ∧
    count r q u v w < (1+τ)*(Fintype.card A:ℝ)^(1-δ) := by
  have hh : |count r q u v w - (Fintype.card A:ℝ)^(1-δ)| <
      τ*(Fintype.card A:ℝ)^(1-δ) := lt_of_not_ge (fun hh => h ⟨⟨(r,q),hr⟩,u,v,hh⟩)
  rcases abs_lt.mp hh with ⟨h₁,h₂⟩
  constructor <;> nlinarith

variable [Nonempty A]

lemma rows_nonempty {δ τ : ℝ} {w : (Fin 6 → A) → Bool}
    (hτ : τ < 1) (h : ¬BadPairs δ τ w) (u : A) : Nonempty (Rows w u) := by
  have hp : 0 < (Fintype.card A:ℝ)^(1-δ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos (α := A)) _
  have hh := (count_bounds h (show (0 : Fin 6) ≠ (0 : Fin 5).succ by decide)
    u (Classical.choice inferInstance)).1
  have hx : 0 < count 0 (0 : Fin 5).succ u (Classical.choice inferInstance) w :=
    (mul_pos (sub_pos.mpr hτ) hp).trans hh
  rw [← card_row_fiber] at hx
  have hn : Nonempty {x : Rows w u // row w u x 0 = (Classical.choice inferInstance : A)} :=
    Fintype.card_pos_iff.mp (by exact_mod_cast hx)
  exact hn.map Subtype.val

/-- The literal uniform law on the six-letter relators with first letter u has
all five remaining marginal densities at most twice uniform. -/
theorem marginal_bound {δ τ : ℝ} {w : (Fin 6 → A) → Bool}
    (hτ : τ ≤ 1/3) (h : ¬BadPairs δ τ w) (u : A) :
    letI := rows_nonempty (by linarith : τ < 1) h u
    ∀ j v, (((FiniteLaw.uniform : FiniteLaw (Rows w u)).map (fun x => row w u x j)).mass v)
      ≤ 2 / Fintype.card A := by
  let := rows_nonempty (by linarith : τ < 1) h u
  intro j v
  rw [FiniteLaw.uniform_map_mass,card_row_fiber]
  have hn : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  have hr : 0 < (Fintype.card (Rows w u):ℝ) := by exact_mod_cast Fintype.card_pos (α := Rows w u)
  have hp : 0 < (Fintype.card A:ℝ)^(1-δ) := Real.rpow_pos_of_pos hn _
  have hx := (count_bounds h (Ne.symm (Fin.succ_ne_zero j)) u v).2.le
  have hsum : (Fintype.card A:ℝ)*((1-τ)*(Fintype.card A:ℝ)^(1-δ)) ≤
      (Fintype.card (Rows w u):ℝ) := by
    rw [row_card_sum w u j]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
        (count_bounds h (Ne.symm (Fin.succ_ne_zero j)) u v).1.le)
  rw [div_le_div_iff₀ hr hn]
  have ha : (1+τ)*(Fintype.card A:ℝ)^(1-δ) ≤
      2*((1-τ)*(Fintype.card A:ℝ)^(1-δ)) := by nlinarith
  calc
    count 0 j.succ u v w * Fintype.card A ≤
        (2*((1-τ)*(Fintype.card A:ℝ)^(1-δ)))*Fintype.card A :=
      mul_le_mul_of_nonneg_right (hx.trans ha) hn.le
    _ = 2*((Fintype.card A:ℝ)*((1-τ)*(Fintype.card A:ℝ)^(1-δ))) := by ring
    _ ≤ 2*Fintype.card (Rows w u) := mul_le_mul_of_nonneg_left hsum (by norm_num)

end SixTable
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/StarBudget.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace SparsePattern.Pattern
open scoped BigOperators
variable {F R B : Type*} [Fintype F] [Fintype R] [Fintype B] [DecidableEq F]
  (P : SparsePattern.Pattern F R)

/-- Cost of the unconditioned entries of one star branch supported in A∪V. -/
def branchCost (U A V : Finset F) : ℤ :=
  ∑ r, if P.support r ⊆ A ∪ V ∧ ¬P.support r ⊆ U then P.cost r else 0

/-- Exact critical exponent of a star-coordinate subset. Central coordinates
are counted once, and outside coordinates separately in each branch. -/
def starExponent (U A : Finset F) (V : B → Finset F) : ℤ :=
  P.exponent A + ∑ j, ((V j).card - P.branchCost U A (V j))

lemma branchCost_mono {U A A' V : Finset F} (hA : A ⊆ A') :
    P.branchCost U A V ≤ P.branchCost U A' V := by
  classical
  apply Finset.sum_le_sum
  intro r _
  by_cases h : P.support r ⊆ A ∪ V ∧ ¬P.support r ⊆ U
  · have h' : P.support r ⊆ A' ∪ V ∧ ¬P.support r ⊆ U :=
      ⟨h.1.trans (Finset.union_subset_union_left hA), h.2⟩
    simp [h, h']
  · simp only [h, ↓reduceIte]
    split_ifs <;> simp [P.nonneg]

lemma increment_eq {U V : Finset F} (hd : Disjoint U V) :
    P.exponent (U ∪ V) - P.exponent U = (V.card : ℤ) - P.branchCost U U V := by
  classical
  have hc : ((U ∪ V).card : ℤ) = U.card + V.card := by
    exact_mod_cast Finset.card_union_of_disjoint hd
  have he : (∑ r, if P.support r ⊆ U ∪ V then P.cost r else 0) =
      (∑ r, if P.support r ⊆ U then P.cost r else 0) + P.branchCost U U V := by
    rw [branchCost, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hu : P.support r ⊆ U
    · simp [hu, hu.trans Finset.subset_union_left]
    · simp [hu]
  unfold exponent
  rw [hc, he]
  ring

lemma starExponent_lower {U A : Finset F} {V : B → Finset F} (hA : A ⊆ U)
    (hd : ∀ j, Disjoint U (V j)) :
    P.exponent A + ∑ j, (P.exponent (U ∪ V j) - P.exponent U) ≤ P.starExponent U A V := by
  unfold starExponent
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  rw [P.increment_eq (hd j)]
  exact sub_le_sub_left (P.branchCost_mono hA) _

lemma branchCost_empty {U V : Finset F} (hd : Disjoint U V)
    (hne : ∀ r, (P.support r).Nonempty) :
    P.branchCost U ∅ V = ∑ r, if P.support r ⊆ V then P.cost r else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro r _
  simp only [Finset.empty_union]
  by_cases hv : P.support r ⊆ V
  · have hu : ¬P.support r ⊆ U := by
      intro hu
      obtain ⟨x,hx⟩ := hne r
      exact Finset.disjoint_left.mp hd (hu hx) (hv hx)
    simp [hv, hu]
  · simp [hv]

lemma starExponent_empty {U : Finset F} {V : B → Finset F}
    (hd : ∀ j, Disjoint U (V j)) (hne : ∀ r, (P.support r).Nonempty) :
    P.starExponent U ∅ V = ∑ j, P.exponent (V j) := by
  have hp : P.exponent ∅ = 0 := by
    unfold exponent
    simp only [Finset.card_empty, Nat.cast_zero, Finset.subset_empty]
    have ht (r : R) : P.support r ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (hne r)
    simp [ht]
  unfold starExponent
  rw [hp, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [P.branchCost_empty (hd j) hne]
  rfl

/-- Extension overlaps retain at least one full integer of critical margin. -/
lemma extension_margin {U : Finset F} {V : B → Finset F}
    (hd : ∀ j, Disjoint U (V j)) (ha : ∃ j, (V j).Nonempty)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U) :
    1 ≤ ∑ j, ((V j).card - P.branchCost U U (V j)) := by
  classical
  have hnon (j : B) : 0 ≤ (V j).card - P.branchCost U U (V j) := by
    rw [← P.increment_eq (hd j)]
    by_cases hv : (V j).Nonempty
    · exact (gap _ hv (hd j)).trans' (by norm_num)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hv, Finset.union_empty, sub_self]
  obtain ⟨j,hj⟩ := ha
  have hh := gap _ hj (hd j)
  rw [P.increment_eq (hd j)] at hh
  exact hh.trans (Finset.single_le_sum (fun i _ => hnon i) (Finset.mem_univ j))

/-- The leaf overlap margin, including the separate A=∅ case. The `active`
assumption records that W is a union of supports of shared entries, rather than
an arbitrary nonempty collection of coordinates. -/
theorem leaf_margin {U A : Finset F} {V : B → Finset F} {e : F}
    (hA : A ⊆ U) (hd : ∀ j, Disjoint U (V j))
    (budget : ∀ W : Finset F, (min 2 W.card : ℕ) ≤ P.exponent W)
    (supports : ∀ r, 3 ≤ (P.support r).card)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U)
    (active : A = ∅ → (∃ j, (V j).Nonempty) ∧ ∀ j, (V j).Nonempty → 3 ≤ (V j).card) :
    1 ≤ P.starExponent U A V - ∑ j, if e ∈ V j then (1 : ℤ) else 0 := by
  classical
  by_cases hA0 : A = ∅
  · subst A
    have hne : ∀ r, (P.support r).Nonempty := fun r => Finset.card_pos.mp (by have := supports r; omega)
    rw [P.starExponent_empty hd hne, ← Finset.sum_sub_distrib]
    obtain ⟨⟨j,hj⟩, hv⟩ := active rfl
    have hlo (i : B) : 0 ≤ P.exponent (V i) - (if e ∈ V i then 1 else 0) := by
      have hh := budget (V i)
      by_cases hi : (V i).Nonempty
      · have hc := hv i hi
        have hm : min 2 (V i).card = 2 := by omega
        rw [hm] at hh
        split_ifs <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hi] at hh ⊢
        simp only [Finset.notMem_empty, ↓reduceIte, sub_zero]
        simpa using hh
    have hc := hv j hj
    have hh := budget (V j)
    have hm : min 2 (V j).card = 2 := by omega
    rw [hm] at hh
    have hone : 1 ≤ P.exponent (V j) - (if e ∈ V j then 1 else 0) := by split_ifs <;> omega
    exact hone.trans (Finset.single_le_sum (fun i _ => hlo i) (Finset.mem_univ j))
  · have hcard : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)
    have hb := budget A
    have hone : 1 ≤ P.exponent A := by omega
    have hi (j : B) : (if e ∈ V j then (1 : ℤ) else 0) ≤
        P.exponent (U ∪ V j) - P.exponent U := by
      by_cases hv : (V j).Nonempty
      · have hh := gap _ hv (hd j)
        split_ifs <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hv]
        simp
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hi j)
    have hl := P.starExponent_lower hA hd
    omega

end SparsePattern.Pattern
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/StarIncidence.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B : Type*} [DecidableEq F] [DecidableEq B]

def center (U : Finset F) (W : Finset (Var (B := B) U)) : Finset F :=
  W.toLeft.image Subtype.val

def wing (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) : Finset F :=
  (W.toRight.filter (fun jf => jf.1 = j)).image (fun jf => jf.2.val)

omit [DecidableEq B] in
lemma center_subset (U : Finset F) (W : Finset (Var (B := B) U)) : center U W ⊆ U := by
  intro f hf
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hf
  exact v.property

lemma wing_disjoint (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) :
    Disjoint U (wing U W j) := by
  apply Finset.disjoint_left.mpr
  intro f hf hg
  obtain ⟨⟨k,g⟩,_,hgf⟩ := Finset.mem_image.mp hg
  exact g.property (hgf ▸ hf)

omit [DecidableEq B] in
lemma mem_center (U : Finset F) (W : Finset (Var (B := B) U)) (f : U) :
    f.val ∈ center U W ↔ Sum.inl f ∈ W := by
  simp only [center, Finset.mem_image,Finset.mem_toLeft]
  constructor
  · rintro ⟨g,hg,he⟩
    simpa only [Subtype.ext he] using hg
  · exact fun h => ⟨f,h,rfl⟩

lemma mem_wing (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) (f : {f : F // f ∉ U}) :
    f.val ∈ wing U W j ↔ Sum.inr (j,f) ∈ W := by
  simp only [wing,Finset.mem_image,Finset.mem_filter,Finset.mem_toRight]
  constructor
  · rintro ⟨⟨k,g⟩,⟨hg,hkj⟩,hgf⟩
    dsimp only at hkj hgf
    subst k
    simpa only [Subtype.ext hgf] using hg
  · exact fun h => ⟨(j,f),⟨h,rfl⟩,rfl⟩

lemma coord_mem (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) (f : F) :
    coord U j f ∈ W ↔ f ∈ center U W ∪ wing U W j := by
  by_cases hf : f ∈ U
  · have hn : f ∉ wing U W j := fun h => Finset.disjoint_left.mp (wing_disjoint U W j) hf h
    simp only [coord,hf,↓reduceDIte,Finset.mem_union,hn,or_false]
    exact (mem_center U W ⟨f,hf⟩).symm
  · have hn : f ∉ center U W := fun h => hf (center_subset U W h)
    simp only [coord,hf,↓reduceDIte,Finset.mem_union,hn,false_or]
    exact (mem_wing U W j ⟨f,hf⟩).symm

omit [DecidableEq B] in
lemma card_center (U : Finset F) (W : Finset (Var (B := B) U)) :
    (center U W).card = W.toLeft.card := Finset.card_image_of_injective _ Subtype.val_injective

lemma card_wing (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) :
    (wing U W j).card = (W.toRight.filter fun jf => jf.1 = j).card := by
  apply Finset.card_image_iff.mpr
  intro a ha b hb he
  apply Prod.ext
  · exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  · exact Subtype.ext he

lemma card_decomposition [Fintype B] (U : Finset F) (W : Finset (Var (B := B) U)) :
    W.card = (center U W).card + ∑ j, (wing U W j).card := by
  rw [card_center]
  simp_rw [card_wing]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp only [Finset.mem_univ,Finset.filter_true]
  exact Finset.card_toLeft_add_card_toRight.symm

variable [Nonempty B]

lemma support_subset (support : R → Finset F) (U : Finset F)
    (W : Finset (Var (B := B) U)) (s : Pos (B := B) support U) :
    rowSupport support U s ⊆ W ↔
      support (array support U s) ⊆ center U W ∪ wing U W (branch support U s) := by
  rw [rowSupport,Finset.image_subset_iff]
  simp only [coord_mem]
  rfl

lemma center_support_subset (support : R → Finset F) (U : Finset F)
    (W : Finset (Var (B := B) U)) (r : {r : R // support r ⊆ U}) :
    rowSupport support U (Sum.inl r) ⊆ W ↔ support r.val ⊆ center U W := by
  rw [support_subset]
  constructor
  · intro h f hf
    rcases Finset.mem_union.mp (h hf) with hh | hh
    · exact hh
    · exact False.elim (Finset.disjoint_left.mp (wing_disjoint U W _) (r.property hf) hh)
  · exact fun h => h.trans Finset.subset_union_left

/-- A finite sum over an explicitly selected subtype, allowing the row array
cost to be expressed without introducing independent branch arrays. -/
lemma sum_subtype_ite {T : Type*} [Fintype T] (p : T → Prop) [DecidablePred p]
    (f : T → ℤ) : (∑ x : {x : T // p x}, f x.val) = ∑ x, if p x then f x else 0 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by intro x; simp) f,
    Finset.sum_filter]

variable [Fintype F] [Fintype R] [Fintype B]

lemma saturated_cost (P : SparsePattern.Pattern F R) (U : Finset F)
    (W : Finset (Var (B := B) U)) :
    (∑ s : Pos (B := B) P.support U,
      if rowSupport P.support U s ⊆ W then P.cost (array P.support U s) else 0) =
      (∑ r, if P.support r ⊆ center U W then P.cost r else 0) +
      ∑ j, P.branchCost U (center U W) (wing U W j) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · simp_rw [center_support_subset]
    change (∑ r : {r : R // P.support r ⊆ U}, if P.support r.val ⊆ center U W then P.cost r.val else 0) = _
    rw [sum_subtype_ite (fun r => P.support r ⊆ U)
      (fun r => if P.support r ⊆ center U W then P.cost r else 0)]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : P.support r ⊆ center U W
    · simp [h,h.trans (center_subset U W)]
    · simp [h]
  · apply Finset.sum_congr rfl
    intro j _
    simp_rw [support_subset]
    change (∑ r : {r : R // ¬P.support r ⊆ U},
      if P.support r.val ⊆ center U W ∪ wing U W j then P.cost r.val else 0) = _
    rw [sum_subtype_ite (fun r => ¬P.support r ⊆ U)
      (fun r => if P.support r ⊆ center U W ∪ wing U W j then P.cost r else 0)]
    unfold SparsePattern.Pattern.branchCost
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : P.support r ⊆ U <;>
      by_cases h' : P.support r ⊆ center U W ∪ wing U W j <;> simp [h,h']

lemma star_exponent_eq (P : SparsePattern.Pattern F R) (U : Finset F)
    (W : Finset (Var (B := B) U)) :
    P.starExponent U (center U W) (wing U W) = (W.card : ℤ) -
      ∑ s : Pos (B := B) P.support U,
        if rowSupport P.support U s ⊆ W then P.cost (array P.support U s) else 0 := by
  rw [saturated_cost,card_decomposition]
  simp only [Nat.cast_add,Nat.cast_sum,SparsePattern.Pattern.starExponent,
    SparsePattern.Pattern.exponent,Finset.sum_sub_distrib]
  ring

lemma selected_cost (P : SparsePattern.Pattern F R) (U : Finset F)
    (J : Finset (Pos (B := B) P.support U))
    (W : Finset (Var (B := B) U)) (hW : ∀ s ∈ J, rowSupport P.support U s ⊆ W) :
    (∑ s ∈ J, P.cost (array P.support U s)) ≤
      ∑ s : Pos (B := B) P.support U,
        if rowSupport P.support U s ⊆ W then P.cost (array P.support U s) else 0 := by
  calc
    _ = ∑ s ∈ J, if rowSupport P.support U s ⊆ W then P.cost (array P.support U s) else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      simp only [hW s hs,↓reduceIte]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun s _ _ => by split_ifs; exact P.nonneg _; rfl)

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/LeafMargin.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B : Type*} [Fintype F] [Fintype R] [Fintype B]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [Nonempty B]

omit [Fintype F] [Fintype B] [DecidableEq B] [Nonempty B] in
lemma coord_eq_inr (U : Finset F) {j k : B} {g : F} {f : {f : F // f ∉ U}}
    (h : coord U k g = Sum.inr (j,f)) : k = j ∧ g = f.val := by
  by_cases hg : g ∈ U
  · simp [coord,hg] at h
  · have hh : (k,(⟨g,hg⟩ : {f : F // f ∉ U})) = (j,f) := by
      exact Sum.inr.inj (by simpa only [coord,hg,↓reduceDIte] using h)
    exact ⟨congrArg Prod.fst hh,congrArg (fun q : B × {f : F // f ∉ U} => q.2.val) hh⟩

omit [Fintype F] [Fintype R] [Fintype B] [DecidableEq R] in
lemma rowSupport_nonempty (support : R → Finset F) (U : Finset F)
    (hn : ∀ r, (support r).Nonempty) (s : Pos (B := B) support U) :
    (rowSupport support U s).Nonempty := (hn _).image _

omit [Fintype F] [Fintype R] [Fintype B] [DecidableEq R] in
lemma selected_active (support : R → Finset F) (U : Finset F)
    (hsupp : ∀ r, 3 ≤ (support r).card)
    (J : Finset (Pos (B := B) support U)) (hJ : J.Nonempty) :
    let W := J.biUnion (rowSupport support U)
    center U W = ∅ →
      (∃ j, (wing U W j).Nonempty) ∧ ∀ j, (wing U W j).Nonempty → 3 ≤ (wing U W j).card := by
  dsimp only
  intro hctr
  have hW : ∀ s ∈ J, rowSupport support U s ⊆ J.biUnion (rowSupport support U) := by
    intro s hs
    exact Finset.subset_biUnion_of_mem (rowSupport support U) hs
  have hin (s : Pos (B := B) support U) (hs : s ∈ J) :
      support (array support U s) ⊆ wing U (J.biUnion (rowSupport support U)) (branch support U s) := by
    have hh := (support_subset support U _ s).mp (hW s hs)
    simpa only [hctr,Finset.empty_union] using hh
  constructor
  · obtain ⟨s,hs⟩ := hJ
    exact ⟨branch support U s,(Finset.card_pos.mp (by have := hsupp (array support U s); omega)).mono (hin s hs)⟩
  · intro j hj
    obtain ⟨f,hf⟩ := hj
    have hfu : f ∉ U := fun hfU => Finset.disjoint_left.mp (wing_disjoint U _ j) hfU hf
    have hm := (mem_wing U _ j ⟨f,hfu⟩).mp hf
    obtain ⟨s,hs,hv⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨g,hg,he⟩ := Finset.mem_image.mp hv
    have hbj := (coord_eq_inr U he).1
    exact (hsupp _).trans (Finset.card_le_card (by simpa only [hbj] using hin s hs))

/-- The entire e-field, in all branches, is pinned in the leaf count. -/
def leafPins (U : Finset F) (e : F) : Finset (Var (B := B) U) :=
  Finset.univ.filter (fun v => field U v = e)

omit [DecidableEq B] [Nonempty B] in
@[simp] lemma mem_leafPins (U : Finset F) (e : F) (v : Var (B := B) U) :
    v ∈ leafPins U e ↔ field U v = e := by
  simp only [leafPins,Finset.mem_filter,Finset.mem_univ,true_and]

lemma card_inter_leaf (U : Finset F) (e : F) (he : e ∉ U)
    (W : Finset (Var (B := B) U)) :
    (W ∩ leafPins U e).card = (Finset.univ.filter (fun j => e ∈ wing U W j)).card := by
  let f : B → Var (B := B) U := fun j => Sum.inr (j,⟨e,he⟩)
  have hi : Function.Injective f := by
    intro j k hjk
    exact congrArg Prod.fst (Sum.inr.inj hjk)
  have hm : W ∩ leafPins U e = (Finset.univ.filter (fun j => e ∈ wing U W j)).image f := by
    ext v
    cases v with
    | inl g =>
      have hge : g.val ≠ e := fun h => he (h ▸ g.property)
      simp only [Finset.mem_inter,mem_leafPins,field,hge,and_false,Finset.mem_image]
      simp [f]
    | inr jg =>
      obtain ⟨j,g⟩ := jg
      simp only [Finset.mem_inter,mem_leafPins,Finset.mem_filter,Finset.mem_univ,true_and,field,
        Finset.mem_image]
      constructor
      · rintro ⟨hv,hge⟩
        have hg : g = (⟨e,he⟩ : {f : F // f ∉ U}) := Subtype.ext hge
        subst g
        exact ⟨j,(mem_wing U W j ⟨e,he⟩).mpr hv,rfl⟩
      · rintro ⟨k,hk,hkv⟩
        have hjg : (k,(⟨e,he⟩ : {f : F // f ∉ U})) = (j,g) := Sum.inr.inj hkv
        have hj : k = j := congrArg Prod.fst hjg
        have hg : (⟨e,he⟩ : {f : F // f ∉ U}) = g := congrArg Prod.snd hjg
        subst k
        subst g
        exact ⟨(mem_wing U W j ⟨e,he⟩).mp hk,rfl⟩
  rw [hm,Finset.card_image_of_injective _ hi]

lemma free_card_leaf (U : Finset F) (e : F) (he : e ∉ U)
    (W : Finset (Var (B := B) U)) :
    ((W \ leafPins U e).card : ℤ) = (W.card : ℤ) - ∑ j : B, if e ∈ wing U W j then (1 : ℤ) else 0 := by
  have hh := Finset.card_sdiff_add_card_inter W (leafPins U e)
  rw [card_inter_leaf U e he] at hh
  have hi : ((Finset.univ.filter (fun j : B => e ∈ wing U W j)).card : ℤ) =
      ∑ j : B, if e ∈ wing U W j then (1 : ℤ) else 0 := by simp
  have hh' : ((W \ leafPins U e).card : ℤ) +
      ((Finset.univ.filter (fun j : B => e ∈ wing U W j)).card : ℤ) = W.card := by exact_mod_cast hh
  rw [hi] at hh'
  omega

omit [DecidableEq R] in
/-- Exact critical excess for the shared unconditioned entries in a leaf count.
Every nonempty selected set is a genuine union of row supports. -/
theorem leaf_critical_gap (P : SparsePattern.Pattern F R) (U : Finset F) (e : F) (he : e ∉ U)
    (budget : ∀ W : Finset F, (min 2 W.card : ℕ) ≤ P.exponent W)
    (supports : ∀ r, 3 ≤ (P.support r).card)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U)
    (J : Finset (Pos (B := B) P.support U)) (hJ : J.Nonempty) :
    1 ≤ (((J.biUnion (rowSupport P.support U)) \ leafPins U e).card : ℤ) -
      ∑ s ∈ J, P.cost (array P.support U s) := by
  let W := J.biUnion (rowSupport P.support U)
  have hl := P.leaf_margin (e := e) (center_subset U W) (wing_disjoint U W)
    budget supports gap (selected_active P.support U supports J hJ)
  rw [star_exponent_eq] at hl
  have hs := selected_cost P U J W (fun s hs => Finset.subset_biUnion_of_mem _ hs)
  have hc := free_card_leaf U e he W
  change 1 ≤ ((W \ leafPins U e).card : ℤ) - _
  omega

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ExtensionMargin.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B : Type*} [Fintype F] [Fintype R] [Fintype B]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [Nonempty B]

abbrev ExtPos (support : R → Finset F) (U : Finset F) (j₀ : B) :=
  {j : B // j ≠ j₀} × {r : R // ¬support r ⊆ U}

def extPos (support : R → Finset F) (U : Finset F) (j₀ : B)
    (s : ExtPos support U j₀) : Pos (B := B) support U := .inr (s.1.val,s.2)

omit [Fintype F] [Fintype R] [Fintype B] [DecidableEq F] [DecidableEq R]
  [DecidableEq B] [Nonempty B] in
lemma extPos_injective (support : R → Finset F) (U : Finset F) (j₀ : B) :
    Function.Injective (extPos support U j₀) := by
  intro s t h
  have hh := Sum.inr.inj h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (congrArg (fun q : B × {r : R // ¬support r ⊆ U} => q.2) hh)

/-- All fields belonging to the specified branch are fixed in an extension. -/
def branchPins (U : Finset F) (j₀ : B) : Finset (Var (B := B) U) :=
  Finset.univ.image (coord U j₀)

omit [Fintype B] [Nonempty B] in
@[simp] lemma mem_branchPins_inl (U : Finset F) (j₀ : B) (f : U) :
    Sum.inl f ∈ branchPins U j₀ := by
  exact Finset.mem_image.mpr ⟨f.val,Finset.mem_univ _,coord_in U j₀ f⟩

omit [Fintype B] [Nonempty B] in
@[simp] lemma mem_branchPins_inr (U : Finset F) (j₀ j : B) (f : {f : F // f ∉ U}) :
    Sum.inr (j,f) ∈ branchPins U j₀ ↔ j = j₀ := by
  constructor
  · intro h
    obtain ⟨g,_,hg⟩ := Finset.mem_image.mp h
    exact (coord_eq_inr U hg).1.symm
  · intro h
    subst j
    exact Finset.mem_image.mpr ⟨f.val,Finset.mem_univ _,coord_out U j₀ f⟩

omit [Nonempty B] in
lemma extension_free_card (U : Finset F) (j₀ : B) (W : Finset (Var (B := B) U)) :
    (W \ branchPins U j₀).card = ∑ j : {j : B // j ≠ j₀}, (wing U W j.val).card := by
  let e : {j : B // j ≠ j₀} × {f : F // f ∉ U} → Var (B := B) U :=
    fun jf => .inr (jf.1.val,jf.2)
  have hi : Function.Injective e := by
    intro a b h
    have hh := Sum.inr.inj h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (congrArg (fun q : B × {f : F // f ∉ U} => q.2) hh)
  let T : Finset ({j : B // j ≠ j₀} × {f : F // f ∉ U}) :=
    Finset.univ.filter (fun jf => e jf ∈ W)
  have he : W \ branchPins U j₀ = T.image e := by
    ext v
    cases v with
    | inl f => simp [T,e]
    | inr jf =>
      obtain ⟨j,f⟩ := jf
      simp only [Finset.mem_sdiff,mem_branchPins_inr,Finset.mem_image]
      constructor
      · rintro ⟨hm,hj⟩
        exact ⟨(⟨j,hj⟩,f),by simpa [T,e] using hm,rfl⟩
      · rintro ⟨⟨k,g⟩,hkg,hh⟩
        have hx : (k.val,g) = (j,f) := Sum.inr.inj hh
        obtain rfl : k.val = j := congrArg Prod.fst hx
        obtain rfl : g = f := congrArg Prod.snd hx
        exact ⟨by simpa [T,e] using hkg,k.property⟩
  rw [he,Finset.card_image_of_injective _ hi]
  have hcard := Finset.sum_card_fiberwise_eq_card_filter (s := T)
    (t := (Finset.univ : Finset {j : B // j ≠ j₀})) (g := Prod.fst)
  simp only [Finset.mem_univ,Finset.filter_true] at hcard
  rw [← hcard]
  apply Finset.sum_congr rfl
  intro j _
  let g : {f : F // f ∉ U} → {j : B // j ≠ j₀} × {f : F // f ∉ U} := fun f => (j,f)
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.snd h
  have hf : T.filter (fun q => q.1 = j) = (Finset.univ.filter (fun f => f.val ∈ wing U W j.val)).image g := by
    ext q
    obtain ⟨k,f⟩ := q
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,T,e]
    simp only [g,Prod.mk.injEq]
    constructor
    · rintro ⟨hm,hkj⟩
      subst k
      exact ⟨f,(mem_wing U W j.val f).mpr hm,rfl,rfl⟩
    · rintro ⟨f',hm,rfl,rfl⟩
      exact ⟨(mem_wing U W j.val f').mp hm,rfl⟩
  rw [hf,Finset.card_image_of_injective _ hg]
  have hj : wing U W j.val = (Finset.univ.filter (fun f : {f : F // f ∉ U} => f.val ∈ wing U W j.val)).image Subtype.val := by
    ext f
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hf
      exact ⟨⟨f,fun h => Finset.disjoint_left.mp (wing_disjoint U W j.val) h hf⟩,hf,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact hg
  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg Finset.card hj.symm)

omit [Fintype F] [Fintype R] [Fintype B] [DecidableEq R] in
lemma extension_active (support : R → Finset F) (U : Finset F) (j₀ : B)
    (J : Finset (ExtPos support U j₀)) (hJ : J.Nonempty) :
    ∃ j : {j : B // j ≠ j₀}, (wing U (J.biUnion (fun s => rowSupport support U (extPos support U j₀ s))) j.val).Nonempty := by
  obtain ⟨⟨j,r⟩,hjr⟩ := hJ
  have hr : ∃ f ∈ support r.val, f ∉ U := by simpa [Finset.subset_iff] using r.property
  obtain ⟨f,hf,hfu⟩ := hr
  refine ⟨j,f,(mem_wing U _ j.val ⟨f,hfu⟩).mpr ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨(j,r),hjr,?_⟩
  exact Finset.mem_image.mpr ⟨f,hf,coord_out U j.val ⟨f,hfu⟩⟩

omit [DecidableEq R] in
lemma extension_selected_cost (P : SparsePattern.Pattern F R) (U : Finset F) (j₀ : B)
    (J : Finset (ExtPos P.support U j₀)) :
    let W := J.biUnion (fun s => rowSupport P.support U (extPos P.support U j₀ s))
    (∑ s ∈ J, P.cost s.2.val) ≤ ∑ j : {j : B // j ≠ j₀}, P.branchCost U U (wing U W j.val) := by
  dsimp only
  let W := J.biUnion (fun s => rowSupport P.support U (extPos P.support U j₀ s))
  have hh : ∀ s ∈ J, P.support s.2.val ⊆ U ∪ wing U W s.1.val := by
    intro s hs
    have he := (support_subset P.support U W (extPos P.support U j₀ s)).mp
      (show rowSupport P.support U (extPos P.support U j₀ s) ⊆ W from Finset.subset_biUnion_of_mem (fun t : ExtPos P.support U j₀ => rowSupport P.support U (extPos P.support U j₀ t)) hs)
    exact he.trans (Finset.union_subset_union_left (center_subset U W))
  calc
    _ = ∑ s ∈ J, if P.support s.2.val ⊆ U ∪ wing U W s.1.val then P.cost s.2.val else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [ite_eq_left (hh s hs)]
    _ ≤ ∑ s : ExtPos P.support U j₀, if P.support s.2.val ⊆ U ∪ wing U W s.1.val then P.cost s.2.val else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intro s _ _; split_ifs; exact P.nonneg _; rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [sum_subtype_ite (fun r => ¬P.support r ⊆ U)
        (fun r => if P.support r ⊆ U ∪ wing U W j.val then P.cost r else 0)]
      change _ = P.branchCost U U (wing U W j.val)
      unfold SparsePattern.Pattern.branchCost
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : P.support r ⊆ U <;> by_cases h' : P.support r ⊆ U ∪ wing U W j.val <;> simp [h,h']

omit [DecidableEq R] in
lemma extension_critical_gap (P : SparsePattern.Pattern F R) (U : Finset F) (j₀ : B)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U)
    (J : Finset (ExtPos P.support U j₀)) (hJ : J.Nonempty) :
    1 ≤ (((J.biUnion (fun s => rowSupport P.support U (extPos P.support U j₀ s))) \ branchPins U j₀).card : ℤ) -
      ∑ s ∈ J, P.cost s.2.val := by
  let W := J.biUnion (fun s => rowSupport P.support U (extPos P.support U j₀ s))
  have hm := P.extension_margin (fun j : {j : B // j ≠ j₀} => wing_disjoint U W j.val)
    (extension_active P.support U j₀ J hJ) gap
  have hs := extension_selected_cost P U j₀ J
  rw [extension_free_card]
  push_cast
  simp only [Finset.sum_sub_distrib] at hm
  change 1 ≤ (∑ x : {j : B // j ≠ j₀}, ((wing U W x.val).card : ℤ)) - ∑ s ∈ J, P.cost s.2.val
  change (∑ s ∈ J, P.cost s.2.val) ≤ ∑ j : {j : B // j ≠ j₀}, P.branchCost U U (wing U W j.val) at hs
  omega

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

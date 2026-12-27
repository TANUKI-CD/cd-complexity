-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.GeometricAction
import OAI.Geometry.HyperbolicGroups.Budget

-- OAI/Geometry/HyperbolicGroups/Random.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators
namespace FiniteLaw
variable {α : Type*} [Fintype α]
/-- Product of the independent Bernoulli trials in the source table model. -/
def bernoulliProduct {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) : FiniteLaw (I → Bool) where
  mass w := ∏ i, if w i then p i else 1 - p i
  nonneg w := Finset.prod_nonneg (fun i _ => by
    split_ifs
    · exact (hp i).1
    · exact sub_nonneg.mpr (hp i).2)
  sum_one := by
    rw [← Fintype.prod_sum (fun i (b : Bool) => if b then p i else 1 - p i)]
    simp

lemma bernoulliProduct_expect_product {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (f : I → Bool → ℝ) :
    (bernoulliProduct p hp).expect (fun w => ∏ i, f i (w i)) =
      ∏ i, ((1 - p i) * f i false + p i * f i true) := by
  unfold expect bernoulliProduct
  simp only
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if b then p i else 1 - p i) * f i b)]
  simp [add_comm]

/-- Probability of simultaneous inclusion for any specified, distinct trials. -/
lemma bernoulliProduct_all {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (s : Finset I) :
    (bernoulliProduct p hp).expect (fun w => if ∀ i ∈ s, w i = true then 1 else 0) =
      ∏ i ∈ s, p i := by
  classical
  have hprod (w : I → Bool) :
      (if ∀ i ∈ s, w i = true then (1 : ℝ) else 0) =
        ∏ i, if i ∈ s → w i = true then (1 : ℝ) else 0 := by
    rw [Fintype.prod_boole]
  rw [show (fun w : I → Bool => if ∀ i ∈ s, w i = true then (1 : ℝ) else 0) =
      (fun w => ∏ i, if i ∈ s → w i = true then (1 : ℝ) else 0) from funext hprod]
  rw [bernoulliProduct_expect_product p hp (fun i b => if i ∈ s → b = true then 1 else 0)]
  calc
    _ = ∏ i, if i ∈ s then p i else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [h]
    _ = ∏ i ∈ s, p i := by simp

/-- Probability, in real rather than ENNReal coordinates, of a finite event. -/
def prob (μ : FiniteLaw α) (E : α → Prop) [DecidablePred E] : ℝ :=
  μ.expect (fun a => if E a then 1 else 0)

lemma prob_nonneg (μ : FiniteLaw α) (E : α → Prop) [DecidablePred E] :
    0 ≤ μ.prob E := by
  unfold prob expect
  exact Finset.sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) (by dsimp only; split_ifs <;> norm_num)

lemma prob_le_one (μ : FiniteLaw α) (E : α → Prop) [DecidablePred E] :
    μ.prob E ≤ 1 := by
  unfold prob expect
  calc
    _ ≤ ∑ a, μ.mass a := by
      apply Finset.sum_le_sum
      intro a _
      dsimp only
      split_ifs <;> simp [μ.nonneg]
    _ = 1 := μ.sum_one

/-- The finite union bound; no independence is assumed here. -/
lemma prob_exists_le {J : Type*} [Fintype J] (μ : FiniteLaw α)
    (E : J → α → Prop) [∀ j, DecidablePred (E j)] :
    μ.prob (fun a => ∃ j, E j a) ≤ ∑ j, μ.prob (E j) := by
  classical
  unfold prob expect
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg a)
  by_cases h : ∃ j, E j a
  · obtain ⟨j, hj⟩ := h
    simp only [show ∃ j, E j a from ⟨j, hj⟩, ↓reduceIte]
    exact (Finset.single_le_sum (f := fun j => if E j a then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)).trans' (by simp [hj])
  · simp only [h, ↓reduceIte]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

end FiniteLaw

namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

/-- Each table has a distinct type, but all its coordinate fields use the same
alphabet. Coinciding numerical values at different fields are permitted. -/
abbrev Entry (support : R → Finset F) := Σ r, (support r → A)

def row (support : R → Finset F) (σ : F → A) (r : R) : Entry (A := A) support :=
  ⟨r, fun j => σ j⟩

omit [Fintype F] [Fintype R] [Fintype A] [DecidableEq F] [DecidableEq R] [DecidableEq A] in
lemma row_injective (support : R → Finset F) (σ : F → A) :
    Function.Injective (row support σ) := by
  intro r s he
  exact congrArg Sigma.fst he

def law (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    FiniteLaw (Entry (A := A) support → Bool) :=
  FiniteLaw.bernoulliProduct (fun e => p e.1) (fun e => hp e.1)

def IsMatch (support : R → Finset F) (w : Entry (A := A) support → Bool)
    (σ : F → A) : Prop := ∀ r, w (row support σ r) = true

instance (support : R → Finset F) (w : Entry (A := A) support → Bool) (σ : F → A) :
    Decidable (IsMatch support w σ) := inferInstanceAs (Decidable (∀ r, w (row support σ r) = true))

omit [Fintype F] in
/-- A master assignment uses exactly one trial of each distinct array. Hence
its inclusion probability is independent of every letter value and collision. -/
theorem prob_isMatch (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (σ : F → A) :
    (law support p hp).prob (fun w => IsMatch support w σ) = ∏ r, p r := by
  classical
  have he (w : Entry (A := A) support → Bool) :
      IsMatch support w σ ↔ ∀ e ∈ Finset.univ.image (row support σ), w e = true := by
    simp [IsMatch]
  simp only [FiniteLaw.prob, he, law]
  rw [FiniteLaw.bernoulliProduct_all]
  rw [Finset.prod_image (fun _ _ _ _ heq => row_injective support σ heq)]
  rfl

/-- The number of master matches for the given finite table instance. -/
def matchCount (support : R → Finset F) (w : Entry (A := A) support → Bool) : ℕ :=
  (Finset.univ.filter (IsMatch support w)).card

/-- Exact first moment. No asymptotic approximation or injectivity restriction
on a match is involved, as in source Equation `sample:eq-master-mean`. -/
theorem expect_matchCount (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    (law (A := A) support p hp).expect (fun w => (matchCount support w : ℝ)) =
      (Fintype.card A : ℝ) ^ Fintype.card F * ∏ r, p r := by
  classical
  have he (w : Entry (A := A) support → Bool) :
      (matchCount support w : ℝ) = ∑ σ : F → A, if IsMatch support w σ then 1 else 0 := by
    simp [matchCount]
  simp_rw [he]
  unfold FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ : F → A, (∏ r, p r) := by
      apply Finset.sum_congr rfl
      intro σ _
      exact prob_isMatch support p hp σ
    _ = _ := by simp

end TableModel
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators
namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

/-- The common entries of two master assignments, counted by array type. -/
def overlapRows (support : R → Finset F) (σ τ : F → A) : Finset R :=
  Finset.univ.filter (fun r => row support σ r = row support τ r)

omit [Fintype F] [Fintype A] [DecidableEq F] in
lemma overlap_image (support : R → Finset F) (σ τ : F → A) :
    (Finset.univ.image (row support σ)) ∩ (Finset.univ.image (row support τ)) =
      (overlapRows support σ τ).image (row support σ) := by
  classical
  ext e
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
    overlapRows, Finset.mem_filter]
  constructor
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    have hrs : r = s := congrArg Sigma.fst (hr.trans hs.symm)
    subst s
    exact ⟨r, hr.trans hs.symm, hr⟩
  · rintro ⟨r, he, hr⟩
    exact ⟨⟨r, hr⟩, ⟨r, he.symm.trans hr⟩⟩

omit [Fintype F] in
/-- Exact joint-inclusion identity, retaining the recoverable cost of every
shared entry. Different fields with equal numerical values are not identified. -/
theorem prob_pair_mul_overlap (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (σ τ : F → A) :
    (law support p hp).prob (fun w => IsMatch support w σ ∧ IsMatch support w τ) *
      (∏ r ∈ overlapRows support σ τ, p r) = (∏ r, p r) ^ 2 := by
  classical
  have he (w : Entry (A := A) support → Bool) :
      (IsMatch support w σ ∧ IsMatch support w τ) ↔
      ∀ e ∈ Finset.univ.image (row support σ) ∪ Finset.univ.image (row support τ),
        w e = true := by
    simp only [IsMatch, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hσ, hτ⟩ e (⟨r, hr⟩ | ⟨r, hr⟩)
      · simpa only [← hr] using hσ r
      · simpa only [← hr] using hτ r
    · intro hh
      exact ⟨fun r => hh _ (Or.inl ⟨r, rfl⟩), fun r => hh _ (Or.inr ⟨r, rfl⟩)⟩
  simp only [FiniteLaw.prob, he, law]
  rw [FiniteLaw.bernoulliProduct_all]
  have hov : (∏ e ∈ (Finset.univ.image (row support σ)) ∩
      (Finset.univ.image (row support τ)), p e.1) =
      ∏ r ∈ overlapRows support σ τ, p r := by
    rw [overlap_image, Finset.prod_image (fun _ _ _ _ h => row_injective support σ h)]
    rfl
  rw [← hov, Finset.prod_union_inter,
    Finset.prod_image (fun _ _ _ _ h => row_injective support σ h),
    Finset.prod_image (fun _ _ _ _ h => row_injective support τ h)]
  simp [row, pow_two]

omit [Fintype F] in
/-- Inclusion ratio agrees exactly with the product of reciprocal shared-entry
probabilities. Positivity is retained, rather than silently cancelling zero. -/
theorem prob_pair (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r) (σ τ : F → A) :
    (law support p hp).prob (fun w => IsMatch support w σ ∧ IsMatch support w τ) =
      (∏ r, p r) ^ 2 / (∏ r ∈ overlapRows support σ τ, p r) := by
  apply (eq_div_iff (ne_of_gt (Finset.prod_pos (fun r _ => hpos r)))).mpr
  exact prob_pair_mul_overlap support p hp σ τ

/-- Turning the square of the match count into ordered pairs is exact for every
finite table instance. -/
theorem expect_matchCount_sq (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    (law (A := A) support p hp).expect (fun w => (matchCount support w : ℝ) ^ 2) =
      ∑ σ : F → A, ∑ τ : F → A,
        (law support p hp).prob (fun w => IsMatch support w σ ∧ IsMatch support w τ) := by
  classical
  have hc (w : Entry (A := A) support → Bool) :
      (matchCount support w : ℝ) ^ 2 =
      ∑ σ : F → A, ∑ τ : F → A, if IsMatch support w σ ∧ IsMatch support w τ then 1 else 0 := by
    have hcount : (matchCount support w : ℝ) =
        ∑ σ : F → A, if IsMatch support w σ then 1 else 0 := by simp [matchCount]
    rw [hcount, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hσ : IsMatch support w σ <;> by_cases hτ : IsMatch support w τ <;> simp [hσ, hτ]
  simp_rw [hc]
  unfold FiniteLaw.prob FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]

end TableModel
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators
namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

/-- Coincidence counting uses equality only within each coordinate field;
the letters in other fields range independently over the very same alphabet. -/
lemma sum_coincidence (σ : F → A) (W : Finset F) :
    (∑ τ : F → A, if ∀ i ∈ W, τ i = σ i then (1 : ℝ) else 0) =
      (Fintype.card A : ℝ) ^ (Fintype.card F - W.card) := by
  classical
  have he (τ : F → A) :
      (if ∀ i ∈ W, τ i = σ i then (1 : ℝ) else 0) =
      ∏ i, if i ∈ W → τ i = σ i then (1 : ℝ) else 0 := by
    rw [Fintype.prod_boole]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun i (a : A) => if i ∈ W → a = σ i then (1 : ℝ) else 0)]
  calc
    _ = ∏ i : F, if i ∈ W then (1 : ℝ) else Fintype.card A := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ W <;> simp [hi]
    _ = _ := by
      rw [Finset.prod_ite]
      simp [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ W)]

omit [Fintype F] [Fintype R] [Fintype A] [DecidableEq F] [DecidableEq R] [DecidableEq A] in
lemma row_eq_iff (support : R → Finset F) (σ τ : F → A) (r : R) :
    row support σ r = row support τ r ↔ ∀ i ∈ support r, σ i = τ i := by
  classical
  simp only [row, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  constructor
  · intro he i hi
    exact congrFun he ⟨i, hi⟩
  · intro he
    exact funext fun i => he i i.property

omit [Fintype F] [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A] in
lemma rows_eq_iff (support : R → Finset F) (σ τ : F → A) (J : Finset R) :
    (∀ r ∈ J, row support σ r = row support τ r) ↔
      ∀ i ∈ J.biUnion support, σ i = τ i := by
  classical
  simp only [row_eq_iff, Finset.mem_biUnion]
  constructor
  · rintro hh i ⟨r, hr, hi⟩
    exact hh r hr i hi
  · intro hh r hr i hi
    exact hh i ⟨r, hr, hi⟩

omit [Fintype A] in
/-- Exact expansion of the pair-inclusion ratio by subsets of the shared
row types. This form permits counting prescribed coordinate equalities rather
than making an incorrect disjoint-domain assumption. -/
lemma inverse_overlap_expansion (support : R → Finset F) (p : R → ℝ)
    (σ τ : F → A) :
    (∏ r ∈ overlapRows support σ τ, p r)⁻¹ =
      ∑ J : Finset R, if ∀ i ∈ J.biUnion support, σ i = τ i then
        ∏ r ∈ J, ((p r)⁻¹ - 1) else 0 := by
  classical
  calc
    _ = ∏ r : R, (1 + if row support σ r = row support τ r then (p r)⁻¹ - 1 else 0) := by
      rw [← Finset.prod_inv_distrib]
      simp only [overlapRows, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro r _
      split_ifs <;> ring
    _ = ∑ J ∈ (Finset.univ : Finset R).powerset,
        ∏ r ∈ J, if row support σ r = row support τ r then (p r)⁻¹ - 1 else 0 := by
      rw [Finset.prod_one_add]
    _ = _ := by
      simp only [Finset.powerset_univ]
      apply Finset.sum_congr rfl
      intro J _
      simp only [← rows_eq_iff]
      by_cases hh : ∀ r ∈ J, row support σ r = row support τ r
      · rw [ite_eq_left hh]
        exact Finset.prod_congr rfl fun r hr => ite_eq_left (hh r hr)
      · simp only [hh, ↓reduceIte]
        push Not at hh
        obtain ⟨r, hr, he⟩ := hh
        exact Finset.prod_eq_zero hr (by simp [he])

/-- Summing the exact overlap identity over the second assignment. -/
lemma sum_inverse_overlap (support : R → Finset F) (p : R → ℝ) (σ : F → A) :
    (∑ τ : F → A, (∏ r ∈ overlapRows support σ τ, p r)⁻¹) =
      ∑ J : Finset R, (Fintype.card A : ℝ) ^ (Fintype.card F - (J.biUnion support).card) *
        ∏ r ∈ J, ((p r)⁻¹ - 1) := by
  classical
  simp_rw [inverse_overlap_expansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [← sum_coincidence σ (J.biUnion support), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro τ _
  have hh : (∀ i ∈ J.biUnion support, σ i = τ i) ↔
      ∀ i ∈ J.biUnion support, τ i = σ i := by simp only [eq_comm]
  simp only [hh]
  split_ifs <;> simp

end TableModel
end HyperbolicObstruction
end
end
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Moment.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α : Type*} [Fintype α]

def variance (μ : FiniteLaw α) (f : α → ℝ) : ℝ :=
  μ.expect (fun a => (f a - μ.expect f) ^ 2)

lemma variance_nonneg (μ : FiniteLaw α) (f : α → ℝ) : 0 ≤ μ.variance f :=
  μ.expect_nonneg (fun _ => sq_nonneg _)

lemma variance_eq (μ : FiniteLaw α) (f : α → ℝ) :
    μ.variance f = μ.expect (fun a => f a ^ 2) - μ.expect f ^ 2 := by
  unfold variance
  simp_rw [sub_sq, show ∀ a, 2 * f a * μ.expect f = (2 * μ.expect f) * f a by intro a; ring]
  rw [μ.expect_add, μ.expect_sub, μ.expect_mul, μ.expect_const]
  ring

lemma expect_abs_sub_le (μ : FiniteLaw α) (f : α → ℝ) :
    μ.expect (fun a => |f a - μ.expect f|) ≤ Real.sqrt (μ.variance f) := by
  simpa only [sq_abs, variance] using μ.expect_le_sqrt (fun a => |f a - μ.expect f|)

lemma markov (μ : FiniteLaw α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) {c : ℝ}
    (hc : 0 < c) : μ.prob (fun a => c ≤ f a) ≤ μ.expect f / c := by
  classical
  apply (le_div_iff₀ hc).mpr
  rw [prob]
  calc
    _ = μ.expect (fun a => c * if c ≤ f a then 1 else 0) := by
      rw [μ.expect_mul]; ring
    _ ≤ μ.expect f := μ.expect_mono fun a => by
      split_ifs with h <;> simp_all

lemma chebyshev (μ : FiniteLaw α) (f : α → ℝ) {c : ℝ} (hc : 0 < c) :
    μ.prob (fun a => c ≤ |f a - μ.expect f|) ≤ μ.variance f / c ^ 2 := by
  classical
  have he (a : α) : c ≤ |f a - μ.expect f| ↔ c ^ 2 ≤ (f a - μ.expect f) ^ 2 := by
    rw [← sq_abs (f a - μ.expect f)]
    exact (sq_le_sq₀ hc.le (abs_nonneg _)).symm
  simp_rw [he]
  exact μ.markov _ (fun _ => sq_nonneg _) (sq_pos_of_pos hc)

end FiniteLaw

namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

def candidateCount (support : R → Finset F) (C : Finset (F → A))
    (w : Entry (A := A) support → Bool) : ℕ := (C.filter (IsMatch support w)).card

omit [Fintype F] in
lemma expect_candidateCount (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (C : Finset (F → A)) :
    (law support p hp).expect (fun w => (candidateCount support C w : ℝ)) =
      C.card * ∏ r, p r := by
  classical
  have he (w : Entry (A := A) support → Bool) :
      (candidateCount support C w : ℝ) = ∑ σ ∈ C, if IsMatch support w σ then 1 else 0 := by
    simp [candidateCount]
  simp_rw [he]
  unfold FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ ∈ C, (∏ r, p r) := by
      apply Finset.sum_congr rfl
      intro σ _
      exact prob_isMatch support p hp σ
    _ = _ := by simp

omit [Fintype F] in
lemma expect_candidateCount_sq (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (C : Finset (F → A)) :
    (law support p hp).expect (fun w => (candidateCount support C w : ℝ) ^ 2) =
      ∑ σ ∈ C, ∑ τ ∈ C,
        (law support p hp).prob (fun w => IsMatch support w σ ∧ IsMatch support w τ) := by
  classical
  have hc (w : Entry (A := A) support → Bool) :
      (candidateCount support C w : ℝ) ^ 2 =
      ∑ σ ∈ C, ∑ τ ∈ C, if IsMatch support w σ ∧ IsMatch support w τ then 1 else 0 := by
    have hcount : (candidateCount support C w : ℝ) =
        ∑ σ ∈ C, if IsMatch support w σ then 1 else 0 := by simp [candidateCount]
    rw [hcount, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hσ : IsMatch support w σ <;> by_cases hτ : IsMatch support w τ <;> simp [hσ, hτ]
  simp_rw [hc]
  unfold FiniteLaw.prob FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]

/-- Arbitrary fixed named fields, not pairwise-distinct numerical letters. -/
def pinCandidates (P : Finset F) (ξ : F → A) : Finset (F → A) :=
  Finset.univ.filter (fun σ => ∀ i ∈ P, σ i = ξ i)

lemma card_pinCandidates (P : Finset F) (ξ : F → A) :
    ((pinCandidates P ξ).card : ℝ) = (Fintype.card A : ℝ) ^ (Fintype.card F - P.card) := by
  rw [← sum_coincidence ξ P]
  simp [pinCandidates]

lemma sum_pin_coincidence (P W : Finset F) {σ ξ : F → A}
    (hσ : σ ∈ pinCandidates P ξ) :
    (∑ τ ∈ pinCandidates P ξ, if ∀ i ∈ W, σ i = τ i then (1 : ℝ) else 0) =
      (Fintype.card A : ℝ) ^ (Fintype.card F - (W ∪ P).card) := by
  classical
  have hp := (Finset.mem_filter.mp hσ).2
  rw [← sum_coincidence σ (W ∪ P)]
  unfold pinCandidates
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro τ _
  have he : (∀ i ∈ P, τ i = ξ i) ∧ (∀ i ∈ W, σ i = τ i) ↔
      ∀ i ∈ W ∪ P, τ i = σ i := by
    constructor
    · rintro ⟨h1,h2⟩ i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact (h2 i hi).symm
      · exact (h1 i hi).trans (hp i hi).symm
    · intro h
      exact ⟨fun i hi => (h i (Finset.mem_union_right W hi)).trans (hp i hi),
        fun i hi => (h i (Finset.mem_union_left P hi)).symm⟩
  rw [← ite_and]
  simp only [he]

lemma sum_pin_inverse_overlap (support : R → Finset F) (p : R → ℝ)
    (P : Finset F) {σ ξ : F → A} (hσ : σ ∈ pinCandidates P ξ) :
    (∑ τ ∈ pinCandidates P ξ, (∏ r ∈ overlapRows support σ τ, p r)⁻¹) =
      ∑ J : Finset R, (Fintype.card A : ℝ) ^
        (Fintype.card F - (J.biUnion support ∪ P).card) *
        ∏ r ∈ J, ((p r)⁻¹ - 1) := by
  classical
  simp_rw [inverse_overlap_expansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [← sum_pin_coincidence P (J.biUnion support) hσ, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro τ _
  split_ifs <;> simp_all

/-- Exact second moment, uniform in all pinned values. -/
lemma expect_pinCount_sq (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r)
    (P : Finset F) (ξ : F → A) :
    (law support p hp).expect (fun w => (candidateCount support (pinCandidates P ξ) w : ℝ) ^ 2) =
      (∏ r, p r) ^ 2 * (Fintype.card A : ℝ) ^ (Fintype.card F - P.card) *
      ∑ J : Finset R, (Fintype.card A : ℝ) ^
        (Fintype.card F - (J.biUnion support ∪ P).card) *
        ∏ r ∈ J, ((p r)⁻¹ - 1) := by
  classical
  rw [expect_candidateCount_sq]
  simp_rw [prob_pair support p hp hpos, div_eq_mul_inv, ← Finset.mul_sum]
  calc
    _ = (∏ r, p r) ^ 2 * ∑ σ ∈ pinCandidates P ξ,
        ∑ J : Finset R, (Fintype.card A : ℝ) ^
          (Fintype.card F - (J.biUnion support ∪ P).card) *
          ∏ r ∈ J, ((p r)⁻¹ - 1) := by
      congr 1
      apply Finset.sum_congr rfl
      intro σ hσ
      exact sum_pin_inverse_overlap support p P hσ
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_pinCandidates]; ring

/-- Every nonempty row overlap, and only those overlaps, contributes to variance. -/
lemma variance_pinCount (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r)
    (P : Finset F) (ξ : F → A) :
    (law support p hp).variance (fun w => (candidateCount support (pinCandidates P ξ) w : ℝ)) =
      (∏ r, p r) ^ 2 * (Fintype.card A : ℝ) ^ (Fintype.card F - P.card) *
      ∑ J ∈ (Finset.univ : Finset (Finset R)).erase ∅, (Fintype.card A : ℝ) ^
        (Fintype.card F - (J.biUnion support ∪ P).card) *
        ∏ r ∈ J, ((p r)⁻¹ - 1) := by
  rw [FiniteLaw.variance_eq, expect_pinCount_sq support p hp hpos,
    expect_candidateCount, card_pinCandidates]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset R))]
  simp only [Finset.biUnion_empty, Finset.empty_union, Finset.prod_empty, mul_one]
  ring

end TableModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/GenericTable.lean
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

/-- Row positions of a candidate may belong to the same array. Actual trials,
not row positions, are the independent Bernoulli variables. -/
def Present (row : (V → A) → S → I) (w : I → Bool) (σ : V → A) : Prop :=
  ∀ s, w (row σ s) = true

instance (row : (V → A) → S → I) (w : I → Bool) (σ : V → A) :
    Decidable (Present row w σ) := inferInstanceAs (Decidable (∀ position, w (row σ position) = true))

def count (row : (V → A) → S → I) (C : Finset (V → A)) (w : I → Bool) : ℕ :=
  (C.filter (Present row w)).card

def shared (row : (V → A) → S → I) (σ τ : V → A) : Finset S :=
  Finset.univ.filter (fun s => ∃ r, row τ s = row σ r)

omit [Fintype V] [Fintype I] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma shared_image (row : (V → A) → S → I) (σ τ : V → A) :
    (Finset.univ.image (row σ)) ∩ (Finset.univ.image (row τ)) =
      (shared row σ τ).image (row τ) := by
  classical
  ext i
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
    shared, Finset.mem_filter]
  constructor
  · rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
    exact ⟨s, ⟨r, hs.trans hr.symm⟩, hs⟩
  · rintro ⟨s, ⟨r,he⟩,hs⟩
    exact ⟨⟨r, he.symm.trans hs⟩,⟨s,hs⟩⟩

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma prob_present (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (σ : V → A)
    (hi : Function.Injective (row σ)) :
    (FiniteLaw.bernoulliProduct p hp).prob (fun w => Present row w σ) =
      ∏ s, p (row σ s) := by
  classical
  have he (w : I → Bool) : Present row w σ ↔
      ∀ i ∈ Finset.univ.image (row σ), w i = true := by
    simp [Present]
  simp only [FiniteLaw.prob, he]
  rw [FiniteLaw.bernoulliProduct_all,
    Finset.prod_image (fun _ _ _ _ h => hi h)]

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma prob_pair (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (σ τ : V → A)
    (hσ : Function.Injective (row σ)) (hτ : Function.Injective (row τ))
    (hpos : ∀ s, 0 < p (row τ s)) :
    (FiniteLaw.bernoulliProduct p hp).prob (fun w => Present row w σ ∧ Present row w τ) =
      (∏ s, p (row σ s)) * (∏ s, p (row τ s)) *
        (∏ s ∈ shared row σ τ, p (row τ s))⁻¹ := by
  classical
  have he (w : I → Bool) : Present row w σ ∧ Present row w τ ↔
      ∀ i ∈ Finset.univ.image (row σ) ∪ Finset.univ.image (row τ), w i = true := by
    simp only [Present, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hσ, hτ⟩ i (⟨r, hr⟩ | ⟨r, hr⟩)
      · simpa only [← hr] using hσ r
      · simpa only [← hr] using hτ r
    · intro hh
      exact ⟨fun r => hh _ (Or.inl ⟨r, rfl⟩), fun r => hh _ (Or.inr ⟨r, rfl⟩)⟩
  have hov : (∏ i ∈ (Finset.univ.image (row σ)) ∩ (Finset.univ.image (row τ)), p i) =
      ∏ s ∈ shared row σ τ, p (row τ s) := by
    rw [shared_image, Finset.prod_image (fun _ _ _ _ h => hτ h)]
  have hne : (∏ s ∈ shared row σ τ, p (row τ s)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun s _ => hpos s))
  apply (eq_mul_inv_iff_mul_eq₀ hne).mpr
  simp only [FiniteLaw.prob, he]
  rw [FiniteLaw.bernoulliProduct_all, ← hov, Finset.prod_union_inter,
    Finset.prod_image (fun _ _ _ _ h => hσ h),
    Finset.prod_image (fun _ _ _ _ h => hτ h)]

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma expect_count (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (C : Finset (V → A))
    (hi : ∀ σ ∈ C, Function.Injective (row σ)) (q : S → ℝ)
    (hq : ∀ σ ∈ C, ∀ s, p (row σ s) = q s) :
    (FiniteLaw.bernoulliProduct p hp).expect (fun w => (count row C w : ℝ)) =
      C.card * ∏ s, q s := by
  classical
  have he (w : I → Bool) : (count row C w : ℝ) =
      ∑ σ ∈ C, if Present row w σ then 1 else 0 := by simp [count]
  simp_rw [he]
  unfold FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ ∈ C, ∏ s, q s := by
      apply Finset.sum_congr rfl
      intro σ hσ
      change (FiniteLaw.bernoulliProduct p hp).prob _ = _
      rw [prob_present row p hp σ (hi σ hσ)]
      simp_rw [hq σ hσ]
    _ = _ := by simp

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma variance_count (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (C : Finset (V → A))
    (hi : ∀ σ ∈ C, Function.Injective (row σ)) (q : S → ℝ) (hpos : ∀ s, 0 < q s)
    (hq : ∀ σ ∈ C, ∀ s, p (row σ s) = q s) :
    (FiniteLaw.bernoulliProduct p hp).variance (fun w => (count row C w : ℝ)) =
      (∏ s, q s) ^ 2 * ∑ σ ∈ C, ∑ τ ∈ C, ((∏ s ∈ shared row σ τ, q s)⁻¹ - 1) := by
  classical
  have hc (w : I → Bool) : (count row C w : ℝ) ^ 2 =
      ∑ σ ∈ C, ∑ τ ∈ C, if Present row w σ ∧ Present row w τ then 1 else 0 := by
    have hc : (count row C w : ℝ) = ∑ σ ∈ C, if Present row w σ then 1 else 0 := by simp [count]
    rw [hc, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hσ : Present row w σ <;> by_cases hτ : Present row w τ <;> simp [hσ,hτ]
  have hs : (FiniteLaw.bernoulliProduct p hp).expect (fun w => (count row C w : ℝ) ^ 2) =
      (∏ s, q s) ^ 2 * ∑ σ ∈ C, ∑ τ ∈ C, (∏ s ∈ shared row σ τ, q s)⁻¹ := by
    simp_rw [hc]
    unfold FiniteLaw.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ hτ
    change (FiniteLaw.bernoulliProduct p hp).prob _ = _
    rw [prob_pair row p hp σ τ (hi σ hσ) (hi τ hτ)
      (fun s => by rw [hq τ hτ]; exact hpos s)]
    simp_rw [hq σ hσ, hq τ hτ]
    ring
  rw [FiniteLaw.variance_eq, hs, expect_count row p hp C hi q hq]
  simp_rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- A fixed, finite overcount of all nonempty matching types. Types with
incompatible coordinate constraints simply have zero realizations. -/
abbrev OverlapType (S : Type*) [Fintype S] := {J : Finset S // J.Nonempty} × (S → S)

def OverlapEvent (row : (V → A) → S → I) (σ τ : V → A) (o : OverlapType S) : Prop :=
  ∀ s ∈ o.1.val, row τ s = row σ (o.2 s)

instance (row : (V → A) → S → I) (σ τ : V → A) (o : OverlapType S) :
    Decidable (OverlapEvent row σ τ o) := inferInstanceAs (Decidable (∀ s ∈ o.1.val, _))

omit [Fintype V] [Fintype I] [Fintype A] [DecidableEq V] [DecidableEq A] in
lemma inverse_overlap_le (row : (V → A) → S → I) (σ τ : V → A)
    (q : S → ℝ) (hq : ∀ s, 0 < q s) :
    (∏ s ∈ shared row σ τ, q s)⁻¹ - 1 ≤
      ∑ o : OverlapType S, if OverlapEvent row σ τ o then (∏ s ∈ o.1.val, q s)⁻¹ else 0 := by
  classical
  have hn (o : OverlapType S) :
      0 ≤ if OverlapEvent row σ τ o then (∏ s ∈ o.1.val, q s)⁻¹ else 0 := by
    split_ifs
    · exact inv_nonneg.mpr (Finset.prod_nonneg fun s _ => (hq s).le)
    · norm_num
  by_cases he : (shared row σ τ).Nonempty
  · let f (s : S) : S := if hs : ∃ r, row τ s = row σ r then Classical.choose hs else s
    let o : OverlapType S := (⟨shared row σ τ, he⟩, f)
    have ho : OverlapEvent row σ τ o := by
      intro s hs
      have hh : ∃ r, row τ s = row σ r := (Finset.mem_filter.mp hs).2
      exact by simpa [o,f,hh] using Classical.choose_spec hh
    have hsingle := Finset.single_le_sum (fun o _ => hn o) (Finset.mem_univ o)
    simp only [ho, ↓reduceIte] at hsingle
    exact (sub_le_self _ zero_le_one).trans hsingle
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp only [Finset.prod_empty, inv_one, sub_self]
    exact Finset.sum_nonneg fun o _ => hn o

omit [Fintype I] in
/-- Once one admissible second assignment is fixed, every other realization of
an overlap type agrees with it on the union of the selected row supports. This
is a counting fact, not an independence claim about different coordinate fields. -/
lemma overlap_assignment_count (row : (V → A) → S → I) (support : S → Finset V)
    (read : ∀ σ τ s, row σ s = row τ s → ∀ v ∈ support s, σ v = τ v)
    (C : Finset (V → A)) (σ : V → A) (o : OverlapType S) :
    (∑ τ ∈ C, if OverlapEvent row σ τ o then (1 : ℝ) else 0) ≤
      (Fintype.card A : ℝ) ^ (Fintype.card V - (o.1.val.biUnion support).card) := by
  classical
  by_cases he : ∃ τ ∈ C, OverlapEvent row σ τ o
  · obtain ⟨τ₀,hτ₀,he₀⟩ := he
    rw [← TableModel.sum_coincidence τ₀ (o.1.val.biUnion support)]
    calc
      _ ≤ ∑ τ ∈ C, if ∀ v ∈ o.1.val.biUnion support, τ v = τ₀ v then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro τ _
        by_cases hh : OverlapEvent row σ τ o
        · have hread : ∀ v ∈ o.1.val.biUnion support, τ v = τ₀ v := by
            intro v hv
            obtain ⟨s,hs,hv⟩ := Finset.mem_biUnion.mp hv
            exact read τ τ₀ s ((hh s hs).trans (he₀ s hs).symm) v hv
          rw [ite_eq_left hh, ite_eq_left hread]
        · simp only [hh, ↓reduceIte]
          split_ifs <;> norm_num
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        (fun _ _ _ => by split_ifs <;> norm_num)
  · have hz : ∀ τ ∈ C, ¬OverlapEvent row σ τ o := by simpa using he
    simp only [Finset.sum_eq_zero (fun τ hτ => ite_eq_right (hz τ hτ))]
    positivity

end BernoulliCandidates
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/StarModel.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B A : Type*} [DecidableEq F]

/-- Actual amalgamated fields: one copy in U, one copy per branch outside U. -/
abbrev Var (U : Finset F) := U ⊕ (B × {f : F // f ∉ U})

/-- Actual amalgamated row positions; all positions still refer to the original
arrays, not to newly independent copies of an array. -/
abbrev Pos (support : R → Finset F) (U : Finset F) :=
  {r : R // support r ⊆ U} ⊕ (B × {r : R // ¬support r ⊆ U})

def coord (U : Finset F) (j : B) (f : F) : Var (B := B) U :=
  if h : f ∈ U then Sum.inl ⟨f,h⟩ else Sum.inr (j,⟨f,h⟩)

def field (U : Finset F) : Var (B := B) U → F
  | .inl f => f.val
  | .inr jf => jf.2.val

@[simp] lemma field_coord (U : Finset F) (j : B) (f : F) : field U (coord U j f) = f := by
  unfold coord
  split_ifs <;> rfl

lemma coord_injective (U : Finset F) (j : B) : Function.Injective (coord U j) := by
  intro f g h
  simpa using congrArg (field U) h

@[simp] lemma coord_in (U : Finset F) (j : B) (f : U) :
    coord U j f.val = Sum.inl f := by simp [coord, f.property]

@[simp] lemma coord_out (U : Finset F) (j : B) (f : {f : F // f ∉ U}) :
    coord U j f.val = Sum.inr (j,f) := by simp [coord, f.property]

def array (support : R → Finset F) (U : Finset F) : Pos (B := B) support U → R
  | .inl r => r.val
  | .inr jr => jr.2.val

def branch [Nonempty B] (support : R → Finset F) (U : Finset F) : Pos (B := B) support U → B
  | .inl _ => Classical.choice inferInstance
  | .inr jr => jr.1

def row [Nonempty B] (support : R → Finset F) (U : Finset F)
    (σ : Var (B := B) U → A) (s : Pos (B := B) support U) : TableModel.Entry (A := A) support :=
  ⟨array support U s, fun f => σ (coord U (branch support U s) f.val)⟩

def rowSupport [Nonempty B] [DecidableEq B] (support : R → Finset F) (U : Finset F)
    (s : Pos (B := B) support U) : Finset (Var (B := B) U) :=
  (support (array support U s)).image (coord U (branch support U s))

lemma read_row [Nonempty B] [DecidableEq B] (support : R → Finset F) (U : Finset F)
    (σ τ : Var (B := B) U → A) (s : Pos (B := B) support U)
    (h : row support U σ s = row support U τ s) :
    ∀ v ∈ rowSupport support U s, σ v = τ v := by
  intro v hv
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
  have he : (fun f : support (array support U s) => σ (coord U (branch support U s) f.val)) =
      (fun f : support (array support U s) => τ (coord U (branch support U s) f.val)) := by
    exact eq_of_heq (Sigma.mk.inj h).2
  exact congrFun he ⟨f,hf⟩

/-- The only injectivity imposed is within one field across branches. -/
def InjectiveFields (U : Finset F) (σ : Var (B := B) U → A) : Prop :=
  ∀ f : {f : F // f ∉ U}, Function.Injective (fun j => σ (Sum.inr (j,f)))

instance [Fintype F] [Fintype B] [DecidableEq B] [DecidableEq A]
    (U : Finset F) (σ : Var (B := B) U → A) : Decidable (InjectiveFields U σ) :=
  inferInstanceAs (Decidable (∀ field : {f : F // f ∉ U}, ∀ branch other,
    σ (Sum.inr (branch, field)) = σ (Sum.inr (other, field)) → branch = other))

lemma row_injective [Nonempty B] (support : R → Finset F) (U : Finset F)
    (σ : Var (B := B) U → A) (hσ : InjectiveFields U σ) :
    Function.Injective (row support U σ) := by
  intro s t he
  have ha : array support U s = array support U t := congrArg Sigma.fst he
  cases s with
  | inl r =>
    cases t with
    | inl q => exact congrArg Sum.inl (Subtype.ext ha)
    | inr jq => exact False.elim (jq.2.property ((show r.val = jq.2.val from ha) ▸ r.property))
  | inr jr =>
    cases t with
    | inl q => exact False.elim (jr.2.property ((show q.val = jr.2.val from ha.symm) ▸ q.property))
    | inr kq =>
      obtain ⟨j,r⟩ := jr
      obtain ⟨k,q⟩ := kq
      have hrq : r = q := Subtype.ext ha
      subst q
      have hf : ∃ f ∈ support r.val, f ∉ U := by simpa [Finset.subset_iff] using r.property
      obtain ⟨f,hf,hfu⟩ := hf
      have he' : (fun f : support r.val => σ (coord U j f.val)) =
          (fun f : support r.val => σ (coord U k f.val)) := eq_of_heq (Sigma.mk.inj he).2
      have hk := congrFun he' ⟨f,hf⟩
      have hjk : j = k := hσ ⟨f,hfu⟩ (by simpa [coord,hfu] using hk)
      subst k
      rfl

/-- Every actual branch is a master match exactly when every amalgamated row
trial is present. This identity permits the later coupling on actual matches. -/
lemma present_iff [Nonempty B] (support : R → Finset F) (U : Finset F)
    (σ : Var (B := B) U → A) (w : TableModel.Entry (A := A) support → Bool) :
    BernoulliCandidates.Present (row support U) w σ ↔
      ∀ j : B, TableModel.IsMatch support w (fun f => σ (coord U j f)) := by
  constructor
  · intro h j r
    by_cases hr : support r ⊆ U
    · have he : row support U σ (Sum.inl ⟨r,hr⟩) =
          TableModel.row support (fun f => σ (coord U j f)) r := by
        dsimp [row,TableModel.row,array,branch]
        congr 1
        funext f
        simp [coord,hr f.property]
      rw [← he]
      exact h _
    · exact h (Sum.inr (j,⟨r,hr⟩))
  · intro h s
    exact h (branch support U s) (array support U s)

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Conditioning.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {I : Type*} [DecidableEq I]

def joinTables (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool) : I → Bool :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)).symm (a,b)

@[simp] lemma joinTables_in (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool)
    (i : S) : joinTables S a b i.val = a i := by
  simp [joinTables,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]

@[simp] lemma joinTables_out (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool)
    (i : {i : I // i ∉ S}) : joinTables S a b i.val = b i := by
  simp [joinTables,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]

variable [Fintype I]

lemma bernoulliProduct_mass_join (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool) :
    (bernoulliProduct p hp).mass (joinTables S a b) =
      (bernoulliProduct (fun i : S => p i.val) (fun i => hp i.val)).mass a *
      (bernoulliProduct (fun i : {i : I // i ∉ S} => p i.val) (fun i => hp i.val)).mass b := by
  change (∏ i, if joinTables S a b i then p i else 1 - p i) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [joinTables_in,joinTables_out,bernoulliProduct]
  congr 1
  apply Finset.prod_congr (by ext; simp)
  intros
  rfl

lemma bernoulliProduct_expect_split (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset I) (f : (I → Bool) → ℝ) :
    (bernoulliProduct p hp).expect f =
      (bernoulliProduct (fun i : S => p i.val) (fun i => hp i.val)).expect (fun a =>
        (bernoulliProduct (fun i : {i : I // i ∉ S} => p i.val) (fun i => hp i.val)).expect
          (fun b => f (joinTables S a b))) := by
  unfold expect
  rw [← (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)).symm.sum_comp
    (fun w => (bernoulliProduct p hp).mass w * f w),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change (bernoulliProduct p hp).mass (joinTables S a b) * f (joinTables S a b) = _
  rw [bernoulliProduct_mass_join]
  ring

/-- Exact independence of an arbitrary outside-trial statistic from the event
that every trial in S is present. -/
theorem bernoulliProduct_event_mul (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset I) (f : (I → Bool) → ℝ)
    (depends : ∀ w z, (∀ i, i ∉ S → w i = z i) → f w = f z) :
    (bernoulliProduct p hp).expect (fun w => if ∀ i ∈ S, w i = true then f w else 0) =
      (∏ i ∈ S, p i) * (bernoulliProduct p hp).expect f := by
  let μ₁ := bernoulliProduct (fun i : S => p i.val) (fun i => hp i.val)
  let μ₂ := bernoulliProduct (fun i : {i : I // i ∉ S} => p i.val) (fun i => hp i.val)
  let g (b : {i : I // i ∉ S} → Bool) := f (joinTables S (fun _ => true) b)
  have hf (a : S → Bool) (b : {i : I // i ∉ S} → Bool) : f (joinTables S a b) = g b := by
    apply depends
    intro i hi
    exact (joinTables_out S a b ⟨i,hi⟩).trans (joinTables_out S (fun _ => true) b ⟨i,hi⟩).symm
  have he (a : S → Bool) (b : {i : I // i ∉ S} → Bool) :
      (∀ i ∈ S, joinTables S a b i = true) ↔ ∀ i, a i = true := by
    constructor
    · intro h i
      simpa only [joinTables_in] using h i.val i.property
    · intro h i hi
      exact (joinTables_in S a b ⟨i,hi⟩).trans (h ⟨i,hi⟩)
  have hmean : (bernoulliProduct p hp).expect f = μ₂.expect g := by
    rw [bernoulliProduct_expect_split p hp S]
    simp only [hf]
    exact μ₁.expect_const _
  have hprob : μ₁.expect (fun a => if ∀ i, a i = true then (1 : ℝ) else 0) = ∏ i ∈ S, p i := by
    have h := bernoulliProduct_all p hp S
    rw [bernoulliProduct_expect_split p hp S] at h
    simp only [he] at h
    simp only [expect_const] at h
    exact h
  rw [bernoulliProduct_expect_split p hp S,hmean]
  simp only [hf,he]
  have hs : ∀ a : S → Bool,
      μ₂.expect (fun b => if ∀ i, a i = true then g b else 0) =
      (if ∀ i, a i = true then (1 : ℝ) else 0) * μ₂.expect g := by
    intro a
    split_ifs <;> simp [expect_const]
  change μ₁.expect (fun a => μ₂.expect (fun b => if ∀ i, a i = true then g b else 0)) = _
  simp_rw [hs]
  calc
    _ = μ₁.expect (fun a => μ₂.expect g * (if ∀ i, a i = true then (1 : ℝ) else 0)) := by
      congr 1; funext a; ring
    _ = μ₂.expect g * μ₁.expect (fun a => if ∀ i, a i = true then (1 : ℝ) else 0) := μ₁.expect_mul _ _
    _ = _ := by rw [hprob]; ring

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Normalization.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

@[ext] lemma ext {μ ν : FiniteLaw α} (h : μ.mass = ν.mass) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

/-- Normalization of nonnegative counts. Positivity is proved before this
construction is used to form the uniform present-star law. -/
def normalize (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (hz : 0 < ∑ a, f a) : FiniteLaw α where
  mass a := f a / ∑ a, f a
  nonneg a := div_nonneg (hf a) hz.le
  sum_one := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hz)

lemma abs_sum_sub_const (f : α → ℝ) (c : ℝ) :
    |(∑ a, f a) - Fintype.card α * c| ≤ ∑ a, |f a - c| := by
  simpa [Finset.sum_sub_distrib] using Finset.abs_sum_le_sum_abs (fun a => f a - c) Finset.univ

/-- The exact deterministic normalization estimate
for branch fibers and for ordered-distinct leaf fibers. -/
theorem normalize_uniform_bound [Nonempty α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hz : 0 < ∑ a, f a) (c : ℝ) :
    (normalize f hf hz).totalVariation uniform ≤ (∑ a, |f a - c|) / ∑ a, f a := by
  let Z : ℝ := ∑ a, f a
  let n : ℝ := Fintype.card α
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := α)
  have hZ : 0 < Z := hz
  have hpoint (a : α) : |f a / Z - 1 / n| ≤ |f a - c| / Z + |c / Z - 1 / n| := by
    calc
      _ = |(f a - c) / Z + (c / Z - 1 / n)| := by congr 1; ring
      _ ≤ |(f a - c) / Z| + |c / Z - 1 / n| := abs_add_le _ _
      _ = _ := by rw [abs_div,abs_of_pos hZ]
  have hc : n * |c / Z - 1 / n| = |Z - n * c| / Z := by
    have he : n * (c / Z - 1 / n) = -(Z - n * c) / Z := by field_simp; ring
    calc
      _ = |n * (c / Z - 1 / n)| := by rw [abs_mul,abs_of_pos hn]
      _ = _ := by rw [he,abs_div,abs_of_pos hZ,abs_neg]
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hpoint a)
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  change (∑ a, |f a / Z - 1 / n|) ≤ (∑ a, |f a - c|) / Z + n * |c / Z - 1 / n| at hs
  rw [hc] at hs
  have he := (div_le_div_of_nonneg_right (abs_sum_sub_const f c) hZ.le)
  change |Z - n * c| / Z ≤ (∑ a, |f a - c|) / Z at he
  unfold totalVariation normalize uniform
  change (∑ a, |f a / Z - 1 / n|) / 2 ≤ _
  linarith

lemma totalVariation_triangle (μ ν κ : FiniteLaw α) :
    μ.totalVariation κ ≤ μ.totalVariation ν + ν.totalVariation κ := by
  unfold totalVariation
  rw [← add_div,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun a _ => abs_sub_le _ _ _

lemma totalVariation_map_le (μ ν : FiniteLaw α) (f : α → β) :
    (μ.map f).totalVariation (ν.map f) ≤ μ.totalVariation ν := by
  classical
  unfold totalVariation map
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b, ∑ a, |(if f a = b then μ.mass a else 0) - (if f a = b then ν.mass a else 0)| := by
      exact Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (f a)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp

lemma map_map {γ : Type*} [Fintype γ] (μ : FiniteLaw α) (f : α → β) (g : β → γ) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  classical
  apply FiniteLaw.ext
  funext c
  unfold map
  simp only
  have hi (b : β) : (if g b = c then ∑ a, if f a = b then μ.mass a else 0 else 0) =
      ∑ a, if g b = c then (if f a = b then μ.mass a else 0) else 0 := by
    by_cases h : g b = c <;> simp [h]
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hj (b : β) : (if g b = c then (if f a = b then μ.mass a else 0) else 0) =
      (if f a = b then (if g (f a) = c then μ.mass a else 0) else 0) := by
    by_cases h : f a = b
    · subst b; simp
    · simp [h]
  simp_rw [hj]
  simp

lemma expect_abs_sub_le_relative (μ : FiniteLaw α) (f : α → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hm : 0 ≤ μ.expect f) (hv : μ.variance f ≤ r * μ.expect f ^ 2) :
    μ.expect (fun a => |f a - μ.expect f|) ≤ Real.sqrt r * μ.expect f := by
  calc
    _ ≤ Real.sqrt (μ.variance f) := μ.expect_abs_sub_le f
    _ ≤ Real.sqrt (r * μ.expect f ^ 2) := Real.sqrt_le_sqrt hv
    _ = _ := by rw [Real.sqrt_mul hr,Real.sqrt_sq hm]

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/FiberLaw.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

lemma uniform_map_mass [Nonempty α] (f : α → β) (b : β) :
    ((uniform : FiniteLaw α).map f).mass b = (Fintype.card {a // f a = b} : ℝ) / Fintype.card α := by
  classical
  unfold map uniform
  simp only
  have hi (a : α) : (if f a = b then 1 / (Fintype.card α : ℝ) else 0) =
      (if f a = b then (1 : ℝ) else 0) / Fintype.card α := by split_ifs <;> simp
  simp_rw [hi]
  rw [← Finset.sum_div]
  congr 1
  simp [Fintype.card_subtype]

lemma card_fibers (f : α → β) : ∑ b, Fintype.card {a // f a = b} = Fintype.card α := by
  classical
  simpa only [Fintype.card_sigma] using
    (Fintype.card_congr (Equiv.sigmaFiberEquiv f))

lemma uniform_map_eq_normalize [Nonempty α] (f : α → β) :
    (uniform : FiniteLaw α).map f =
      normalize (fun b => (Fintype.card {a // f a = b} : ℝ)) (fun _ => Nat.cast_nonneg _)
        (by rw [← Nat.cast_sum,card_fibers]; exact_mod_cast Fintype.card_pos (α := α)) := by
  apply ext
  funext b
  simp only [uniform_map_mass,normalize,← Nat.cast_sum,card_fibers]

lemma uniform_map_bound [Nonempty α] [Nonempty β] (f : α → β) (c : ℝ) :
    ((uniform : FiniteLaw α).map f).totalVariation uniform ≤
      (∑ b, |(Fintype.card {a // f a = b} : ℝ) - c|) / Fintype.card α := by
  rw [uniform_map_eq_normalize]
  simpa only [← Nat.cast_sum,card_fibers] using
    normalize_uniform_bound (fun b => (Fintype.card {a // f a = b} : ℝ)) (fun _ => Nat.cast_nonneg _)
      (by rw [← Nat.cast_sum,card_fibers]; exact_mod_cast Fintype.card_pos (α := α)) c

/-- The uniform law on a subset, included in the ambient finite set, differs
from the ambient uniform law by exactly the proportion excluded. -/
lemma uniform_subtype_tv [Nonempty α] (P : α → Prop) [DecidablePred P] [Nonempty {a // P a}] :
    ((uniform : FiniteLaw {a // P a}).map Subtype.val).totalVariation (uniform : FiniteLaw α) =
      1 - (Fintype.card {a // P a} : ℝ) / Fintype.card α := by
  classical
  let m : ℝ := Fintype.card {a // P a}
  let n : ℝ := Fintype.card α
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hmn : m ≤ n := by dsimp [m,n]; exact_mod_cast Fintype.card_subtype_le P
  have hrec : 1 / n ≤ 1 / m := one_div_le_one_div_of_le hm hmn
  have hmass (a : α) : ((uniform : FiniteLaw {a // P a}).map Subtype.val).mass a =
      if P a then 1 / m else 0 := by
    unfold map uniform
    dsimp only
    by_cases ha : P a
    · rw [Finset.sum_eq_single ⟨a,ha⟩]
      · simp [ha,m]
      · intro b _ hb; simp [show b.val ≠ a by intro hh; exact hb (Subtype.ext hh)]
      · simp
    · simp [ha,show ∀ b : {a // P a}, b.val ≠ a by intro b h; exact ha (h ▸ b.property)]
  unfold totalVariation
  simp_rw [hmass]
  change (∑ a, |(if P a then 1 / m else 0) - 1 / n|) / 2 = _
  have hi (a : α) : |(if P a then 1 / m else 0) - 1 / n| =
      (if P a then 1 / m - 2 / n else 0) + 1 / n := by
    split_ifs
    · rw [abs_of_nonneg (sub_nonneg.mpr hrec)]; ring
    · rw [zero_sub,abs_neg,abs_of_pos (one_div_pos.mpr hn)]; ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib]
  have hs : (∑ a : α, if P a then 1 / m - 2 / n else 0) = m * (1 / m - 2 / n) := by
    simp [← Finset.sum_filter,Fintype.card_subtype,m]
    ring
  rw [hs]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (m * (1 / m - 2 / n) + n * (1 / n)) / 2 = 1 - m / n
  field_simp
  ring

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Distinct.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]

omit [DecidableEq α] in
lemma map_uniform_equiv [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (uniform : FiniteLaw α).map e = (uniform : FiniteLaw β) := by
  classical
  apply ext
  funext b
  unfold map uniform
  dsimp only
  rw [Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    simp [show e a ≠ b by intro h; exact ha (e.injective (h.trans (e.apply_symm_apply b).symm))]
  · simp

def embeddingSubtypeEquiv : (α ↪ β) ≃ {f : α → β // Function.Injective f} where
  toFun f := ⟨f,f.injective⟩
  invFun f := ⟨f.val,f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma distinct_tv [Nonempty β] [Nonempty (α ↪ β)] :
    ((uniform : FiniteLaw (α ↪ β)).map (fun f : α ↪ β => (f : α → β))).totalVariation
      (uniform : FiniteLaw (α → β)) =
      1 - ((Fintype.card β).descFactorial (Fintype.card α) : ℝ) /
        (Fintype.card β : ℝ) ^ Fintype.card α := by
  classical
  let e : (α ↪ β) ≃ {f : α → β // Function.Injective f} := embeddingSubtypeEquiv
  let : Nonempty {f : α → β // Function.Injective f} :=
    ⟨e (Classical.choice inferInstance)⟩
  have hh : (uniform : FiniteLaw (α ↪ β)).map (fun f : α ↪ β => (f : α → β)) =
      (uniform : FiniteLaw {f : α → β // Function.Injective f}).map Subtype.val := by
    rw [← map_uniform_equiv e,map_map]
    rfl
  rw [hh,uniform_subtype_tv]
  have hc : Fintype.card {f : α → β // Function.Injective f} =
      (Fintype.card β).descFactorial (Fintype.card α) :=
    (Fintype.card_congr e).symm.trans Fintype.card_embedding_eq
  simp only [hc,Fintype.card_fun,Nat.cast_pow]

/-- Distinct sampling and iid sampling have vanishing TV distance at each fixed
number of leaves. This uses the exact falling-factorial ratio. -/
theorem distinct_error_tendsto (t : ℕ) :
    Tendsto (fun N : ℕ => 1 - ((N.descFactorial t : ℕ) : ℝ) / (N : ℝ) ^ t) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hi (i : ℕ) : Tendsto (fun N : ℕ => 1 - (i : ℝ) / N) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub (hinv.const_mul (i : ℝ))
    simpa [div_eq_mul_inv] using h
  have hp : Tendsto (fun N : ℕ => ∏ i ∈ Finset.range t, (1 - (i : ℝ) / N)) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (Finset.range t) (fun i _ => hi i)
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hp
  apply (show Tendsto (fun N : ℕ => 1 - ∏ i ∈ Finset.range t, (1 - (i : ℝ) / N)) atTop (𝓝 0) by simpa using hh).congr'
  filter_upwards [eventually_ge_atTop (max t 1)] with N hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  congr 1
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  symm
  have he (i : ℕ) (hi : i ∈ Finset.range t) : ((N - i : ℕ) : ℝ) / N = 1 - (i : ℝ) / N := by
    have hni : i ≤ N := by have := Finset.mem_range.mp hi; omega
    rw [Nat.cast_sub hni,sub_div,div_self (ne_of_gt hn)]
  calc
    _ = ∏ i ∈ Finset.range t, ((N - i : ℕ) : ℝ) / N := by
      rw [Finset.prod_div_distrib]
      simp
    _ = _ := Finset.prod_congr rfl he

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/StarModelFurther.lean
section

namespace OAI

section
section
noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction

namespace StarModel
variable {F B A : Type*}

lemma fieldwise_iff (U : Finset F) (σ : Var (B := B) U → A) :
    PinnedAssignments.Fieldwise (field U) σ ↔ InjectiveFields U σ := by
  constructor
  · intro h f j k he
    have hh := h (.inr (j,f)) (.inr (k,f)) rfl he
    exact congrArg (fun v : B × {f : F // f ∉ U} => v.1) (Sum.inr.inj hh)
  · intro h v w ht he
    cases v with
    | inl f =>
      cases w with
      | inl g => exact congrArg Sum.inl (Subtype.ext ht)
      | inr kg => exact False.elim (kg.2.property ((show f.val = kg.2.val from ht) ▸ f.property))
    | inr jf =>
      cases w with
      | inl g => exact False.elim (jf.2.property ((show g.val = jf.2.val from ht.symm) ▸ g.property))
      | inr kg =>
        obtain ⟨j,f⟩ := jf
        obtain ⟨k,g⟩ := kg
        have hfg : f = g := Subtype.ext ht
        subst g
        exact congrArg (fun j => Sum.inr (j,f)) (h f he)

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

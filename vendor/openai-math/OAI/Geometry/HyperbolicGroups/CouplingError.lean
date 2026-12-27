-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.ExtensionMargin
import OAI.Geometry.HyperbolicGroups.Budget
import OAI.Geometry.HyperbolicGroups.StarModelFurther
import OAI.Geometry.HyperbolicGroups.GeometricAction
import OAI.Geometry.HyperbolicGroups.FiniteFlatFacets

-- OAI/Geometry/HyperbolicGroups/StarActual.lean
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

omit [Fintype F] [DecidableEq R] [DecidableEq B] in
lemma sum_array_le (support : R → Finset F) (U : Finset F) (c : R → ℝ)
    (hc : ∀ r, 0 ≤ c r) (J : Finset (Pos (B := B) support U)) :
    (∑ s ∈ J, c (array support U s)) ≤ (Fintype.card B : ℝ) * ∑ r, c r := by
  calc
    _ ≤ ∑ s : Pos (B := B) support U, c (array support U s) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun s _ _ => hc _)
    _ ≤ _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      change (∑ r : {r : R // support r ⊆ U}, c r.val) +
        (∑ _j : B, ∑ r : {r : R // ¬support r ⊆ U}, c r.val) ≤ _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun r => support r ⊆ U) c]
      have hn : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
      have ha : 0 ≤ ∑ r : {r : R // support r ⊆ U}, c r.val := Finset.sum_nonneg (fun _ _ => hc _)
      nlinarith

end StarModel
namespace IncidenceTemplate
variable {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]

omit [DecidableEq B] in
lemma star_surcharge {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (U : Finset Field) (J : Finset (StarModel.Pos (B := B) rowSupport U)) :
    (∑ s ∈ J, rowSurcharge α β δ (StarModel.array rowSupport U s)) ≤
      (Fintype.card B : ℝ) * (β + 90 * δ) := by
  rw [← rowSurcharge_sum]
  exact StarModel.sum_array_le rowSupport U _ (rowSurcharge_nonneg ha hb hd) J

lemma star_leaf_actual_gap {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (U : Finset Field) (e : Field) (he : e ∉ U)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (J : Finset (StarModel.Pos (B := B) rowSupport U)) (hJ : J.Nonempty) :
    1 - (Fintype.card B : ℝ) * (β + 90 * δ) ≤
      (((J.biUnion (StarModel.rowSupport rowSupport U)) \ StarModel.leafPins U e).card : ℝ) -
        ∑ s ∈ J, actualRowCost α β δ (StarModel.array rowSupport U s) := by
  have hcrit := StarModel.leaf_critical_gap pattern U e he
    (fun W => by rw [pattern_exponent]; exact criticalExponent_lower W) rowSupport_card gap J hJ
  have hc : (1 : ℝ) ≤
      (((J.biUnion (StarModel.rowSupport rowSupport U)) \ StarModel.leafPins U e).card : ℝ) -
        ∑ s ∈ J, (rowCost (StarModel.array rowSupport U s) : ℝ) := by
    exact_mod_cast hcrit
  have hs := star_surcharge ha hb hd U J
  simp only [actualRowCost,Finset.sum_add_distrib]
  linarith

end IncidenceTemplate

namespace PinnedAssignments
variable {W F A S I : Type*} [Fintype W] [Fintype F] [Fintype A] [Fintype S] [Fintype I]
  [DecidableEq W] [DecidableEq F] [DecidableEq A] [DecidableEq S] [DecidableEq I] [Nonempty A]

omit [Fintype F] in
/-- The generic variance estimate after pinning named coordinates, with the
cardinality bound produced from fieldwise injectivity. -/
theorem relative_variance (tag : W → F) (P : Finset W) (ξ : W → A)
    (hξ : PinFieldwise tag P ξ) (hN : 4 * Fintype.card W ≤ Fintype.card A)
    (row : (W → A) → S → I) (E : S → Finset W)
    (read : ∀ σ τ s, row σ s = row τ s → ∀ v ∈ E s, σ v = τ v)
    (inj : ∀ σ, Fieldwise tag σ → Function.Injective (row σ))
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (c : S → ℝ)
    (prob : ∀ σ s, p (row σ s) = (Fintype.card A : ℝ) ^ (-c s))
    {ε : ℝ} (gap : ∀ J : Finset S, J.Nonempty →
      ε ≤ (((J.biUnion E) \ P).card : ℝ) - ∑ s ∈ J, c s) :
    (FiniteLaw.bernoulliProduct p hp).variance
      (fun w => (BernoulliCandidates.count (fun σ => row (extend P ξ σ)) (candidates tag P ξ) w : ℝ)) ≤
    Fintype.card (BernoulliCandidates.OverlapType S) * 2 ^ Fintype.card (Free P) *
      (Fintype.card A : ℝ) ^ (-ε) *
      ((FiniteLaw.bernoulliProduct p hp).expect
        (fun w => (BernoulliCandidates.count (fun σ => row (extend P ξ σ)) (candidates tag P ξ) w : ℝ))) ^ 2 := by
  apply BernoulliCandidates.relative_variance_power
    (fun σ => row (extend P ξ σ)) (fun s => support P (E s))
    _ p hp (candidates tag P ξ) _ c _ (candidates_lower tag P ξ hξ hN)
  · intro J hJ
    rw [support_biUnion,card_support]
    exact gap J hJ
  · intro σ τ s he v hv
    have hh := read (extend P ξ σ) (extend P ξ τ) s he v.val ((mem_support _ _ _).mp hv)
    simpa only [extend_free] using hh
  · intro σ hσ
    exact inj _ (Finset.mem_filter.mp hσ).2
  · intro σ _ s
    exact prob _ s

end PinnedAssignments
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/StarVariance.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

abbrev leafCount (support : R → Finset F) (U : Finset F) (e : F) (ξ : Var (B := B) U → A) :=
  BernoulliCandidates.count
    (fun σ => row support U (PinnedAssignments.extend (leafPins U e) ξ σ))
    (PinnedAssignments.candidates (field U) (leafPins U e) ξ)

abbrev extensionCount (support : R → Finset F) (U : Finset F) (j₀ : B) (ξ : Var (B := B) U → A) :=
  BernoulliCandidates.count
    (fun σ s => row support U (PinnedAssignments.extend (branchPins U j₀) ξ σ) (extPos support U j₀ s))
    (PinnedAssignments.candidates (field U) (branchPins U j₀) ξ)

omit [Fintype B] [Fintype A] [DecidableEq A] [Nonempty B] in
lemma branch_pin_fieldwise (U : Finset F) (j₀ : B) (ξ : Var (B := B) U → A) :
    PinnedAssignments.PinFieldwise (field U) (branchPins U j₀) ξ := by
  intro v hv w hw ht _
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hw
  simp only [field_coord] at ht
  exact congrArg (coord U j₀) ht

omit [Fintype F] [Fintype R] [Fintype B] [Fintype A]
    [DecidableEq R] [DecidableEq B] [DecidableEq A] in
lemma ext_injective (support : R → Finset F) (U : Finset F) (j₀ : B)
    (σ : Var (B := B) U → A) (hσ : PinnedAssignments.Fieldwise (field U) σ) :
    Function.Injective (fun s => row support U σ (extPos support U j₀ s)) :=
  (row_injective support U σ ((fieldwise_iff U σ).mp hσ)).comp (extPos_injective support U j₀)

omit [Fintype F] in
lemma ext_surcharge_le (support : R → Finset F) (U : Finset F) (j₀ : B) (c : R → ℝ)
    (hc : ∀ r, 0 ≤ c r) (J : Finset (ExtPos support U j₀)) :
    (∑ s ∈ J, c s.2.val) ≤ (Fintype.card B : ℝ) * ∑ r, c r := by
  have hsum : (∑ s ∈ J, c s.2.val) =
      ∑ s ∈ J.image (extPos support U j₀), c (array support U s) := by
    rw [Finset.sum_image (fun _ _ _ _ h => extPos_injective support U j₀ h)]
    rfl
  rw [hsum]
  exact sum_array_le support U c hc _

end StarModel
namespace IncidenceTemplate

/-- Named finite instances avoid repeatedly synthesizing the literal nested subtype. -/
instance instRowFintype : Fintype Row := inferInstance
instance instFieldFintype : Fintype Field := inferInstance

variable {B A : Type*} [Fintype B] [Fintype A] [DecidableEq B] [DecidableEq A]
  [Nonempty B] [Nonempty A]

lemma star_extension_actual_gap {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (U : Finset Field) (j₀ : B)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (J : Finset (StarModel.ExtPos rowSupport U j₀)) (hJ : J.Nonempty) :
    1 - (Fintype.card B : ℝ) * (β + 90 * δ) ≤
      (((J.biUnion (fun s => StarModel.rowSupport rowSupport U (StarModel.extPos rowSupport U j₀ s))) \ StarModel.branchPins U j₀).card : ℝ) -
        ∑ s ∈ J, actualRowCost α β δ s.2.val := by
  have hcrit := StarModel.extension_critical_gap pattern U j₀ gap J hJ
  have hc : (1 : ℝ) ≤
      (((J.biUnion (fun s => StarModel.rowSupport rowSupport U (StarModel.extPos rowSupport U j₀ s))) \ StarModel.branchPins U j₀).card : ℝ) -
        ∑ s ∈ J, (rowCost s.2.val : ℝ) := by exact_mod_cast hcrit
  have hs := StarModel.ext_surcharge_le rowSupport U j₀ (rowSurcharge α β δ) (rowSurcharge_nonneg ha hb hd) J
  rw [rowSurcharge_sum] at hs
  simp only [actualRowCost,Finset.sum_add_distrib]
  linarith

/-- Relative variance for the literal fieldwise-injective leaf count. The
alphabet size threshold and constants are independent of pinned letter values. -/
theorem leaf_variance_bound {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (hsmall : (Fintype.card B : ℝ) * (β + 90 * δ) ≤ 1 / 2)
    (U : Finset Field) (e : Field) (he : e ∉ U)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (ξ : StarModel.Var (B := B) U → A)
    (hξ : PinnedAssignments.PinFieldwise (StarModel.field U) (StarModel.leafPins U e) ξ)
    (hN : 4 * Fintype.card (StarModel.Var (B := B) U) ≤ Fintype.card A) :
    let hp := fun r => TableModel.powerProbability_mem
      (show (1 : ℝ) ≤ Fintype.card A by exact_mod_cast Fintype.card_pos (α := A)) (actualRowCost_nonneg ha hb hd r)
    let μ := TableModel.law rowSupport (fun r => (Fintype.card A : ℝ) ^ (-actualRowCost α β δ r)) hp
    let X := fun w => (StarModel.leafCount rowSupport U e ξ w : ℝ)
    μ.variance X ≤ Fintype.card (BernoulliCandidates.OverlapType (StarModel.Pos (B := B) rowSupport U)) *
      2 ^ Fintype.card (PinnedAssignments.Free (StarModel.leafPins (B := B) U e)) *
      (Fintype.card A : ℝ) ^ (-(1 / 2 : ℝ)) * μ.expect X ^ 2 := by
  apply PinnedAssignments.relative_variance (StarModel.field U) (StarModel.leafPins U e) ξ hξ hN
    (StarModel.row rowSupport U) (StarModel.rowSupport rowSupport U) (StarModel.read_row rowSupport U)
    (fun σ hσ => StarModel.row_injective rowSupport U σ ((StarModel.fieldwise_iff U σ).mp hσ))
    _ _ (fun s => actualRowCost α β δ (StarModel.array rowSupport U s)) (fun _ _ => rfl)
  intro J hJ
  have hh := star_leaf_actual_gap ha hb hd U e he gap J hJ
  linarith

/-- Unconditioned variance for the residual trials of an extension. The next
conditioning identity identifies this with variance given the fixed match. -/
theorem extension_variance_bound {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (hsmall : (Fintype.card B : ℝ) * (β + 90 * δ) ≤ 1 / 2)
    (U : Finset Field) (j₀ : B)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (ξ : StarModel.Var (B := B) U → A)
    (hN : 4 * Fintype.card (StarModel.Var (B := B) U) ≤ Fintype.card A) :
    let hp := fun r => TableModel.powerProbability_mem
      (show (1 : ℝ) ≤ Fintype.card A by exact_mod_cast Fintype.card_pos (α := A)) (actualRowCost_nonneg ha hb hd r)
    let μ := TableModel.law rowSupport (fun r => (Fintype.card A : ℝ) ^ (-actualRowCost α β δ r)) hp
    let X := fun w => (StarModel.extensionCount rowSupport U j₀ ξ w : ℝ)
    μ.variance X ≤ Fintype.card (BernoulliCandidates.OverlapType (StarModel.ExtPos rowSupport U j₀)) *
      2 ^ Fintype.card (PinnedAssignments.Free (StarModel.branchPins U j₀)) *
      (Fintype.card A : ℝ) ^ (-(1 / 2 : ℝ)) * μ.expect X ^ 2 := by
  apply PinnedAssignments.relative_variance (StarModel.field U) (StarModel.branchPins U j₀) ξ
    (StarModel.branch_pin_fieldwise U j₀ ξ) hN
    (fun σ s => StarModel.row rowSupport U σ (StarModel.extPos rowSupport U j₀ s))
    (fun s => StarModel.rowSupport rowSupport U (StarModel.extPos rowSupport U j₀ s))
    (fun σ τ s => StarModel.read_row rowSupport U σ τ (StarModel.extPos rowSupport U j₀ s))
    (StarModel.ext_injective rowSupport U j₀)
    _ _ (fun s => actualRowCost α β δ s.2.val) (fun _ _ => rfl)
  intro J hJ
  have hh := star_extension_actual_gap ha hb hd U j₀ gap J hJ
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

-- OAI/Geometry/HyperbolicGroups/StarFiber.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace PinnedAssignments
variable {W F A : Type*} [Fintype W] [Fintype F] [Fintype A]
  [DecidableEq W] [DecidableEq F] [DecidableEq A]

omit [Fintype W] [Fintype A] [DecidableEq A] in
lemma extend_restrict (P : Finset W) (ξ σ : W → A) (hσ : ∀ v ∈ P, σ v = ξ v) :
    extend P ξ (fun v : Free P => σ v.val) = σ := by
  funext v
  by_cases hv : v ∈ P
  · simp [extend,hv,hσ v hv]
  · simp [extend,hv]

/-- No incidence or probabilistic assumption is hidden in the pinned-fiber
bijection: free assignments extend uniquely, with the original fieldwise rule. -/
def fiberEquiv (tag : W → F) (P : Finset W) (ξ : W → A) (H : (W → A) → Prop) :
    {σ : W → A // Fieldwise tag σ ∧ (∀ v ∈ P, σ v = ξ v) ∧ H σ} ≃
      {τ : Free P → A // τ ∈ candidates tag P ξ ∧ H (extend P ξ τ)} where
  toFun σ := ⟨fun v => σ.val v.val,by
    have he := extend_restrict P ξ σ.val σ.property.2.1
    constructor
    · simp only [candidates,Finset.mem_filter,Finset.mem_univ,true_and,he]
      exact σ.property.1
    · rw [he]; exact σ.property.2.2⟩
  invFun τ := ⟨extend P ξ τ.val,by
    exact ⟨(Finset.mem_filter.mp τ.property.1).2,
      fun v hv => extend_pin P ξ τ.val v hv,τ.property.2⟩⟩
  left_inv σ := Subtype.ext (extend_restrict P ξ σ.val σ.property.2.1)
  right_inv τ := by
    apply Subtype.ext
    funext v
    exact extend_free P ξ τ.val v

end PinnedAssignments
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

omit [Fintype B] [Fintype A] [DecidableEq A] [Nonempty B] in
lemma branch_eq_iff (U : Finset F) (j₀ : B) (ξ σ : Var (B := B) U → A) :
    (∀ f, σ (coord U j₀ f) = ξ (coord U j₀ f)) ↔
      ∀ v ∈ branchPins U j₀, σ v = ξ v := by
  constructor
  · intro h v hv
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hv
    exact h f
  · intro h f
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ f))

omit [Fintype R] [Fintype B] [Fintype A] [DecidableEq R] [DecidableEq A] in
lemma fixed_branch_present (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (τ : PinnedAssignments.Free (branchPins U j₀) → A)
    (w : TableModel.Entry (A := A) support → Bool)
    (hm : TableModel.IsMatch support w (fun f => ξ (coord U j₀ f))) :
    BernoulliCandidates.Present (row support U) w (PinnedAssignments.extend (branchPins U j₀) ξ τ) ↔
      BernoulliCandidates.Present
        (fun τ s => row support U (PinnedAssignments.extend (branchPins U j₀) ξ τ) (extPos support U j₀ s)) w τ := by
  constructor
  · intro h s
    exact h _
  · intro h
    apply (present_iff support U _ w).mpr
    intro j r
    by_cases hr : support r ⊆ U
    · have he : TableModel.row support (fun f => PinnedAssignments.extend (branchPins U j₀) ξ τ (coord U j f)) r =
          TableModel.row support (fun f => ξ (coord U j₀ f)) r := by
        unfold TableModel.row
        congr 1
        funext f
        have hf := hr f.property
        have hc : coord U j f.val = coord U j₀ f.val := by simp [coord,hf]
        dsimp only
        rw [hc]
        exact PinnedAssignments.extend_pin _ _ _ _ (by
          exact Finset.mem_image_of_mem (coord U j₀) (Finset.mem_univ f.val))
      rw [he]
      exact hm r
    · by_cases hj : j = j₀
      · subst j
        have he : TableModel.row support (fun f => PinnedAssignments.extend (branchPins U j₀) ξ τ (coord U j₀ f)) r =
            TableModel.row support (fun f => ξ (coord U j₀ f)) r := by
          unfold TableModel.row
          congr 1
          funext f
          exact PinnedAssignments.extend_pin _ _ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ f.val))
        rw [he]
        exact hm r
      · exact h (⟨j,hj⟩,⟨r,hr⟩)

abbrev Stars (support : R → Finset F) (U : Finset F)
    (w : TableModel.Entry (A := A) support → Bool) :=
  {σ : Var (B := B) U → A // PinnedAssignments.Fieldwise (field U) σ ∧ BernoulliCandidates.Present (row support U) w σ}

abbrev Matches (support : R → Finset F) (w : TableModel.Entry (A := A) support → Bool) :=
  {σ : F → A // TableModel.IsMatch support w σ}

instance (support : R → Finset F) (U : Finset F) (w : TableModel.Entry (A := A) support → Bool) :
    Fintype (Stars (B := B) support U w) :=
  inferInstanceAs (Fintype {assignment : Var (B := B) U → A //
    PinnedAssignments.Fieldwise (field U) assignment ∧
      BernoulliCandidates.Present (row support U) w assignment})

instance (support : R → Finset F) (w : TableModel.Entry (A := A) support → Bool) :
    Fintype (Matches support w) :=
  inferInstanceAs (Fintype {assignment : F → A // TableModel.IsMatch support w assignment})

def starBranch (support : R → Finset F) (U : Finset F) (w : TableModel.Entry (A := A) support → Bool)
    (j : B) (σ : Stars (B := B) support U w) : Matches support w :=
  ⟨fun f => σ.val (coord U j f), (present_iff support U σ.val w).mp σ.property.2 j⟩

def branchValues (U : Finset F) (σ : F → A) : Var (B := B) U → A := fun v => σ (field U v)

omit [Fintype F] [Fintype B] [Fintype A] [DecidableEq B] [DecidableEq A] [Nonempty B] in
@[simp] lemma branchValues_coord (U : Finset F) (σ : F → A) (j : B) (f : F) :
    branchValues U σ (coord U j f) = σ f := by simp [branchValues]

omit [DecidableEq R] in
/-- The fixed-match extension statistic is exactly the size of the branch fiber
of actual, present, fieldwise-injective stars. -/
theorem card_branch_fiber (support : R → Finset F) (U : Finset F)
    (w : TableModel.Entry (A := A) support → Bool) (j₀ : B) (σ : Matches support w) :
    Fintype.card {z : Stars (B := B) support U w // starBranch support U w j₀ z = σ} =
      extensionCount support U j₀ (branchValues U σ.val) w := by
  classical
  let ξ := branchValues (B := B) U σ.val
  let H : (Var (B := B) U → A) → Prop := BernoulliCandidates.Present (row support U) w
  let E := {z : Var (B := B) U → A // PinnedAssignments.Fieldwise (field U) z ∧
    (∀ v ∈ branchPins U j₀, z v = ξ v) ∧ H z}
  let e₁ : {z : Stars (B := B) support U w // starBranch support U w j₀ z = σ} ≃ E :=
    { toFun := fun z => ⟨z.val.val,z.val.property.1,
        (branch_eq_iff U j₀ ξ z.val.val).mp (fun f => by
          have hh := congrFun (congrArg Subtype.val z.property) f
          simpa [starBranch,ξ] using hh),z.val.property.2⟩
      invFun := fun z => ⟨⟨z.val,z.property.1,z.property.2.2⟩,by
        apply Subtype.ext
        funext f
        simpa [starBranch,ξ] using (branch_eq_iff U j₀ ξ z.val).mpr z.property.2.1 f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm : TableModel.IsMatch support w (fun f => ξ (coord U j₀ f)) := by
    simpa [ξ] using σ.property
  let e₂ := PinnedAssignments.fiberEquiv (field U) (branchPins U j₀) ξ H
  let C := PinnedAssignments.candidates (field U) (branchPins U j₀) ξ
  let row' := fun τ s => row support U (PinnedAssignments.extend (branchPins U j₀) ξ τ) (extPos support U j₀ s)
  let e₃ : {τ : PinnedAssignments.Free (branchPins U j₀) → A // τ ∈ C ∧ H (PinnedAssignments.extend (branchPins U j₀) ξ τ)} ≃
      ↥(C.filter (BernoulliCandidates.Present row' w)) :=
    { toFun := fun τ => ⟨τ.val,Finset.mem_filter.mpr ⟨τ.property.1,
        (fixed_branch_present support U j₀ ξ τ.val w hm).mp τ.property.2⟩⟩
      invFun := fun τ => ⟨τ.val,(Finset.mem_filter.mp τ.property).1,
        (fixed_branch_present support U j₀ ξ τ.val w hm).mpr (Finset.mem_filter.mp τ.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe,extensionCount,BernoulliCandidates.count,C,row',ξ] using Fintype.card_congr ((e₁.trans e₂).trans e₃)

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/LeafFiber.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

/-- A total extension of the specified distinct leaf values. The filler only
occupies other field names and plays no part in the pinned statistic. -/
def leafValues (U : Finset F) (b : B ↪ A) (a₀ : A) : Var (B := B) U → A
  | .inl _ => a₀
  | .inr jf => b jf.1

omit [Fintype F] [Fintype B] [Fintype A] [DecidableEq F] [DecidableEq B]
  [DecidableEq A] [Nonempty B] in
lemma leafValues_fieldwise (U : Finset F) (b : B ↪ A) (a₀ : A) :
    PinnedAssignments.Fieldwise (field U) (leafValues U b a₀) := by
  apply (fieldwise_iff U _).mpr
  intro f j k h
  exact b.injective h

omit [Fintype A] [DecidableEq B] [DecidableEq A] [Nonempty B] in
lemma leaf_pin_fieldwise (U : Finset F) (e : F) (b : B ↪ A) (a₀ : A) :
    PinnedAssignments.PinFieldwise (field U) (leafPins U e) (leafValues U b a₀) := by
  intro v _ w _
  exact leafValues_fieldwise U b a₀ v w

def starLeaves (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (w : TableModel.Entry (A := A) support → Bool) (z : Stars (B := B) support U w) : B ↪ A where
  toFun j := z.val (coord U j e)
  inj' := by
    intro j k h
    exact (fieldwise_iff U z.val).mp z.property.1 ⟨e,he⟩ (by simpa [coord,he] using h)

omit [Fintype A] [DecidableEq B] [DecidableEq A] [Nonempty B] in
lemma leaves_eq_iff (U : Finset F) (e : F) (he : e ∉ U) (b : B ↪ A) (a₀ : A)
    (σ : Var (B := B) U → A) :
    (∀ j, σ (coord U j e) = b j) ↔ ∀ v ∈ leafPins U e, σ v = leafValues U b a₀ v := by
  constructor
  · intro h v hv
    have ht := (mem_leafPins U e v).mp hv
    cases v with
    | inl f => exact False.elim (he ((show f.val = e from ht) ▸ f.property))
    | inr jf =>
      obtain ⟨j,f⟩ := jf
      have hf : f = ⟨e,he⟩ := Subtype.ext ht
      subst f
      simpa [coord,he,leafValues] using h j
  · intro h j
    have hv : coord (B := B) U j e ∈ leafPins U e := by simp
    simpa [coord,he,leafValues] using h _ hv

omit [DecidableEq R] in
/-- The leaf count is the exact fiber size of the uniform present-star law,
not the count of a surrogate independently resampled star. -/
theorem card_leaf_fiber (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (w : TableModel.Entry (A := A) support → Bool) (b : B ↪ A) (a₀ : A) :
    Fintype.card {z : Stars (B := B) support U w // starLeaves support U e he w z = b} =
      leafCount support U e (leafValues U b a₀) w := by
  classical
  let ξ := leafValues U b a₀
  let H : (Var (B := B) U → A) → Prop := BernoulliCandidates.Present (row support U) w
  let E := {z : Var (B := B) U → A // PinnedAssignments.Fieldwise (field U) z ∧
    (∀ v ∈ leafPins U e, z v = ξ v) ∧ H z}
  let e₁ : {z : Stars (B := B) support U w // starLeaves support U e he w z = b} ≃ E :=
    { toFun := fun z => ⟨z.val.val,z.val.property.1,
        (leaves_eq_iff U e he b a₀ z.val.val).mp (fun j => by
          have hh := congrArg (fun f : B ↪ A => f j) z.property
          exact hh),z.val.property.2⟩
      invFun := fun z => ⟨⟨z.val,z.property.1,z.property.2.2⟩,by
        apply DFunLike.ext
        intro j
        exact (leaves_eq_iff U e he b a₀ z.val).mpr z.property.2.1 j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ := PinnedAssignments.fiberEquiv (field U) (leafPins U e) ξ H
  let C := PinnedAssignments.candidates (field U) (leafPins U e) ξ
  let row' := fun τ => row support U (PinnedAssignments.extend (leafPins U e) ξ τ)
  let e₃ : {τ : PinnedAssignments.Free (leafPins U e) → A // τ ∈ C ∧ H (PinnedAssignments.extend (leafPins U e) ξ τ)} ≃
      ↥(C.filter (BernoulliCandidates.Present row' w)) :=
    { toFun := fun τ => ⟨τ.val,Finset.mem_filter.mpr τ.property⟩
      invFun := fun τ => ⟨τ.val,Finset.mem_filter.mp τ.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe,leafCount,BernoulliCandidates.count,C,row',ξ] using
    Fintype.card_congr ((e₁.trans e₂).trans e₃)

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ExtensionConditioning.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

omit [Fintype R] [DecidableEq R] in
lemma residual_ne_branch (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (σ : PinnedAssignments.Free (branchPins U j₀) → A)
    (hσ : σ ∈ PinnedAssignments.candidates (field U) (branchPins U j₀) ξ)
    (s : ExtPos support U j₀) (r : R) :
    row support U (PinnedAssignments.extend (branchPins U j₀) ξ σ) (extPos support U j₀ s) ≠
      TableModel.row support (fun f => ξ (coord U j₀ f)) r := by
  intro he
  have hr : s.2.val = r := congrArg Sigma.fst he
  subst r
  have hf : ∃ f ∈ support s.2.val, f ∉ U := by
    simpa [Finset.subset_iff] using s.2.property
  obtain ⟨f,hf,hfu⟩ := hf
  have hex : (fun f : support s.2.val =>
      PinnedAssignments.extend (branchPins U j₀) ξ σ (coord U s.1.val f.val)) =
      (fun f : support s.2.val => ξ (coord U j₀ f.val)) := eq_of_heq (Sigma.mk.inj he).2
  have hread := congrFun hex ⟨f,hf⟩
  have hpin : coord U j₀ f ∈ branchPins U j₀ := Finset.mem_image_of_mem _ (Finset.mem_univ f)
  have hp := PinnedAssignments.extend_pin (branchPins U j₀) ξ σ _ hpin
  have hi := (Finset.mem_filter.mp hσ).2
  have hcoord := hi (coord U s.1.val f) (coord U j₀ f) (by simp) (hread.trans hp.symm)
  have hj : s.1.val = j₀ := by simpa [coord,hfu] using hcoord
  exact s.1.property hj

lemma extension_depends (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (w z : TableModel.Entry (A := A) support → Bool)
    (hwz : ∀ i, i ∉ Finset.univ.image (TableModel.row support (fun f => ξ (coord U j₀ f))) → w i = z i) :
    extensionCount support U j₀ ξ w = extensionCount support U j₀ ξ z := by
  unfold extensionCount BernoulliCandidates.count
  congr 1
  apply Finset.filter_congr
  intro σ hσ
  have ht (s : ExtPos support U j₀) :
      w (row support U (PinnedAssignments.extend (branchPins U j₀) ξ σ) (extPos support U j₀ s)) =
      z (row support U (PinnedAssignments.extend (branchPins U j₀) ξ σ) (extPos support U j₀ s)) := by
    apply hwz
    rintro hm
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hm
    exact residual_ne_branch support U j₀ ξ σ hσ s r hr.symm
  simp only [BernoulliCandidates.Present,ht]

/-- The entire law of the residual extension count is unchanged by conditioning
on the fixed branch being an actual match. -/
theorem extension_conditioning (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1)
    (g : ℕ → ℝ) :
    (TableModel.law support p hp).expect (fun w =>
      if TableModel.IsMatch support w (fun f => ξ (coord U j₀ f)) then
        g (extensionCount support U j₀ ξ w) else 0) =
      (∏ r, p r) * (TableModel.law support p hp).expect (fun w => g (extensionCount support U j₀ ξ w)) := by
  have hh := FiniteLaw.bernoulliProduct_event_mul (fun i : TableModel.Entry (A := A) support => p i.1)
    (fun i => hp i.1) (Finset.univ.image (TableModel.row support (fun f => ξ (coord U j₀ f))))
    (fun w => g (extensionCount support U j₀ ξ w))
    (fun w z h => congrArg g (extension_depends support U j₀ ξ w z h))
  have he (w : TableModel.Entry (A := A) support → Bool) :
      (∀ i ∈ Finset.univ.image (TableModel.row support (fun f => ξ (coord U j₀ f))), w i = true) ↔
        TableModel.IsMatch support w (fun f => ξ (coord U j₀ f)) := by
    simp [TableModel.IsMatch]
  simp only [he,Finset.prod_image (fun _ _ _ _ h => TableModel.row_injective support _ h)] at hh
  exact hh

lemma leaf_expect (support : R → Finset F) (U : Finset F) (e : F)
    (ξ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    (TableModel.law support p hp).expect (fun w => (leafCount support U e ξ w : ℝ)) =
      (PinnedAssignments.candidates (field U) (leafPins U e) ξ).card *
        ∏ s : Pos (B := B) support U, p (array support U s) := by
  apply BernoulliCandidates.expect_count
  · intro σ hσ
    exact row_injective support U _ ((fieldwise_iff U _).mp (Finset.mem_filter.mp hσ).2)
  · intros; rfl

lemma extension_expect (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    (TableModel.law support p hp).expect (fun w => (extensionCount support U j₀ ξ w : ℝ)) =
      (PinnedAssignments.candidates (field U) (branchPins U j₀) ξ).card *
        ∏ s : ExtPos support U j₀, p s.2.val := by
  apply BernoulliCandidates.expect_count
  · intro σ hσ
    exact ext_injective support U j₀ _ (Finset.mem_filter.mp hσ).2
  · intros; rfl

lemma leaf_expect_eq (support : R → Finset F) (U : Finset F) (e : F)
    (ξ ζ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1)
    (hξ : PinnedAssignments.PinFieldwise (field U) (leafPins U e) ξ)
    (hζ : PinnedAssignments.PinFieldwise (field U) (leafPins U e) ζ) :
    (TableModel.law support p hp).expect (fun w => (leafCount support U e ξ w : ℝ)) =
      (TableModel.law support p hp).expect (fun w => (leafCount support U e ζ w : ℝ)) := by
  rw [leaf_expect,leaf_expect,PinnedAssignments.card_candidates_eq _ _ ξ ζ hξ hζ]

lemma extension_expect_eq (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ ζ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    (TableModel.law support p hp).expect (fun w => (extensionCount support U j₀ ξ w : ℝ)) =
      (TableModel.law support p hp).expect (fun w => (extensionCount support U j₀ ζ w : ℝ)) := by
  rw [extension_expect,extension_expect,PinnedAssignments.card_candidates_eq _ _ ξ ζ
    (branch_pin_fieldwise U j₀ ξ) (branch_pin_fieldwise U j₀ ζ)]

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Deviation.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

def branchDeviation (support : R → Finset F) (U : Finset F) (j : B) (a : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) : ℝ :=
  ∑ σ : F → A, if TableModel.IsMatch support w σ then
    |(extensionCount support U j (branchValues U σ) w : ℝ) - a| else 0

def leafDeviation (support : R → Finset F) (U : Finset F) (e : F) (a₀ : A) (b : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) : ℝ :=
  ∑ a : B ↪ A, |(leafCount support U e (leafValues U a a₀) w : ℝ) - b|

omit [DecidableEq R] in
lemma branchDeviation_nonneg (support : R → Finset F) (U : Finset F) (j : B) (a : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) : 0 ≤ branchDeviation support U j a w := by
  apply Finset.sum_nonneg
  intro σ _
  split_ifs <;> positivity

omit [DecidableEq R] in
lemma leafDeviation_nonneg (support : R → Finset F) (U : Finset F) (e : F) (a₀ : A) (b : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) : 0 ≤ leafDeviation (B := B) support U e a₀ b w := by
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Summing the conditional first-moment bounds costs the expected number of
master matches, *not* the number of all assignments without its match factor. -/
theorem expect_branchDeviation (support : R → Finset F) (U : Finset F) (j : B)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (ξ : Var (B := B) U → A)
    {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ σ : F → A,
      (TableModel.law support p hp).variance (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) ≤
        r * (TableModel.law support p hp).expect (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) ^ 2) :
    let μ := TableModel.law (A := A) support p hp
    let a := μ.expect (fun w => (extensionCount support U j ξ w : ℝ))
    μ.expect (branchDeviation support U j a) ≤
      ((Fintype.card (F → A) : ℝ) * ∏ r, p r) * Real.sqrt r * a := by
  dsimp only
  let μ := TableModel.law (A := A) support p hp
  let a := μ.expect (fun w => (extensionCount support U j ξ w : ℝ))
  change μ.expect (branchDeviation support U j a) ≤ _
  have hs (σ : F → A) : μ.expect (fun w => if TableModel.IsMatch support w σ then
      |(extensionCount support U j (branchValues U σ) w : ℝ) - a| else 0) ≤
        (∏ s, p s) * (Real.sqrt r * a) := by
    have hc := extension_conditioning support U j (branchValues (B := B) U σ) p hp (fun n => |(n : ℝ) - a|)
    simp only [branchValues_coord] at hc
    rw [show μ.expect (fun w => if TableModel.IsMatch support w σ then
      |(extensionCount support U j (branchValues U σ) w : ℝ) - a| else 0) =
      (∏ s, p s) * μ.expect (fun w => |(extensionCount support U j (branchValues U σ) w : ℝ) - a|) from hc]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun s _ => (hp s).1)
    have he : μ.expect (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) = a :=
      extension_expect_eq support U j _ ξ p hp
    have hh := μ.expect_abs_sub_le_relative (fun w => (extensionCount support U j (branchValues U σ) w : ℝ))
      hr (μ.expect_nonneg fun _ => Nat.cast_nonneg _) (hv σ)
    simpa only [he] using hh
  unfold branchDeviation
  rw [μ.expect_sum]
  calc
    _ ≤ ∑ _σ : F → A, (∏ s, p s) * (Real.sqrt r * a) := Finset.sum_le_sum fun σ _ => hs σ
    _ = _ := by simp [a,μ]; ring

/-- The corresponding unconditional L1 bound for ordered-distinct leaf lists. -/
theorem expect_leafDeviation (support : R → Finset F) (U : Finset F) (e : F)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (ξ : Var (B := B) U → A)
    (hξ : PinnedAssignments.PinFieldwise (field U) (leafPins U e) ξ) (a₀ : A)
    {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ a : B ↪ A,
      (TableModel.law support p hp).variance (fun w => (leafCount support U e (leafValues U a a₀) w : ℝ)) ≤
        r * (TableModel.law support p hp).expect (fun w => (leafCount support U e (leafValues U a a₀) w : ℝ)) ^ 2) :
    let μ := TableModel.law (A := A) support p hp
    let b := μ.expect (fun w => (leafCount support U e ξ w : ℝ))
    μ.expect (leafDeviation (B := B) support U e a₀ b) ≤
      (Fintype.card (B ↪ A) : ℝ) * Real.sqrt r * b := by
  dsimp only
  let μ := TableModel.law (A := A) support p hp
  let b := μ.expect (fun w => (leafCount support U e ξ w : ℝ))
  change μ.expect (leafDeviation support U e a₀ b) ≤ _
  unfold leafDeviation
  rw [μ.expect_sum]
  calc
    _ ≤ ∑ _a : B ↪ A, Real.sqrt r * b := by
      apply Finset.sum_le_sum
      intro a _
      have he : μ.expect (fun w => (leafCount support U e (leafValues U a a₀) w : ℝ)) = b :=
        leaf_expect_eq support U e _ ξ p hp (leaf_pin_fieldwise U e a a₀) hξ
      have hh := μ.expect_abs_sub_le_relative (fun w => (leafCount support U e (leafValues U a a₀) w : ℝ))
        hr (μ.expect_nonneg fun _ => Nat.cast_nonneg _) (hv a)
      simpa only [he] using hh
    _ = _ := by simp [b,μ]; ring

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/StarMean.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction

lemma sum_subtype_eq_ite {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (f : α → M) :
    (∑ a : {a // P a}, f a.val) = ∑ a, if P a then f a else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter P) (by simp) f).symm

namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

abbrev starCount (support : R → Finset F) (U : Finset F)
    (w : TableModel.Entry (A := A) support → Bool) := Fintype.card (Stars (B := B) support U w)

omit [DecidableEq R] in
lemma starCount_branch (support : R → Finset F) (U : Finset F) (j : B)
    (w : TableModel.Entry (A := A) support → Bool) :
    (starCount (B := B) support U w : ℝ) = ∑ σ : F → A, if TableModel.IsMatch support w σ then
      (extensionCount support U j (branchValues U σ) w : ℝ) else 0 := by
  classical
  calc
    _ = ∑ σ : Matches support w, (Fintype.card {z : Stars (B := B) support U w // starBranch support U w j z = σ} : ℝ) := by
      rw [← Nat.cast_sum,FiniteLaw.card_fibers]
    _ = ∑ σ : Matches support w, (extensionCount support U j (branchValues U σ.val) w : ℝ) := by
      simp only [card_branch_fiber]
    _ = _ := sum_subtype_eq_ite (TableModel.IsMatch support w)
      (fun σ : F → A => (extensionCount support U j (branchValues U σ) w : ℝ))

omit [DecidableEq R] in
lemma starCount_leaf (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (w : TableModel.Entry (A := A) support → Bool) (a₀ : A) :
    (starCount (B := B) support U w : ℝ) = ∑ b : B ↪ A, (leafCount support U e (leafValues U b a₀) w : ℝ) := by
  classical
  calc
    _ = ∑ b : B ↪ A, (Fintype.card {z : Stars (B := B) support U w // starLeaves support U e he w z = b} : ℝ) := by
      rw [← Nat.cast_sum,FiniteLaw.card_fibers]
    _ = _ := by simp only [card_leaf_fiber (a₀ := a₀)]

omit [DecidableEq R] in
lemma branchDeviation_subtype (support : R → Finset F) (U : Finset F) (j : B) (a : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) :
    branchDeviation support U j a w =
      ∑ σ : Matches support w, |(extensionCount support U j (branchValues U σ.val) w : ℝ) - a| :=
  (sum_subtype_eq_ite _ _).symm

lemma expect_starCount_branch (support : R → Finset F) (U : Finset F) (j : B)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (ξ : Var (B := B) U → A) :
    let μ := TableModel.law (A := A) support p hp
    μ.expect (fun w => (starCount (B := B) support U w : ℝ)) =
      ((Fintype.card (F → A) : ℝ) * ∏ r, p r) *
        μ.expect (fun w => (extensionCount support U j ξ w : ℝ)) := by
  dsimp only
  let μ := TableModel.law (A := A) support p hp
  simp_rw [starCount_branch support U j]
  rw [μ.expect_sum]
  have he (σ : F → A) : μ.expect (fun w => if TableModel.IsMatch support w σ then
      (extensionCount support U j (branchValues U σ) w : ℝ) else 0) =
      (∏ r, p r) * μ.expect (fun w => (extensionCount support U j ξ w : ℝ)) := by
    have hh := extension_conditioning support U j (branchValues (B := B) U σ) p hp (fun n => (n : ℝ))
    simp only [branchValues_coord] at hh
    exact hh.trans (congrArg ((∏ r, p r) * ·) (extension_expect_eq support U j _ ξ p hp))
  simp_rw [he]
  simp
  ring

lemma expect_starCount_leaf (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (ξ : Var (B := B) U → A)
    (hξ : PinnedAssignments.PinFieldwise (field U) (leafPins U e) ξ) (a₀ : A) :
    let μ := TableModel.law (A := A) support p hp
    μ.expect (fun w => (starCount (B := B) support U w : ℝ)) =
      (Fintype.card (B ↪ A) : ℝ) * μ.expect (fun w => (leafCount support U e ξ w : ℝ)) := by
  dsimp only
  let μ := TableModel.law (A := A) support p hp
  simp_rw [starCount_leaf support U e he _ a₀]
  rw [μ.expect_sum]
  have hh (b : B ↪ A) : μ.expect (fun w => (leafCount support U e (leafValues U b a₀) w : ℝ)) =
      μ.expect (fun w => (leafCount support U e ξ w : ℝ)) :=
    leaf_expect_eq support U e _ ξ p hp (leaf_pin_fieldwise U e b a₀) hξ
  simp_rw [hh]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl

lemma extensionMean_pos [Nonempty A] (support : R → Finset F) (U : Finset F) (j : B)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r)
    (ξ : Var (B := B) U → A) (hN : 4 * Fintype.card (Var (B := B) U) ≤ Fintype.card A) :
    0 < (TableModel.law (A := A) support p hp).expect (fun w => (extensionCount support U j ξ w : ℝ)) := by
  rw [extension_expect]
  apply mul_pos
  · have hh := PinnedAssignments.candidates_lower (field U) (branchPins U j) ξ (branch_pin_fieldwise U j ξ) hN
    have hn : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
    exact lt_of_lt_of_le (pow_pos (half_pos hn) _) hh
  · exact Finset.prod_pos fun s _ => hpos s.2.val

lemma starMean_pos [Nonempty A] (support : R → Finset F) (U : Finset F) (j : B)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r)
    (ξ : Var (B := B) U → A) (hN : 4 * Fintype.card (Var (B := B) U) ≤ Fintype.card A) :
    0 < (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)) := by
  rw [expect_starCount_branch (A := A) support U j p hp ξ]
  apply mul_pos
  · exact mul_pos (by exact_mod_cast Fintype.card_pos (α := F → A)) (Finset.prod_pos fun r _ => hpos r)
  · exact extensionMean_pos support U j p hp hpos ξ hN

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/StarError.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α : Type*} [Fintype α]
lemma expect_div (μ : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    μ.expect (fun a => f a / c) = μ.expect f / c := by
  simp only [expect, mul_div_assoc, Finset.sum_div]

lemma exists_lt_of_expect_lt (μ : FiniteLaw α) (f : α → ℝ) (t : ℝ)
    (h : μ.expect f < t) : ∃ a, f a < t := by
  by_contra! hn
  have hh := μ.expect_mono hn
  rw [μ.expect_const] at hh
  exact (not_lt_of_ge hh) h
end FiniteLaw

namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

/-- A single error statistic for the actual table, scaled by its nonrandom
expected star count. The leaf mean, not a fresh independent table, supplies the
normalizing-total estimate. -/
def normalizedError (support : R → Finset F) (U : Finset F) (e : F)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) : ℝ :=
  let μ := TableModel.law (A := A) support p hp
  ((∑ j : B, branchDeviation support U j
    (μ.expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ))) w) +
    leafDeviation (B := B) support U e a₀
      (μ.expect (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ))) w) /
    μ.expect (fun w => (starCount (B := B) support U w : ℝ))

lemma normalizedError_nonneg (support : R → Finset F) (U : Finset F) (e : F)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) :
    0 ≤ normalizedError support U e p hp a₀ b₀ w := by
  unfold normalizedError
  apply div_nonneg
  · exact add_nonneg (Finset.sum_nonneg fun j _ => branchDeviation_nonneg _ _ _ _ _)
      (leafDeviation_nonneg _ _ _ _ _ _)
  · exact FiniteLaw.expect_nonneg _ (fun _ => Nat.cast_nonneg _)

lemma expect_normalizedError_le (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (rE : B → ℝ) (rL : ℝ) (hrE : ∀ j, 0 ≤ rE j) (hrL : 0 ≤ rL)
    (hM : 0 < (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)))
    (hvE : ∀ j (σ : F → A),
      (TableModel.law (A := A) support p hp).variance (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) ≤
        rE j * (TableModel.law (A := A) support p hp).expect (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) ^ 2)
    (hvL : ∀ b : B ↪ A,
      (TableModel.law (A := A) support p hp).variance (fun w => (leafCount support U e (leafValues U b a₀) w : ℝ)) ≤
        rL * (TableModel.law (A := A) support p hp).expect (fun w => (leafCount support U e (leafValues U b a₀) w : ℝ)) ^ 2) :
    (TableModel.law (A := A) support p hp).expect (normalizedError support U e p hp a₀ b₀) ≤
      (∑ j, Real.sqrt (rE j)) + Real.sqrt rL := by
  let μ := TableModel.law (A := A) support p hp
  let M := μ.expect (fun w => (starCount (B := B) support U w : ℝ))
  have hE (j : B) : μ.expect (branchDeviation support U j
      (μ.expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ)))) ≤ Real.sqrt (rE j) * M := by
    have hh := expect_branchDeviation support U j p hp (fun _ => a₀) (hrE j) (hvE j)
    have hm := expect_starCount_branch support U j p hp (fun _ => a₀)
    dsimp only at hh hm
    change M = _ at hm
    rw [hm]
    convert hh using 1
    ring
  have hL : μ.expect (leafDeviation (B := B) support U e a₀
      (μ.expect (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ)))) ≤ Real.sqrt rL * M := by
    have hh := expect_leafDeviation (B := B) support U e p hp (leafValues U b₀ a₀)
      (leaf_pin_fieldwise U e b₀ a₀) a₀ hrL hvL
    have hm := expect_starCount_leaf support U e he p hp (leafValues U b₀ a₀)
      (leaf_pin_fieldwise U e b₀ a₀) a₀
    dsimp only at hh hm
    change M = _ at hm
    rw [hm]
    convert hh using 1
    ring
  unfold normalizedError
  rw [μ.expect_div, μ.expect_add, μ.expect_sum]
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ (∑ j, Real.sqrt (rE j) * M) + Real.sqrt rL * M :=
      add_le_add (Finset.sum_le_sum fun j _ => hE j) hL
    _ = _ := by rw [← Finset.sum_mul]; ring

lemma starCount_lower (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) :
    (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)) -
      leafDeviation (B := B) support U e a₀ ((TableModel.law (A := A) support p hp).expect
        (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ))) w ≤
      (starCount (B := B) support U w : ℝ) := by
  rw [expect_starCount_leaf support U e he p hp (leafValues U b₀ a₀)
    (leaf_pin_fieldwise U e b₀ a₀) a₀, starCount_leaf support U e he w a₀]
  have hh := FiniteLaw.abs_sum_sub_const
    (fun b : B ↪ A => (leafCount support U e (leafValues U b a₀) w : ℝ))
    ((TableModel.law (A := A) support p hp).expect (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ)))
  have hlo := (abs_le.mp hh).1
  unfold leafDeviation
  linarith

lemma deviations_le_of_error (support : R → Finset F) (U : Finset F) (e : F)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) {ε : ℝ}
    (hM : 0 < (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)))
    (hε : normalizedError support U e p hp a₀ b₀ w ≤ ε) :
    (∀ j : B, branchDeviation support U j
      ((TableModel.law (A := A) support p hp).expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ))) w ≤
      ε * (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ))) ∧
    leafDeviation (B := B) support U e a₀ ((TableModel.law (A := A) support p hp).expect
      (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ))) w ≤
      ε * (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)) := by
  have hh := (div_le_iff₀ hM).mp hε
  constructor
  · intro j
    have hsum := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
      branchDeviation_nonneg support U j
        ((TableModel.law (A := A) support p hp).expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ))) w)
      (Finset.mem_univ j)
    exact hsum.trans ((le_add_of_nonneg_right (leafDeviation_nonneg _ _ _ _ _ _)).trans hh)
  · exact (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => branchDeviation_nonneg _ _ _ _ _)).trans hh

lemma starCount_pos_of_error (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) {ε : ℝ} (hε1 : ε < 1)
    (hM : 0 < (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)))
    (hε : normalizedError support U e p hp a₀ b₀ w ≤ ε) :
    0 < starCount (B := B) support U w := by
  have hl := starCount_lower support U e he p hp a₀ b₀ w
  have hd := (deviations_le_of_error support U e p hp a₀ b₀ w hM hε).2
  have hs : 0 < (starCount (B := B) support U w : ℝ) := by nlinarith
  exact_mod_cast hs

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/StarRate.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate
variable {B A : Type*} [Fintype B] [Fintype A] [DecidableEq B] [DecidableEq A]
  [Nonempty B] [Nonempty A]

abbrev actualProbability (α β δ : ℝ) (A : Type*) [Fintype A] (r : Row) : ℝ :=
  (Fintype.card A : ℝ) ^ (-actualRowCost α β δ r)

omit [DecidableEq A] in
lemma actualProbability_mem {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) (r : Row) :
    actualProbability α β δ A r ∈ Set.Icc (0:ℝ) 1 :=
  TableModel.powerProbability_mem
    (by exact_mod_cast Fintype.card_pos (α := A)) (actualRowCost_nonneg ha hb hd r)

omit [DecidableEq A] in
lemma actualProbability_pos (α β δ : ℝ) (r : Row) : 0 < actualProbability α β δ A r :=
  Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos (α := A)) _

def extensionRate (U : Finset Field) (j : B) (N : ℕ) : ℝ :=
  Fintype.card (BernoulliCandidates.OverlapType (StarModel.ExtPos rowSupport U j)) *
    2 ^ Fintype.card (PinnedAssignments.Free (StarModel.branchPins U j)) * (N : ℝ) ^ (-(1/2:ℝ))

def leafRate (U : Finset Field) (e : Field) (N : ℕ) : ℝ :=
  Fintype.card (BernoulliCandidates.OverlapType (StarModel.Pos (B := B) rowSupport U)) *
    2 ^ Fintype.card (PinnedAssignments.Free (StarModel.leafPins (B := B) U e)) * (N : ℝ) ^ (-(1/2:ℝ))

def errorRate (U : Finset Field) (e : Field) (N : ℕ) : ℝ :=
  (∑ j : B, Real.sqrt (extensionRate U j N)) + Real.sqrt (leafRate (B := B) U e N)

omit [Nonempty B] in
lemma errorRate_tendsto (U : Finset Field) (e : Field) :
    Tendsto (errorRate (B := B) U e) atTop (𝓝 0) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  have he (j : B) : Tendsto (fun N => Real.sqrt (extensionRate U j N)) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hn.const_mul
      ((Fintype.card (BernoulliCandidates.OverlapType (StarModel.ExtPos rowSupport U j)) : ℝ) *
        2 ^ Fintype.card (PinnedAssignments.Free (StarModel.branchPins U j))))
    simpa only [mul_zero,Real.sqrt_zero,Function.comp_def,extensionRate] using hh
  have hl : Tendsto (fun N => Real.sqrt (leafRate (B := B) U e N)) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hn.const_mul
      ((Fintype.card (BernoulliCandidates.OverlapType (StarModel.Pos (B := B) rowSupport U)) : ℝ) *
        2 ^ Fintype.card (PinnedAssignments.Free (StarModel.leafPins (B := B) U e))))
    simpa only [mul_zero,Real.sqrt_zero,Function.comp_def,leafRate] using hh
  unfold errorRate
  simpa only [Finset.sum_const_zero,zero_add] using
    (tendsto_finsetSum Finset.univ (fun j _ => he j)).add hl

/-- All constants in the error estimate are independent of the alphabet,
parameters and the pinned values. Only the fixed finite star template remains. -/
theorem expectedError_le {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hsmall : (Fintype.card B : ℝ) * (β+90*δ) ≤ 1/2)
    (U : Finset Field) (e : Field) (he : e ∉ U)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (a₀ : A) (b₀ : B ↪ A) (hN : 4 * Fintype.card (StarModel.Var (B := B) U) ≤ Fintype.card A) :
    let p := actualProbability α β δ A
    let hp := actualProbability_mem (A := A) ha hb hd
    (TableModel.law rowSupport p hp).expect (StarModel.normalizedError rowSupport U e p hp a₀ b₀) ≤
      errorRate (B := B) U e (Fintype.card A) := by
  apply StarModel.expect_normalizedError_le rowSupport U e he
    (actualProbability α β δ A) (actualProbability_mem (A := A) ha hb hd) a₀ b₀
    (fun j => extensionRate U j (Fintype.card A)) (leafRate (B := B) U e (Fintype.card A))
  · intro j; unfold extensionRate; positivity
  · unfold leafRate; positivity
  · exact StarModel.starMean_pos rowSupport U (Classical.choice inferInstance) _ _
      (actualProbability_pos α β δ) (fun _ => a₀) hN
  · intro j σ
    exact extension_variance_bound ha hb hd hsmall U j gap (StarModel.branchValues U σ) hN
  · intro b
    exact leaf_variance_bound ha hb hd hsmall U e he gap (StarModel.leafValues U b a₀)
      (StarModel.leaf_pin_fieldwise U e b a₀) hN

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/FiniteSelection.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α β J : Type*} [Fintype α] [Fintype β] [Fintype J]

/-- All finite tests and any additional table event can be imposed at once.
The only premise is the actual expectation/probability estimate, not the
existence of a good table. -/
theorem exists_good_simultaneously (μ : FiniteLaw α) (f : J → α → ℝ)
    (hf : ∀ j a, 0 ≤ f j a) (bad : α → Prop) [DecidablePred bad]
    {ε : ℝ} (hε : 0 < ε)
    (h : (∑ j, μ.expect (f j)) + ε*μ.prob bad < ε) :
    ∃ a, ¬bad a ∧ ∀ j, f j a < ε := by
  let F (a : α) := (∑ j, f j a) + ε*(if bad a then 1 else 0)
  have he : μ.expect F < ε := by
    dsimp [F]
    rw [μ.expect_add,μ.expect_sum,μ.expect_mul]
    exact h
  obtain ⟨a,ha⟩ := μ.exists_lt_of_expect_lt F ε he
  have hs : 0 ≤ ∑ j, f j a := Finset.sum_nonneg fun j _ => hf j a
  have hb : ¬bad a := by
    intro hb
    dsimp [F] at ha
    simp only [hb,↓reduceIte,mul_one] at ha
    linarith
  refine ⟨a,hb,fun j => ?_⟩
  have hj : f j a ≤ ∑ j, f j a :=
    Finset.single_le_sum (fun j _ => hf j a) (Finset.mem_univ j)
  have hind : 0 ≤ ε * (if bad a then 1 else 0) :=
    mul_nonneg hε.le (by split_ifs; norm_num)
  exact (hj.trans (le_add_of_nonneg_right hind)).trans_lt ha

/-- Product law for the independent master and six-letter arrays. -/
def prod (μ : FiniteLaw α) (ν : FiniteLaw β) : FiniteLaw (α × β) where
  mass a := μ.mass a.1 * ν.mass a.2
  nonneg a := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,ν.sum_one,mul_one]
    exact μ.sum_one

lemma expect_prod (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α × β → ℝ) :
    (μ.prod ν).expect f = μ.expect (fun a => ν.expect (fun b => f (a,b))) := by
  unfold expect prod
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma expect_prod_fst (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α → ℝ) :
    (μ.prod ν).expect (fun a => f a.1) = μ.expect f := by
  rw [expect_prod]
  simp only [expect_const]

lemma expect_prod_snd (μ : FiniteLaw α) (ν : FiniteLaw β) (f : β → ℝ) :
    (μ.prod ν).expect (fun a => f a.2) = ν.expect f := by
  rw [expect_prod]
  change μ.expect (fun _ => ν.expect f) = _
  exact μ.expect_const _

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/StarCoupling.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq A] {k : ℕ}

/-- Forgetting the auxiliary injectivity retains an actual conditional star of
master matches. Its common tuple is named by I. -/
def toConditional (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (w : TableModel.Entry (A := A) support → Bool) (z : Stars (B := Fin (k+1)) support U w) :
    ConditionalStar (fun a : Matches support w => a.val) I k :=
  ⟨fun j => starBranch support U w j z,by
    intro j f hf
    have hu := hI hf
    simp [starBranch,coord,hu]⟩

def coupling (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] :
    FiniteLaw (ConditionalStar (fun a : Matches support w => a.val) I k) :=
  (FiniteLaw.uniform : FiniteLaw (Stars (B := Fin (k+1)) support U w)).map (toConditional support U I hI w)

lemma coupling_branch (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] (j : Fin (k+1)) :
    (coupling support U I hI w).map (ConditionalStar.branch j) =
      (FiniteLaw.uniform : FiniteLaw (Stars (B := Fin (k+1)) support U w)).map (starBranch support U w j) := by
  rw [coupling,FiniteLaw.map_map]
  rfl

lemma coupling_branch_bound (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] [Nonempty (Matches support w)]
    (j : Fin (k+1)) (a : ℝ) :
    ((coupling support U I hI w).map (ConditionalStar.branch j)).totalVariation FiniteLaw.uniform ≤
      (∑ σ : Matches support w, |(extensionCount support U j (branchValues U σ.val) w : ℝ) - a|) /
        Fintype.card (Stars (B := Fin (k+1)) support U w) := by
  rw [coupling_branch]
  simpa only [card_branch_fiber] using FiniteLaw.uniform_map_bound (starBranch support U w j) a

lemma coupling_leaves (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (e : F) (he : e ∉ U) (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] :
    (coupling support U I hI w).map (fun z j => (ConditionalStar.branch j z).val e) =
      ((FiniteLaw.uniform : FiniteLaw (Stars (B := Fin (k+1)) support U w)).map
        (starLeaves support U e he w)).map (fun b : Fin (k+1) ↪ A => (b : Fin (k+1) → A)) := by
  rw [coupling,FiniteLaw.map_map,FiniteLaw.map_map]
  rfl

lemma leaf_distribution_bound (support : R → Finset F) (U : Finset F)
    (e : F) (he : e ∉ U) (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] [Nonempty (Fin (k+1) ↪ A)]
    (a₀ : A) (b : ℝ) :
    ((FiniteLaw.uniform : FiniteLaw (Stars (B := Fin (k+1)) support U w)).map
      (starLeaves support U e he w)).totalVariation FiniteLaw.uniform ≤
      (∑ a : Fin (k+1) ↪ A, |(leafCount support U e (leafValues U a a₀) w : ℝ) - b|) /
        Fintype.card (Stars (B := Fin (k+1)) support U w) := by
  have hh := FiniteLaw.uniform_map_bound (starLeaves (B := Fin (k+1)) support U e he w) b
  have hc (a : Fin (k+1) ↪ A) :
      Fintype.card {z : Stars (B := Fin (k+1)) support U w // starLeaves support U e he w z = a} =
        leafCount support U e (leafValues U a a₀) w :=
    card_leaf_fiber support U e he w a a₀
  simp_rw [hc] at hh
  exact hh

/-- Both quantitative conclusions of the deterministic normalization lemma.
The last term is solely the distinct-versus-iid error; no conditional
independence from the common tuple has been assumed. -/
lemma coupling_leaves_bound (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (e : F) (he : e ∉ U) (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] [Nonempty (Fin (k+1) ↪ A)] [Nonempty A]
    (a₀ : A) (b : ℝ) :
    ((coupling support U I hI w).map (fun z j => (ConditionalStar.branch j z).val e)).totalVariation
      (FiniteLaw.uniform : FiniteLaw (Fin (k+1) → A)) ≤
      (∑ a : Fin (k+1) ↪ A, |(leafCount support U e (leafValues U a a₀) w : ℝ) - b|) /
        Fintype.card (Stars (B := Fin (k+1)) support U w) +
      ((FiniteLaw.uniform : FiniteLaw (Fin (k+1) ↪ A)).map
        (fun a : Fin (k+1) ↪ A => (a : Fin (k+1) → A))).totalVariation
        (FiniteLaw.uniform : FiniteLaw (Fin (k+1) → A)) := by
  rw [coupling_leaves support U I hI e he w]
  apply (FiniteLaw.totalVariation_triangle _
    ((FiniteLaw.uniform : FiniteLaw (Fin (k+1) ↪ A)).map (fun a : Fin (k+1) ↪ A => (a : Fin (k+1) → A))) _).trans
  apply add_le_add _ le_rfl
  apply (FiniteLaw.totalVariation_map_le _ _ (fun a : Fin (k+1) ↪ A => (a : Fin (k+1) → A))).trans
  exact leaf_distribution_bound support U e he w a₀ b

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/CouplingError.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction

lemma ratio_error_bound {M Z D ε : ℝ} (hM : 0 < M) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hZ : (1-ε)*M ≤ Z) (hD : D ≤ ε*M) : D/Z ≤ ε/(1-ε) := by
  have hp : 0 < 1-ε := sub_pos.mpr hε1
  have hZp := lt_of_lt_of_le (mul_pos hp hM) hZ
  apply (div_le_div_iff₀ hZp hp).mpr
  have h₁ := mul_le_mul_of_nonneg_right hD hp.le
  have h₂ := mul_le_mul_of_nonneg_left hZ hε0
  nlinarith

namespace StarModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A] [Nonempty A] {k : ℕ}

/-- The error statistic constructs the source coupling on the very same table.
There is no independent choice of a table for different branch marginals. -/
lemma coupling_of_error (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (e : F) (he : e ∉ U) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1)
    (a₀ : A) (b₀ : Fin (k+1) ↪ A) (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] [Nonempty (Matches support w)]
    {ε : ℝ} (hε1 : ε < 1)
    (hM : 0 < (TableModel.law (A := A) support p hp).expect
      (fun w => (starCount (B := Fin (k+1)) support U w : ℝ)))
    (hε : normalizedError support U e p hp a₀ b₀ w ≤ ε) :
    (∀ j : Fin (k+1), ((coupling (k := k) support U I hI w).map (ConditionalStar.branch j)).totalVariation
      FiniteLaw.uniform ≤ ε/(1-ε)) ∧
    ((coupling (k := k) support U I hI w).map (fun z j => (ConditionalStar.branch j z).val e)).totalVariation
      (FiniteLaw.uniform : FiniteLaw (Fin (k+1) → A)) ≤ ε/(1-ε) +
        (1 - ((Fintype.card A).descFactorial (k+1) : ℝ) / (Fintype.card A : ℝ)^(k+1)) := by
  let : Nonempty (Fin (k+1) ↪ A) := ⟨b₀⟩
  let μ := TableModel.law (A := A) support p hp
  let M := μ.expect (fun w => (starCount (B := Fin (k+1)) support U w : ℝ))
  let Z : ℝ := starCount (B := Fin (k+1)) support U w
  have hε0 := (normalizedError_nonneg support U e p hp a₀ b₀ w).trans hε
  obtain ⟨hE,hL⟩ := deviations_le_of_error support U e p hp a₀ b₀ w hM hε
  have hZ : (1-ε)*M ≤ Z := by
    have hl := starCount_lower support U e he p hp a₀ b₀ w
    change M - _ ≤ Z at hl
    change _ ≤ ε*M at hL
    linarith
  constructor
  · intro j
    apply (coupling_branch_bound support U I hI w j
      (μ.expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ)))).trans
    rw [← branchDeviation_subtype]
    exact ratio_error_bound hM hε0 hε1 hZ (hE j)
  · have hh := coupling_leaves_bound (k := k) support U I hI e he w a₀
      (μ.expect (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ)))
    rw [FiniteLaw.distinct_tv] at hh
    simp only [Fintype.card_fin] at hh
    apply hh.trans
    exact add_le_add (ratio_error_bound hM hε0 hε1 hZ hL) le_rfl

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

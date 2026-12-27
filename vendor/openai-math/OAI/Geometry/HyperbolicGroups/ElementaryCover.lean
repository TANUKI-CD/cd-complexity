-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.ActualRawCount
import OAI.Geometry.HyperbolicGroups.PathLocalToGlobal
import OAI.Geometry.HyperbolicGroups.RelativeFaceSide
import OAI.Geometry.HyperbolicGroups.BoundaryEnumeration
import OAI.Geometry.HyperbolicGroups.ClosedCoverGluing
import OAI.Geometry.HyperbolicGroups.PathInSet
import OAI.Geometry.HyperbolicGroups.WalkClasses
import OAI.Geometry.HyperbolicGroups.PlanarFacePartition
import OAI.Geometry.HyperbolicGroups.GraphGroupWalk
import OAI.Geometry.HyperbolicGroups.PictureFillingAlgebra
import OAI.Geometry.HyperbolicGroups.ConeGraph

-- OAI/Geometry/HyperbolicGroups/RelativeRawCount.lean
section

namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev DecorationSideIndex := Σ k : Square n w ⊕ Six n d,
  KindFace n w d ell hell word c hc f P select (.inr (.inr k)) × Fin ((frozenBoundary n w d).size (.inr k))

def decorationRawDart (p : DecorationSideIndex n w d ell hell word c hc f P select) : P.Dart :=
  frozenFaceDart n w d ell hell word c hc f P select hm (.inr p.1) p.2.1 p.2.2

lemma decorationRawDart_injective : Function.Injective
    (decorationRawDart n w d ell hell word c hc f P select hm) := by
  rintro ⟨k,F,j⟩ ⟨k',F',j'⟩ hh
  obtain ⟨o,ho⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr k) F j
  obtain ⟨o',ho'⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr k') F' j'
  have he := congrArg P.index hh
  change P.index (frozenFaceDart n w d ell hell word c hc f P select hm (.inr k) F j) =
    P.index (frozenFaceDart n w d ell hell word c hc f P select hm (.inr k') F' j') at he
  rw [ho,ho'] at he
  have hk : k = k' := Sum.inr.inj (congrArg Sigma.fst (Sum.inr.inj (Sum.inl.inj he)))
  subst k'
  exact Sigma.ext rfl (heq_of_eq (frozenFaceDart_injective n w d ell hell word c hc f P select hm (.inr k) hh))

lemma decorationRawDart_raw (p : DecorationSideIndex n w d ell hell word c hc f P select) :
    rawDart n w d ell hell word c hc f P (decorationRawDart n w d ell hell word c hc f P select hm p) := by
  obtain ⟨o,ho⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr p.1) p.2.1 p.2.2
  unfold rawDart decorationRawDart
  rw [ho]
  rcases p with ⟨k,F,j⟩
  rcases k with k | k
  · change Fin 4 at j
    fin_cases j <;> cases o <;> rfl
  · cases o <;> rfl

abbrev RawAccountIndex := AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad ⊕
  (AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad ⊕
    DecorationSideIndex n w d ell hell word c hc f P select)

def accountDart : RawAccountIndex n w d ell hell word c hc f P select hs hm hred hrad → P.Dart :=
  Sum.elim (paymentRawDart n w d ell hell word c hc f P select hs hm hred hrad)
    (Sum.elim (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad)
      (decorationRawDart n w d ell hell word c hc f P select hm))

lemma accountDart_injective (hb : P.NoBigon) : Function.Injective
    (accountDart n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q hh
  have hi := congrArg P.index hh
  rcases p with p | (p | p) <;> rcases q with q | (q | q)
  all_goals dsimp only [accountDart,Sum.elim,decorationRawDart] at hh hi
  · exact congrArg Sum.inl (paymentRawDart_injective n w d ell hell word c hc f P select hs hb hm hred hrad hh)
  · obtain ⟨a,ha⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad p
    obtain ⟨g,o,hg⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad q
    change P.index (paymentRawDart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p) = _ at hi
    rw [ha,hg] at hi; cases hi
  · obtain ⟨a,ha⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad p
    obtain ⟨o,hg⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr q.1) q.2.1 q.2.2
    change P.index (paymentRawDart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p) = _ at hi
    rw [ha,hg] at hi; cases hi
  · obtain ⟨a,ha⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad q
    obtain ⟨g,o,hg⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad p
    change P.index (triangleRawDart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p) = _ at hi
    rw [ha,hg] at hi; cases hi
  · exact congrArg (Sum.inr ∘ Sum.inl) (triangleRawDart_injective n w d ell hell word c hc f P select hs hm hred hrad hh)
  · obtain ⟨g,o,hg⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad p
    obtain ⟨o',hk⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr q.1) q.2.1 q.2.2
    change P.index (triangleRawDart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p) = _ at hi
    rw [hg,hk] at hi
    have he := congrArg Sigma.fst (Sum.inr.inj (Sum.inl.inj hi))
    cases he
  · obtain ⟨a,ha⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad q
    obtain ⟨o,hg⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr p.1) p.2.1 p.2.2
    change P.index (frozenFaceDart _ _ _ _ _ _ _ _ _ _ _ _ _ p.2.1 p.2.2) = _ at hi
    rw [ha,hg] at hi; cases hi
  · obtain ⟨g,o,hg⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad q
    obtain ⟨o',hk⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr p.1) p.2.1 p.2.2
    change P.index (frozenFaceDart _ _ _ _ _ _ _ _ _ _ _ _ _ p.2.1 p.2.2) = _ at hi
    rw [hg,hk] at hi
    have he := congrArg Sigma.fst (Sum.inr.inj (Sum.inl.inj hi))
    cases he
  · exact congrArg (Sum.inr ∘ Sum.inr) (decorationRawDart_injective n w d ell hell word c hc f P select hm hh)

lemma accountDart_selected (p : RawAccountIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    selectedDart n w d ell hell word c hc f P select (accountDart n w d ell hell word c hc f P select hs hm hred hrad p) := by
  rcases p with p | (p | p)
  · exact payment_selected n w d ell hell word c hc f P select hs hm hred hrad p
  · change select (P.faceClass (P.pairing.face _)) = true
    rw [P.faceClass_apply]
    exact triangle_selected n w d ell hell word c hc f P select hs hm hred hrad p
  · exact frozenFaceDart_selected n w d ell hell word c hc f P select hm (.inr p.1) p.2.1 p.2.2

lemma accountDart_raw (hb : P.NoBigon)
    (p : RawAccountIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    rawDart n w d ell hell word c hc f P (accountDart n w d ell hell word c hc f P select hs hm hred hrad p) := by
  rcases p with p | (p | p)
  · obtain ⟨a,ha⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad p
    change isLetter n w ((target n w d ell hell word c hc f).label (P.index (paymentRawDart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p))) = true
    rw [ha]
    cases ho : paymentBool n w d ell hell word c hc f P select hs hm hred hrad p <;> rfl
  · obtain ⟨g,o,hg⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad p
    change isLetter n w ((target n w d ell hell word c hc f).label (P.index (triangleRawDart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p))) = true
    rw [hg]
    cases o <;> rfl
  · exact decorationRawDart_raw n w d ell hell word c hc f P select hm p

lemma actual_raw_account_le (hb : P.NoBigon) :
    Fintype.card (RawAccountIndex n w d ell hell word c hc f P select hs hm hred hrad) ≤
      Fintype.card (ActualRawSide n w d ell hell word c hc f P select) := by
  let g : RawAccountIndex n w d ell hell word c hc f P select hs hm hred hrad → ActualRawSide n w d ell hell word c hc f P select :=
    fun p => ⟨accountDart n w d ell hell word c hc f P select hs hm hred hrad p,
      accountDart_raw n w d ell hell word c hc f P select hs hm hred hrad hb p,
      accountDart_selected n w d ell hell word c hc f P select hs hm hred hrad p⟩
  exact Fintype.card_le_of_injective g (fun _ _ hh =>
    accountDart_injective n w d ell hell word c hc f P select hs hm hred hrad hb (congrArg Subtype.val hh))

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeRawAccount.lean
section

namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma decorationSideIndex_card :
    Fintype.card (DecorationSideIndex n w d ell hell word c hc f P select) =
      4 * actualSquareCount n w d ell hell word c hc f P select + 6 * actualSixCount n w d ell hell word c hc f P select := by
  rw [Fintype.card_sigma,Fintype.sum_sum_type]
  simp only [Fintype.card_prod,Fintype.card_fin]
  change (∑ q : Square n w, Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inl q)))) * 4) +
    (∑ q : Six n d, Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inr q)))) * 6) = _
  rw [← Finset.sum_mul,← Finset.sum_mul]
  change actualSquareCount n w d ell hell word c hc f P select * 4 + actualSixCount n w d ell hell word c hc f P select * 6 = _
  omega

lemma actual_raw_lower (hb : P.NoBigon) :
    (∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).payments) +
      actualTriangleCount n w d ell hell word c hc f P select + 4 * actualSquareCount n w d ell hell word c hc f P select +
      6 * actualSixCount n w d ell hell word c hc f P select ≤ Fintype.card (ActualRawSide n w d ell hell word c hc f P select) := by
  have hh := actual_raw_account_le n w d ell hell word c hc f P select hs hm hred hrad hb
  change Fintype.card (AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad ⊕
    (AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad ⊕ DecorationSideIndex n w d ell hell word c hc f P select)) ≤ _ at hh
  rw [Fintype.card_sum,Fintype.card_sum] at hh
  have hp : Fintype.card (AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).payments := by
    have h0 := allPaymentIndex_card n w d ell hell word c hc f P select hs hm hred hrad
    simp only [← Nat.card_eq_fintype_card] at h0 ⊢
    convert h0 using 1
  have ht : Fintype.card (AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) =
      actualTriangleCount n w d ell hell word c hc f P select := by
    have h0 := (allTriangleIndex_card n w d ell hell word c hc f P select hs hm hred hrad).trans
      (selectedTriangles_eq n w d ell hell word c hc f P select hs hm hred hrad hb).symm
    simpa only [actualTriangleCount,← Nat.card_eq_fintype_card] using h0
  rw [hp,ht,decorationSideIndex_card n w d ell hell word c hc f P select] at hh
  omega

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeFragment.lean
section

namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate.Occurrences.Shape
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)
variable (hsel : InteriorSelection n w d ell hell word c hc f P select)
variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

def actualFanWeight := ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).weight
def actualPayments := ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).payments
def actualPartialCount := ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).partialCount
def actualBoundary := Fintype.card (ActualRawBoundary n w d ell hell word c hc f P select) +
  Fintype.card (RadialBoundarySide n w d ell hell word c hc f P select)

include hsel in
lemma actual_contacts_le {M : ℕ} {α β δ : ℝ}
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (hM : 8 * actualArea n w d ell hell word c hc f P select ≤ M) :
    (Fintype.card (ActualContact n w d ell hell word c hc f P select) : ℝ) ≤
      ((3-β)-7*(2-α)) * actualTopCount n w d ell hell word c hc f P select +
      (2-α) * actualFanWeight n w d ell hell word c hc f P select hs hm hred hrad +
      (2-δ) * actualSquareCount n w d ell hell word c hc f P select +
      (3-δ) * actualSixCount n w d ell hell word c hc f P select := by
  have hl := actual_layer_bounds n w d ell hell word c hc f P select hs hm hred hrad hsel hb hM
  have hh := actual_contact_bound n w d ell hell word c hc f P select hsel hs hm hred hrad hgood hb
    (fun j => (hl j).1) (fun j => (hl j).2.1) (fun j => (hl j).2.2.1) (fun j => (hl j).2.2.2)
  dsimp only at hh
  have ht : (∑ a, ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).top a : ℝ)) =
      actualTopCount n w d ell hell word c hc f P select := by
    exact_mod_cast actual_weights_top n w d ell hell word c hc f P select hs hm hred hrad
  have hf : (∑ b, ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).fan b : ℝ)) =
      actualFanWeight n w d ell hell word c hc f P select hs hm hred hrad := by
    exact_mod_cast actual_weights_fan n w d ell hell word c hc f P select hs hm hred hrad
  have hq : (∑ q, ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).square q : ℝ)) =
      actualSquareCount n w d ell hell word c hc f P select := by
    exact_mod_cast actual_weights_square n w d ell hell word c hc f P select hs hm hred hrad
  have hv : (∑ q, ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).six q : ℝ)) =
      actualSixCount n w d ell hell word c hc f P select := by
    exact_mod_cast actual_weights_six n w d ell hell word c hc f P select hs hm hred hrad
  rwa [ht,hf,hq,hv] at hh

include hs hm hred hrad hsel in
/-- The full fragment estimate for the literal normalized mixed
picture, for any selected interior faces, with boundary contacts to the protected exterior counted. All counts, weights, normal fan links,
indexed coincidences and size bounds are produced, not assumed. -/
theorem actual_fragment_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (hM : 8 * actualArea n w d ell hell word c hc f P select ≤ M) :
    defectConstant α β δ * actualArea n w d ell hell word c hc f P select ≤
      actualBoundary n w d ell hell word c hc f P select := by
  have hI := actual_contacts_le n w d ell hell word c hc f P select hsel hs hm hred hrad hgood hb hM
  have hA := actual_nominal_apex n w d ell hell word c hc f P select hs hm hred hrad hb
  have hQ := actual_triangles_le n w d ell hell word c hc f P select hs hm hred hrad
  have hJ := actual_partial_le n w d ell hell word c hc f P select hs hm hred hrad
  have hR := actual_raw_lower n w d ell hell word c hc f P select hs hm hred hrad hb
  have hC := actual_boundary_contacts_eq n w d ell hell word c hc f P select
  rw [← hC] at hR
  have hT := selectedTriangles_eq n w d ell hell word c hc f P select hs hm hred hrad hb
  have hu : @Finset.univ (Fan n w) (Subtype.fintype _) =
      @Finset.univ (Fan n w) inferInstance := by ext x; simp
  try simp only [hu] at hA hQ hJ hT
  have hA' : 3*(actualTopCount n w d ell hell word c hc f P select : ℝ) +
      2*((actualFanWeight n w d ell hell word c hc f P select hs hm hred hrad : ℝ)-7*actualTopCount n w d ell hell word c hc f P select) ≤
      ((actualTriangleCount n w d ell hell word c hc f P select : ℝ)+actualPayments n w d ell hell word c hc f P select hs hm hred hrad)/2 +
      2*actualPartialCount n w d ell hell word c hc f P select hs hm hred hrad := by
    have ht' : (∑ b : Fan n w, ((indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles : ℝ)) =
        actualTriangleCount n w d ell hell word c hc f P select := by
      have ht0 : (∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles) =
          actualTriangleCount n w d ell hell word c hc f P select := by
        simpa only [actualTriangleCount,← Nat.card_eq_fintype_card] using hT.symm
      exact_mod_cast ht0
    simpa only [actualTopCount,actualFanWeight,actualPayments,actualPartialCount,Nat.cast_sum,ht',← Nat.card_eq_fintype_card] using hA
  have hQ' : actualTriangleCount n w d ell hell word c hc f P select ≤
      5 * actualFanWeight n w d ell hell word c hc f P select hs hm hred hrad := by
    change Fintype.card (SelectedTriangleFace n w d ell hell word c hc f P select) ≤ _
    rw [hT]
    simpa only [actualFanWeight] using hQ
  change 2 * actualPartialCount n w d ell hell word c hc f P select hs hm hred hrad ≤ _ at hJ
  rw [actual_area_eq n w d ell hell word c hc f P select hsel]
  exact fragment_numeric_bound ha _ _ _ _ _ _ _ _ _ _ hI hA' hQ' hJ hR

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativePartitionEstimate.lean
section

namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk

section
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

lemma actual_boundary_card (select : P.Face → Bool) :
    actualBoundary n w d ell hell word c hc f P select =
      Fintype.card {x : P.Dart // select (P.faceClass x) = true ∧
        select (P.faceClass (P.pairing.edge x)) ≠ true} := by
  rw [actualBoundary,← Fintype.card_sum]
  let g : ActualRawBoundary n w d ell hell word c hc f P select ⊕ RadialBoundarySide n w d ell hell word c hc f P select →
      {x : P.Dart // select (P.faceClass x) = true ∧ select (P.faceClass (P.pairing.edge x)) ≠ true} :=
    Sum.elim (fun x => ⟨x.val,x.property.2⟩) (fun x => ⟨x.val,x.property.2⟩)
  apply Fintype.card_congr (Equiv.ofBijective g ?_)
  constructor
  · intro x y h
    have he := congrArg Subtype.val h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (Subtype.ext he)
    · have hx := x.property.1
      have hy := y.property.1
      change x.val = y.val at he
      dsimp only [rawDart] at hx
      dsimp only [walkRadial] at hy
      rw [he,hy] at hx
      cases hx
    · have hx := x.property.1
      have hy := y.property.1
      change x.val = y.val at he
      dsimp only [rawDart] at hy
      dsimp only [walkRadial] at hx
      rw [he,hy] at hx
      cases hx
    · exact congrArg Sum.inr (Subtype.ext he)
  · rintro ⟨x,hx,he⟩
    cases hr : isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) with
    | false => exact ⟨.inr ⟨x,hr,hx,he⟩,rfl⟩
    | true => exact ⟨.inl ⟨x,hr,hx,he⟩,rfl⟩

end

open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open scoped BigOperators
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

/-- Literal interior cells: the exterior cell kind is not selected. -/
def Interior (F : P.Face) : Prop := ∃ k, P.faceKind F = .inl k
abbrev InteriorFace := {F : P.Face // Interior n w d ell hell word c hc f P F}
instance : Fintype (InteriorFace n w d ell hell word c hc f P) := Fintype.ofFinite _

lemma interior_iff (x : P.Dart) : Interior n w d ell hell word c hc f P (P.faceClass x) ↔
    ¬ (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
      (letterWordClosed n w ell word) (P.index x) := by
  change (∃ k, (target n w d ell hell word c hc f).kind (P.index x) = .inl k) ↔ _
  cases hi : P.index x with
  | inl s =>
    change (∃ k, (Sum.inl (walkKind n w d s) : WalkKind n w d ⊕ Unit) = .inl k) ↔ ¬ False
    exact ⟨fun _ => not_false,fun _ => ⟨_,rfl⟩⟩
  | inr s =>
    change (∃ k, (Sum.inr () : WalkKind n w d ⊕ Unit) = .inl k) ↔ ¬ True
    simp only [Sum.inr_ne_inl,exists_false,not_true]

variable {I : Type*} (part : P.Face → I)
def partSelect (i : I) (F : P.Face) : Bool :=
  decide (Interior n w d ell hell word c hc f P F ∧ part F = i)

lemma part_interior (i : I) : InteriorSelection n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i) := by
  intro F hF
  exact (of_decide_eq_true hF).1

lemma part_area (i : I) : actualArea n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i) =
    Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} := by
  apply Fintype.card_congr
  exact {
    toFun := fun F => ⟨⟨F.val,(of_decide_eq_true F.property).1⟩,(of_decide_eq_true F.property).2⟩
    invFun := fun F => ⟨F.val.val,decide_eq_true ⟨F.val.property,F.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

lemma part_boundary (i : I) : actualBoundary n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i) =
    Fintype.card (RelativePartBoundary P.pairing
      (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass) i) := by
  rw [actual_boundary_card]
  apply Fintype.card_congr (Equiv.subtypeEquivRight _)
  intro x
  simp only [partSelect,ne_eq,decide_eq_true_eq,Function.comp_apply]
  tauto

variable [Fintype I]

lemma sum_part_area : (∑ i, actualArea n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i)) =
    Fintype.card (InteriorFace n w d ell hell word c hc f P) := by
  simp only [part_area]
  exact sum_part_sizes (fun F : InteriorFace n w d ell hell word c hc f P => part F.val)

lemma sum_part_boundary : (∑ i, actualBoundary n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i)) =
    Fintype.card (OutsideContact P.pairing (Interior n w d ell hell word c hc f P ∘ P.faceClass)) +
      2 * Fintype.card (RelativeCutContact P.pairing
        (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass)) := by
  simp only [part_boundary]
  exact sum_relative_part_boundary P.pairing _ _

/-- The genuine relative summation identity applied to all small fragments.
This does NOT assume that a low-cut partition exists. -/
theorem actual_partition_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hM : ∀ i, 8 * Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ M) :
    defectConstant α β δ * Fintype.card (InteriorFace n w d ell hell word c hc f P) ≤
      (Fintype.card (OutsideContact P.pairing (Interior n w d ell hell word c hc f P ∘ P.faceClass)) : ℝ) +
      2 * Fintype.card (RelativeCutContact P.pairing
        (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass)) := by
  have hi (i : I) := actual_fragment_bound n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i)
    (part_interior n w d ell hell word c hc f P part i) hs hm hred hrad ha hgood hb
    (by rw [part_area]; exact hM i)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hi i)
  rw [← Finset.mul_sum,← Nat.cast_sum,← Nat.cast_sum,sum_part_area,sum_part_boundary] at h
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeInteriorCount.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))
variable (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
  (hw : xs.map ((target n w d ell hell word c hc f).label ∘ P.index) =
    List.ofFn (letterDart n w ∘ word))
  (ht : ∀ x, (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) (P.index x) ↔ x ∈ xs)

include hw in
lemma exterior_length : xs.length = ell := by
  simpa only [List.length_map,List.length_ofFn] using congrArg List.length hw

include ht in
lemma interior_mem (x : P.Dart) : Interior n w d ell hell word c hc f P (P.faceClass x) ↔ x ∉ xs := by
  rw [interior_iff,ht]

include hx hw ht in
lemma exterior_face_unique : ∃! F : P.Face, ¬ Interior n w d ell hell word c hc f P F := by
  have hl := exterior_length n w d ell hell word c hc f P xs hw
  have hn : xs ≠ [] := by intro he; simp [he] at hl; omega
  obtain ⟨x,hxm⟩ := List.exists_mem_of_ne_nil xs hn
  refine ⟨P.faceClass x,?_,?_⟩
  · change ¬ Interior n w d ell hell word c hc f P (P.faceClass x)
    exact fun hi => (interior_mem n w d ell hell word c hc f P xs ht x).mp hi hxm
  · intro F hF
    have hF' : ¬ Interior n w d ell hell word c hc f P (P.faceClass F.out) := by
      rwa [P.faceClass_out]
    rw [interior_mem n w d ell hell word c hc f P xs ht] at hF'
    have hFm := Classical.not_not.mp hF'
    rw [← P.faceClass_out F,P.faceClass_eq]
    exact hx.sameCycle hFm hxm

include hx hw ht in
/-- Exactly one face is exterior, even with free outside-to-outside folds. -/
lemma interior_card : (Fintype.card (InteriorFace n w d ell hell word c hc f P) : ℤ) =
    cycles P.pairing.face - 1 := by
  obtain ⟨F,hF,huniq⟩ := exterior_face_unique n w d ell hell word c hc f P xs hx hw ht
  have he : Fintype.card {G : P.Face // ¬ Interior n w d ell hell word c hc f P G} = 1 := by
    have : Unique {G : P.Face // ¬ Interior n w d ell hell word c hc f P G} := {
      default := ⟨F,hF⟩
      uniq := fun G => Subtype.ext (huniq G.val G.property) }
    exact Fintype.card_unique
  have hsum := Fintype.card_subtype_compl (Interior n w d ell hell word c hc f P)
  rw [he] at hsum
  rw [cycles_eq_card_classes]
  change (Fintype.card (InteriorFace n w d ell hell word c hc f P) : ℤ) = (Nat.card P.Face : ℤ) - 1
  rw [Nat.card_eq_fintype_card]
  have hle := Fintype.card_subtype_le (Interior n w d ell hell word c hc f P)
  simp only [← Nat.card_eq_fintype_card] at hsum hle
  have hh : Fintype.card (InteriorFace n w d ell hell word c hc f P) + 1 = Fintype.card P.Face := by
    simp only [← Nat.card_eq_fintype_card]
    change Nat.card {G : P.Face // Interior n w d ell hell word c hc f P G} + 1 = Nat.card P.Face
    omega
  have hh' : (Fintype.card (InteriorFace n w d ell hell word c hc f P) : ℤ) + 1 = Fintype.card P.Face := by exact_mod_cast hh
  omega

include hw ht in
lemma outside_contacts_le :
    Fintype.card (OutsideContact P.pairing (Interior n w d ell hell word c hc f P ∘ P.faceClass)) ≤ ell := by
  exact (outside_contacts_le_length P.pairing _ xs (interior_mem n w d ell hell word c hc f P xs ht)).trans_eq
    (exterior_length n w d ell hell word c hc f P xs hw)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeGlobalStep.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm WordPictures
open scoped BigOperators
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))
variable (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
  (hw : xs.map ((target n w d ell hell word c hc f).label ∘ P.index) =
    List.ofFn (letterDart n w ∘ word))
  (ht : ∀ x, (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) (P.index x) ↔ x ∈ xs)
variable {I : Type*} [Fintype I] (part : P.Face → I)

include hw ht in
/-- The protected exterior contributes at most the literal outside word length.
The cut term is the number of unordered genuine interior contacts, not darts. -/
theorem partition_face_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hM : ∀ i, 8 * Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ M) :
    defectConstant α β δ * Fintype.card (InteriorFace n w d ell hell word c hc f P) ≤
      (ell : ℝ) + 2 * Fintype.card (RelativeCutContact P.pairing
        (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass)) := by
  have hp := actual_partition_bound n w d ell hell word c hc f P part ha hgood hs hm hred hrad hb hM
  have he : (Fintype.card (OutsideContact P.pairing
      (Interior n w d ell hell word c hc f P ∘ P.faceClass)) : ℝ) ≤ ell := by
    exact_mod_cast outside_contacts_le n w d ell hell word c hc f P xs hw ht
  linarith

include hx hw ht in
/-- Actual relator filling with its exact fragment-cut cost. This is valid for
every small partition, without assuming that a low-cut separator exists. -/
theorem partition_filling_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hk : 0 ≤ defectConstant α β δ)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hM : ∀ i, 8 * Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ M) :
    ∃ a, Homotopy (SimpleWordRelator n w d) (List.ofFn word) [] a ∧
      defectConstant α β δ * a ≤ 30 * ((ell : ℝ) +
        2 * Fintype.card (RelativeCutContact P.pairing
          (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass))) := by
  obtain ⟨a,hfill,ha'⟩ := normal_disk_area n w d ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) c hc f P hm hs hb xs hx hw ht
  have he : (List.ofFn (letterDart n w ∘ word)).flatMap (collapse n w) = List.ofFn word := by
    rw [← List.map_ofFn]
    exact collapse_letter_word n w (List.ofFn word)
  rw [he] at hfill
  refine ⟨a,hfill,?_⟩
  rw [← interior_card n w d ell hell word c hc f P xs hx hw ht] at ha'
  have haR : (a : ℝ) ≤ 30 * Fintype.card (InteriorFace n w d ell hell word c hc f P) := by
    exact_mod_cast ha'
  have hp := partition_face_bound n w d ell hell word c hc f P xs hw ht part ha hgood hs hm hred hrad hb hM
  calc
    defectConstant α β δ * a ≤ defectConstant α β δ *
      (30 * Fintype.card (InteriorFace n w d ell hell word c hc f P)) := mul_le_mul_of_nonneg_left haR hk
    _ = 30 * (defectConstant α β δ * Fintype.card (InteriorFace n w d ell hell word c hc f P)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeSmallPartition.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The random-data-independent cutoff for literal small interior fragments.
The genus-zero planar partition producer is proved, not a hypothesis. -/
theorem uniform_small_interior_partition (eta : ℝ) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧
    ∀ (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool) (ell : ℕ) (hell : 0 < ell)
      (word : Fin ell → Alphabet n)
      (c : Top n w → MacroGraph.graph.Dart → ℤ)
      (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → ℤ)
      (P : WalkPicture.{0} (target n w d ell hell word c hc f)),
      P.Simple → P.NoBigon → P.FrozenMapped (frozen n w d ell hell word c hc f) →
      ∃ (I : Type) (_ : Fintype I) (part : P.Face → I),
        (∀ i, Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ K) ∧
        (Fintype.card (RelativeCutContact P.pairing
          (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass)) : ℝ) ≤
          eta * Fintype.card (InteriorFace n w d ell hell word c hc f P) := by
  obtain ⟨K,hK,hh⟩ := uniform_genusZero_face_partition.{0} 15 eta heta
  refine ⟨K,hK,?_⟩
  intro n w d ell hell word c hc f P hs hb hm
  let U : Finset P.Face := Finset.univ.filter (Interior n w d ell hell word c hc f P)
  have hUm (F : P.Face) : F ∈ U ↔ Interior n w d ell hell word c hc f P F := by simp [U]
  have hd (F : P.Face) (hF : F ∈ U) :
      Nat.card {x : P.Dart // P.faceClass x = F} ≤ 15 := by
    have hi : ¬ (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) (P.index F.out) := by
      apply (interior_iff n w d ell hell word c hc f P F.out).mp
      rw [P.faceClass_out]
      exact (hUm F).mp hF
    have he : {x : P.Dart // P.faceClass x = F} ≃
        {x : P.Dart // P.pairing.face.SameCycle F.out x} :=
      Equiv.subtypeEquivRight (fun x => by
        rw [← P.faceClass_eq]
        exact ⟨fun h => (P.faceClass_out F).trans h.symm,
          fun h => h.symm.trans (P.faceClass_out F)⟩)
    rw [Nat.card_congr he,Nat.card_eq_fintype_card]
    exact exterior_interior_degree n w d ell hell (letterDart n w ∘ word)
      (letterWordClosed n w ell word) c hc f P hs hb hm F.out hi
  obtain ⟨I,inst,part,hsize,hcut⟩ := hh P.Dart P.pairing P.genusZero U hd
  let := inst
  have hcard : U.card = Fintype.card (InteriorFace n w d ell hell word c hc f P) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hUm)
  refine ⟨I,inst,part,?_,?_⟩
  · intro i
    have e : {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≃
        {F // F ∈ U.filter (fun x => part x = i)} := {
      toFun := fun F => ⟨F.val.val,Finset.mem_filter.mpr ⟨(hUm _).mpr F.val.property,F.property⟩⟩
      invFun := fun F => ⟨⟨F.val,(hUm _).mp (Finset.mem_filter.mp F.property).1⟩,
        (Finset.mem_filter.mp F.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr e,Fintype.card_coe]
    exact hsize i
  · rw [hcard] at hcut
    simp only [← Nat.card_eq_fintype_card] at hcut ⊢
    simpa only [hUm,Function.comp_apply,WalkPicture.faceClass,RelativeCutContact] using hcut

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/OriginalLinearFilling.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch WordPictures
open Occurrences.Shape
attribute [local instance] Classical.propDecidable

/-- Deterministic linear filling theorem, with a uniform cutoff for
all random tables and all original-letter null words, including the empty word. -/
theorem original_letter_linear_filling {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (ell : ℕ) (word : Fin ell → Alphabet n),
      PresentedGroup.mk (Relator n w d) (FreeGroup.mk (List.ofFn word)) = 1 →
      ∃ a, Homotopy (SimpleWordRelator n w d) (List.ofFn word) [] a ∧
        defectConstant α β δ * a ≤ 60 * (ell : ℝ) := by
  have hk := defectConstant_pos ha hb hd
  obtain ⟨K,hK,hpart⟩ := RelDisk.uniform_small_interior_partition
    (defectConstant α β δ / 4) (div_pos hk (by norm_num))
  refine ⟨8*K,Nat.mul_pos (by decide) hK,?_⟩
  intro n w d hgood ell word hnull
  rcases Nat.eq_zero_or_pos ell with he | hell
  · subst ell
    refine ⟨0,?_,by simp⟩
    simpa only [List.ofFn_zero] using (WordPictures.Homotopy.refl (R := SimpleWordRelator n w d) [])
  let c : Top n w → MacroGraph.graph.Dart → ℤ := fun _ _ => 0
  have hc : ∀ a e, c a e.symm = -c a e := by intros; simp [c]
  let f : FrozenCell n w d → ℤ := fun _ => 0
  obtain ⟨P,xs,hm,hs,hbig,hred,hrad,hboundary,hword,htag,_hor⟩ :=
    null_letter_word_normal_picture n w d ell word hell c hc f hnull
  obtain ⟨I,inst,part,hsize,hcut⟩ := hpart n w d ell hell word c hc f P hs hbig hm
  let := inst
  have hM (i : I) : 8 * Fintype.card
      {F : RelDisk.InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ 8*K :=
    Nat.mul_le_mul_left 8 (hsize i)
  have hface := RelDisk.partition_face_bound n w d ell hell word c hc f P xs hword htag
    part ha.le hgood hs hm hred hrad hbig hM
  obtain ⟨a,hfill,ha'⟩ := RelDisk.partition_filling_bound n w d ell hell word c hc f P
    xs hboundary hword htag part ha.le hk.le hgood hs hm hred hrad hbig hM
  refine ⟨a,hfill,?_⟩
  nlinarith

/-- The same theorem in list-word form, with an explicit positive
linear constant depending only on the fixed parameters. -/
theorem original_letter_linear_filling_list {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ (M : ℕ) (C : ℝ), 0 < M ∧ 0 < C ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ word : List (Alphabet n),
      PresentedGroup.mk (Relator n w d) (FreeGroup.mk word) = 1 →
      ∃ a, Homotopy (SimpleWordRelator n w d) word [] a ∧ (a : ℝ) ≤ C * word.length := by
  obtain ⟨M,hM,hh⟩ := original_letter_linear_filling ha hb hd
  have hk := defectConstant_pos ha hb hd
  refine ⟨M,60 / defectConstant α β δ,hM,div_pos (by norm_num) hk,?_⟩
  intro n w d hgood word hnull
  have he : List.ofFn word.get = word := List.ofFn_get word
  obtain ⟨a,hfill,ha'⟩ := hh n w d hgood word.length word.get (by rwa [he])
  refine ⟨a,he ▸ hfill,?_⟩
  calc
    (a : ℝ) ≤ (60 * word.length) / defectConstant α β δ :=
      (le_div_iff₀ hk).mpr (by nlinarith)
    _ = _ := by ring

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/DiagramSampling.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.IncidenceTemplate
open CoreGeometry LetterPresentation ConeSkeleton PictureSwitch WordPictures
open Occurrences.Shape
attribute [local instance] Classical.propDecidable

/-- One cutoff simultaneously enforces the original-letter linear filling and
unbounded closed-picture chain vanishing. It is selected before each alphabet
and realization. -/
def diagramCutoff (m : ℕ) : ℕ :=
  max (original_letter_linear_filling_list (samplingParameter_pos m)
      (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
      (samplingParameter_pos m)).choose
    (uniform_closed_picture_chain_zero.{0,0} (samplingParameter_pos m)
      (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
      (samplingParameter_pos m)).choose

def diagramSelectedStage (m : ℕ) : SamplingStage m (samplingParameter m) :=
  rankSelectedStage diagramCutoff m

/-- Every selected realization has an actual finite-letter linear Dehn bound,
not a radius-limited or surrogate-picture estimate. -/
theorem diagramSelectedStage_linear (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ word : List (LetterPresentation.Alphabet (diagramSelectedStage m).size),
      PresentedGroup.mk (Relator (diagramSelectedStage m).size (diagramSelectedStage m).master
        (diagramSelectedStage m).six) (FreeGroup.mk word) = 1 →
      ∃ a, WordPictures.Homotopy (SimpleWordRelator (diagramSelectedStage m).size
        (diagramSelectedStage m).master (diagramSelectedStage m).six) word [] a ∧
        (a : ℝ) ≤ C * word.length := by
  let h := original_letter_linear_filling_list (samplingParameter_pos m)
    (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
    (samplingParameter_pos m)
  obtain ⟨C,_hM,hC,hh⟩ := h.choose_spec
  refine ⟨C,hC,?_⟩
  apply hh (diagramSelectedStage m).size (diagramSelectedStage m).master (diagramSelectedStage m).six
  exact (rankSelectedStage_good diagramCutoff m).mono (le_max_left _ _)

/-- The SAME selected arrays have vanishing chain for every closed mapped
picture and every abelian coefficient group. No bound on picture size remains.
This does NOT assert their topological asphericity. -/
theorem diagramSelectedStage_chain_zero (m : ℕ)
    (A : Type) [AddCommGroup A]
    (c : Top (diagramSelectedStage m).size (diagramSelectedStage m).master →
      MacroGraph.graph.Dart → A)
    (hc : ∀ a e, c a e.symm = -c a e)
    (f : FrozenCell (diagramSelectedStage m).size (diagramSelectedStage m).master
      (diagramSelectedStage m).six → A)
    (P : WalkPicture.{0} (walkTarget (diagramSelectedStage m).size (diagramSelectedStage m).master
      (diagramSelectedStage m).six c hc f))
    (hm : P.FrozenMapped (walkFrozenTarget (diagramSelectedStage m).size
      (diagramSelectedStage m).master (diagramSelectedStage m).six c hc f)) : P.chain = 0 := by
  let h := uniform_closed_picture_chain_zero.{0,0} (samplingParameter_pos m)
    (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
    (samplingParameter_pos m)
  exact h.choose_spec.2 (diagramSelectedStage m).size (diagramSelectedStage m).master
    (diagramSelectedStage m).six
    ((rankSelectedStage_good diagramCutoff m).mono (le_max_right _ _)) A c hc f P hm

/-- The selected sequence retains ALL the probabilistic conditional sampling
laws used in the obstruction argument; no new sampling hypothesis is required. -/
theorem diagramSamplingSequence : SamplingSequence Field Admissible
    (SamplingStage.Alphabet diagramSelectedStage) (SamplingStage.Matches diagramSelectedStage)
    (SamplingStage.label diagramSelectedStage) :=
  SamplingStage.samplingSequence diagramSelectedStage

end HyperbolicObstruction.IncidenceTemplate
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/LiftedDiagramSampling.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.IncidenceTemplate
open CoreGeometry LetterPresentation ConeSkeleton PictureSwitch WordPictures
open Occurrences.Shape
attribute [local instance] Classical.propDecidable

/-- A single diagonal cutoff for filling and the full LIFTED chain statement.
Nothing about a future picture, action, word, or deck group is sampled later. -/
def finalDiagramCutoff (m : ℕ) : ℕ :=
  max (diagramCutoff m)
    (uniform_actual_lifted_chain_zero.{0,0,0} (samplingParameter_pos m)
      (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
      (samplingParameter_pos m)).choose

def finalDiagramStage (m : ℕ) : SamplingStage m (samplingParameter m) :=
  rankSelectedStage finalDiagramCutoff m

lemma finalDiagramStage_good (m : ℕ) :
    Occurrences.GoodUpTo (finalDiagramCutoff m) (samplingParameter m) (8*samplingParameter m)
      (samplingParameter m) (Sum.elim (finalDiagramStage m).master (finalDiagramStage m).six) :=
  rankSelectedStage_good finalDiagramCutoff m

/-- Finite-letter linear filling for the same final selected arrays. -/
theorem finalDiagramStage_linear (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ word : List (LetterPresentation.Alphabet (finalDiagramStage m).size),
      PresentedGroup.mk (Relator (finalDiagramStage m).size (finalDiagramStage m).master
        (finalDiagramStage m).six) (FreeGroup.mk word) = 1 →
      ∃ a, WordPictures.Homotopy (SimpleWordRelator (finalDiagramStage m).size
        (finalDiagramStage m).master (finalDiagramStage m).six) word [] a ∧
        (a : ℝ) ≤ C * word.length := by
  let h := original_letter_linear_filling_list (samplingParameter_pos m)
    (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
    (samplingParameter_pos m)
  obtain ⟨C,_hM,hC,hh⟩ := h.choose_spec
  refine ⟨C,hC,?_⟩
  apply hh (finalDiagramStage m).size (finalDiagramStage m).master (finalDiagramStage m).six
  exact (finalDiagramStage_good m).mono ((le_max_left _ _).trans (le_max_left _ _))

/-- All lifted cellular coefficients vanish for every mapped spherical picture
for the final selected arrays. Unlike projected chain sums, coefficients for
different deck translates of one cell may be chosen independently. -/
theorem finalDiagramStage_lifted_chain_zero (m : ℕ)
    (G : Type) [Group G] (A : Type) [AddCommGroup A]
    (voltage : Dart (finalDiagramStage m).size (finalDiagramStage m).master → G)
    (hv : ∀ e, voltage (rev (finalDiagramStage m).size (finalDiagramStage m).master e) = (voltage e)⁻¹)
    (hcell : ∀ a : Cell (finalDiagramStage m).size (finalDiagramStage m).master (finalDiagramStage m).six,
      (List.ofFn (fun i => voltage (side (finalDiagramStage m).size (finalDiagramStage m).master
        (finalDiagramStage m).six a i))).prod = 1)
    (c : G → Top (finalDiagramStage m).size (finalDiagramStage m).master → MacroGraph.graph.Dart → A)
    (hc : ∀ g a e, c g a e.symm = -c g a e)
    (f : G → FrozenCell (finalDiagramStage m).size (finalDiagramStage m).master (finalDiagramStage m).six → A)
    (P : WalkPicture.{0} (liftedWalkTarget (finalDiagramStage m).size (finalDiagramStage m).master
      (finalDiagramStage m).six voltage hv hcell c hc f))
    (hm : P.FrozenMapped (liftedFrozenTarget (finalDiagramStage m).size (finalDiagramStage m).master
      (finalDiagramStage m).six voltage hv hcell c hc f)) : P.chain = 0 := by
  let h := uniform_actual_lifted_chain_zero.{0,0,0} (samplingParameter_pos m)
    (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
    (samplingParameter_pos m)
  exact h.choose_spec.2 (finalDiagramStage m).size (finalDiagramStage m).master (finalDiagramStage m).six
    ((finalDiagramStage_good m).mono (le_max_right _ _)) G A voltage hv hcell c hc f P hm

theorem finalDiagramSamplingSequence : SamplingSequence Field Admissible
    (SamplingStage.Alphabet finalDiagramStage) (SamplingStage.Matches finalDiagramStage)
    (SamplingStage.label finalDiagramStage) :=
  SamplingStage.samplingSequence finalDiagramStage

/-- If every selected letter group is infinite, then all sufficiently late
groups admit no geometric CAT(0) action. -/
theorem finalDiagramStage_eventually_noAction
    [∀ m, Infinite (SamplingStage.LetterGroup finalDiagramStage m)] :
    ∀ᶠ m in Filter.atTop, NoGeometricCATZeroAction (SamplingStage.LetterGroup finalDiagramStage m) :=
  SamplingStage.eventually_noAction finalDiagramStage

end HyperbolicObstruction.IncidenceTemplate
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/LiftedBasis.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u v

/-- One (unoriented) elementary top triangle per actual macro edge. The finite
vertex numbering only chooses signs; it does not identify different edges. -/
abbrev MacroCell := {e : Sym2 MacroGraph.Vertex // e ∈ MacroGraph.graph.edgeSet}

def macroCell (e : MacroGraph.graph.Dart) : MacroCell := ⟨e.edge,e.edge_mem⟩
lemma macroCell_symm (e : MacroGraph.graph.Dart) : macroCell e.symm = macroCell e := by
  apply Subtype.ext
  exact e.edge_symm

def macroOrientation (e : MacroGraph.graph.Dart) : ℤ :=
  if Fintype.equivFin MacroGraph.Vertex e.fst < Fintype.equivFin MacroGraph.Vertex e.snd
    then 1 else -1

lemma macroOrientation_symm (e : MacroGraph.graph.Dart) :
    macroOrientation e.symm = -macroOrientation e := by
  have hne : Fintype.equivFin MacroGraph.Vertex e.fst ≠ Fintype.equivFin MacroGraph.Vertex e.snd :=
    fun h => e.fst_ne_snd ((Fintype.equivFin _).injective h)
  change (if Fintype.equivFin MacroGraph.Vertex e.snd < Fintype.equivFin MacroGraph.Vertex e.fst
    then (1:ℤ) else -1) = - (if Fintype.equivFin MacroGraph.Vertex e.fst <
      Fintype.equivFin MacroGraph.Vertex e.snd then 1 else -1)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]; norm_num

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool) (G : Type v)

/-- Integral chains with independent coordinates for every deck translate of
an elementary top triangle, fan triangle, square, or six-cell. No topological
realization or equation on these chains is part of the definition. -/
abbrev LiftedCellularChain := (G × ((Top n w × MacroCell) ⊕ FrozenCell n w d)) →₀ ℤ

def liftedTopBasis (g : G) (a : Top n w) (e : MacroGraph.graph.Dart) :
    LiftedCellularChain n w d G :=
  Finsupp.single (g,Sum.inl (a,macroCell e)) (macroOrientation e)

lemma liftedTopBasis_symm (g : G) (a : Top n w) (e : MacroGraph.graph.Dart) :
    liftedTopBasis n w d G g a e.symm = -liftedTopBasis n w d G g a e := by
  simp only [liftedTopBasis,macroCell_symm,macroOrientation_symm,Finsupp.single_neg]

def liftedFrozenBasis (g : G) (a : FrozenCell n w d) : LiftedCellularChain n w d G :=
  Finsupp.single (g,Sum.inr a) 1

variable [Group G] (voltage : Dart n w → G)
  (hv : ∀ e, voltage (rev n w e) = (voltage e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => voltage (side n w d a i))).prod = 1)

def integralLiftedTarget := liftedWalkTarget n w d voltage hv hcell
  (liftedTopBasis n w d G) (liftedTopBasis_symm n w d G) (liftedFrozenBasis n w d G)

def integralLiftedFrozenTarget := liftedFrozenTarget n w d voltage hv hcell
  (liftedTopBasis n w d G) (liftedTopBasis_symm n w d G) (liftedFrozenBasis n w d G)

/-- The entire signed integral lifted cell vector vanishes, not just a scalar
augmentation. -/
theorem uniform_integral_lifted_chain_zero {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (G : Type v) [Group G] (voltage : Dart n w → G)
        (hv : ∀ e, voltage (rev n w e) = (voltage e)⁻¹)
        (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => voltage (side n w d a i))).prod = 1)
        (P : WalkPicture.{u} (integralLiftedTarget n w d G voltage hv hcell)),
        P.FrozenMapped (integralLiftedFrozenTarget n w d G voltage hv hcell) → P.chain = 0 := by
  obtain ⟨M,hM,hh⟩ := uniform_actual_lifted_chain_zero.{u,v,v} ha hb hd
  refine ⟨M,hM,?_⟩
  intro n w d hgood G _ voltage hv hcell P hm
  exact hh n w d hgood G (LiftedCellularChain n w d G) voltage hv hcell
    (liftedTopBasis n w d G) (liftedTopBasis_symm n w d G) (liftedFrozenBasis n w d G) P hm

/-- The same final sampled arrays have the integral lifted-chain conclusion,
with no additional event or a posteriori choice of presentation. -/
theorem finalDiagramStage_integral_chain_zero (m : ℕ)
    (G : Type) [Group G]
    (voltage : Dart (finalDiagramStage m).size (finalDiagramStage m).master → G)
    (hv : ∀ e, voltage (rev (finalDiagramStage m).size (finalDiagramStage m).master e) = (voltage e)⁻¹)
    (hcell : ∀ a : Cell (finalDiagramStage m).size (finalDiagramStage m).master (finalDiagramStage m).six,
      (List.ofFn (fun i => voltage (side (finalDiagramStage m).size (finalDiagramStage m).master
        (finalDiagramStage m).six a i))).prod = 1)
    (P : WalkPicture.{0} (integralLiftedTarget (finalDiagramStage m).size (finalDiagramStage m).master
      (finalDiagramStage m).six G voltage hv hcell))
    (hm : P.FrozenMapped (integralLiftedFrozenTarget (finalDiagramStage m).size (finalDiagramStage m).master
      (finalDiagramStage m).six G voltage hv hcell)) : P.chain = 0 :=
  finalDiagramStage_lifted_chain_zero m G _ voltage hv hcell _
    (liftedTopBasis_symm _ _ _ G) _ P hm

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/LetterCover.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The actual original marked presentation supplies the deck labels, via
fixed fan routes; the larger auxiliary polygon bouquet group is not used. -/
def letterVoltage (e : Dart n w) : LetterPresentation.Group n w d :=
  PresentedGroup.mk (Relator n w d) (FreeGroup.mk (collapse n w e))

lemma letterVoltage_rev (e : Dart n w) :
    letterVoltage n w d (rev n w e) = (letterVoltage n w d e)⁻¹ := by
  simp only [letterVoltage,collapse_rev,← FreeGroup.inv_mk,map_inv]

lemma letterVoltage_word (z : List (Dart n w)) :
    (z.map (letterVoltage n w d)).prod =
      PresentedGroup.mk (Relator n w d) (FreeGroup.mk (z.flatMap (collapse n w))) := by
  induction z with
  | nil => simp only [List.map_nil,List.prod_nil,List.flatMap_nil,← FreeGroup.one_eq_mk,map_one]
  | cons e z ih =>
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons,← FreeGroup.mul_mk,map_mul,← ih]
    rfl

lemma letterVoltage_cell (a : Cell n w d) :
    (List.ofFn (fun i => letterVoltage n w d (side n w d a i))).prod = 1 := by
  have heq := letterVoltage_word n w d (List.ofFn (side n w d a))
  simp only [List.map_ofFn,Function.comp_def] at heq
  rw [heq]
  obtain ⟨_, _, filling⟩ := cell_collapse_filling n w d a
  have he := WordPictures.sound filling
  apply PresentedGroup.mk_eq_one_iff.mpr
  have hm := PresentedGroup.mk_eq_one_iff.mp he
  rw [simple_presentation_normalClosure] at hm
  exact hm

lemma letterVoltage_letter (a : Alphabet n) :
    letterVoltage n w d (letterDart n w a) = LetterPresentation.letter n w d a := by
  simp only [letterVoltage,collapse_letter,LetterPresentation.letter,freeLetter_mk]

/-- A fully constructed cover target for the actual letter quotient. Its
relation equations are theorems, not assumptions of the chain conclusion. -/
def letterGroupCover := actualCellCover n w d (letterVoltage n w d)
  (letterVoltage_rev n w d) (letterVoltage_cell n w d)

def letterIntegralTarget := integralLiftedTarget n w d (LetterPresentation.Group n w d)
  (letterVoltage n w d) (letterVoltage_rev n w d) (letterVoltage_cell n w d)

def letterIntegralFrozenTarget := integralLiftedFrozenTarget n w d (LetterPresentation.Group n w d)
  (letterVoltage n w d) (letterVoltage_rev n w d) (letterVoltage_cell n w d)

/-- Uniformly in every realization of the original arrays, not a scalar
projection and not a conclusion conditional on cover equations. -/
theorem uniform_letter_integral_chain_zero {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ P : WalkPicture.{u} (letterIntegralTarget n w d),
        P.FrozenMapped (letterIntegralFrozenTarget n w d) → P.chain = 0 := by
  obtain ⟨M,hM,hh⟩ := uniform_integral_lifted_chain_zero.{u,0} ha hb hd
  refine ⟨M,hM,?_⟩
  intro n w d hgood P hm
  exact hh n w d hgood _ _ (letterVoltage_rev n w d) (letterVoltage_cell n w d) P hm

/-- For the SAME independently sampled presentation, every spherical picture
with its actual original-group lift has zero full integral cell vector.
Infinitude and identification with the topological universal cover are NOT
asserted by this combinatorial theorem. -/
theorem finalDiagramStage_letter_chain_zero (m : ℕ)
    (P : WalkPicture.{0} (letterIntegralTarget (finalDiagramStage m).size
      (finalDiagramStage m).master (finalDiagramStage m).six))
    (hm : P.FrozenMapped (letterIntegralFrozenTarget (finalDiagramStage m).size
      (finalDiagramStage m).master (finalDiagramStage m).six)) : P.chain = 0 :=
  finalDiagramStage_integral_chain_zero m _ _
    (letterVoltage_rev _ _ _) (letterVoltage_cell _ _ _) P hm

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ElementaryCone.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable

lemma macroCell_representative (c : MacroCell) :
    ∃ e : MacroGraph.graph.Dart, macroCell e = c ∧ macroOrientation e = 1 := by
  have h : ∃ e : MacroGraph.graph.Dart, macroCell e = c := by
    rcases c with ⟨c,hc⟩
    induction c using Sym2.inductionOn with
    | hf a b => exact ⟨⟨(a,b),hc⟩,rfl⟩
  obtain ⟨e,he⟩ := h
  by_cases ho : macroOrientation e = 1
  · exact ⟨e,he,ho⟩
  · refine ⟨e.symm,(macroCell_symm e).trans he,?_⟩
    rw [macroOrientation_symm]
    have hn : macroOrientation e = -1 := by
      have hh : macroOrientation e = 1 ∨ macroOrientation e = -1 := by
        unfold macroOrientation
        split_ifs <;> simp
      exact hh.resolve_left ho
    rw [hn]; norm_num

/-- A canonical positive orientation, with exactly ONE elementary triangle
per unoriented macro edge. No redundant simple-cycle disks are introduced. -/
def macroCellDart (c : MacroCell) : MacroGraph.graph.Dart := (macroCell_representative c).choose
lemma macroCellDart_cell (c : MacroCell) : macroCell (macroCellDart c) = c :=
  (macroCell_representative c).choose_spec.1
lemma macroCellDart_orientation (c : MacroCell) : macroOrientation (macroCellDart c) = 1 :=
  (macroCell_representative c).choose_spec.2

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The actual pre-compression finite incidence data:
old fan apices, separate top apices, every labelled radial edge, and elementary
triangles. This data is not claimed to be a constructed topological CW space. -/
abbrev ElementaryVertex := Vertex n w ⊕ Top n w
abbrev ElementaryEdge := Edge n w ⊕ (Top n w × MacroGraph.Vertex)
abbrev ElementaryDart := ElementaryEdge n w × Bool
abbrev ElementaryCell := (Top n w × MacroCell) ⊕ FrozenCell n w d

def elementaryOld (e : Dart n w) : ElementaryDart n w := (.inl e.1,e.2)
def elementaryRev (e : ElementaryDart n w) : ElementaryDart n w := (e.1,!e.2)
def elementaryStart : ElementaryDart n w → ElementaryVertex n w
  | (.inl e,b) => .inl (start n w (e,b))
  | (.inr a,true) => .inr a.1
  | (.inr a,false) => .inl (macroVertex n w a.1 a.2)

lemma elementaryRev_rev (e : ElementaryDart n w) :
    elementaryRev n w (elementaryRev n w e) = e := by
  rcases e with ⟨e,b⟩; cases b <;> rfl

lemma elementaryOld_rev (e : Dart n w) :
    elementaryOld n w (rev n w e) = elementaryRev n w (elementaryOld n w e) := rfl

/-- The three literal sides of a top cone triangle, including its two new
radial edges; arbitrary repeated OLD endpoints remain allowed. -/
def elementaryTriangle (a : Top n w) (e : MacroGraph.graph.Dart) : Fin 3 → ElementaryDart n w :=
  ![(.inr (a,e.fst),true), elementaryOld n w (macroStep n w a e.adj), (.inr (a,e.snd),false)]

lemma elementaryTriangle_closed (a : Top n w) (e : MacroGraph.graph.Dart) (i : Fin 3) :
    elementaryStart n w (elementaryTriangle n w a e (finRotate 3 i)) =
      elementaryStart n w (elementaryRev n w (elementaryTriangle n w a e i)) := by
  fin_cases i
  · change Sum.inl (start n w (macroStep n w a e.adj)) = Sum.inl (macroVertex n w a e.fst)
    exact congrArg Sum.inl (macroStep_start n w a e.adj)
  · change Sum.inl (macroVertex n w a e.snd) = Sum.inl (start n w (rev n w (macroStep n w a e.adj)))
    exact congrArg Sum.inl (macroStep_end n w a e.adj).symm
  · rfl

def elementarySize : ElementaryCell n w d → ℕ
  | .inl _ => 3
  | .inr a => (frozenBoundary n w d).size a

def elementarySide : (a : ElementaryCell n w d) → Fin (elementarySize n w d a) → ElementaryDart n w
  | .inl a => elementaryTriangle n w a.1 (macroCellDart a.2)
  | .inr a => fun i => elementaryOld n w ((frozenBoundary n w d).label a i)

/-- Full boundary certificate for the actual elementary two-cells. -/
def elementaryBoundary : PolygonTarget.Boundary (ElementaryCell n w d) (ElementaryDart n w)
    (ElementaryVertex n w) where
  size := elementarySize n w d
  positive := by rintro (a|a); exact Nat.zero_lt_succ _; exact (frozenBoundary n w d).positive a
  label := elementarySide n w d
  start := elementaryStart n w
  rev := elementaryRev n w
  inv := elementaryRev_rev n w
  closed := by
    rintro (a|a) i
    · exact elementaryTriangle_closed n w a.1 (macroCellDart a.2) i
    · exact congrArg Sum.inl ((frozenBoundary n w d).closed a i)

/-- The elementary cells have the SAME independent lift indices as the
integral chain endpoint, not the redundant auxiliary polygon-cell indices. -/
lemma elementaryCell_eq_chain_index :
    ElementaryCell n w d = ((Top n w × MacroCell) ⊕ FrozenCell n w d) := rfl

variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)

/-- Extension to the actual top radial edges. Deck coordinates of a top lift
are measured at its apex, so all of its elementary triangles have the same
apex coordinate used by `LiftedCellularChain`. -/
def elementaryVoltage : ElementaryDart n w → G
  | (.inl e,b) => v (e,b)
  | (.inr a,true) => macroPotential n w v a.1 a.2
  | (.inr a,false) => (macroPotential n w v a.1 a.2)⁻¹

include hv in
lemma elementaryVoltage_rev (e : ElementaryDart n w) :
    elementaryVoltage n w v (elementaryRev n w e) = (elementaryVoltage n w v e)⁻¹ := by
  rcases e with ⟨e|a,b⟩
  · exact hv (e,b)
  · cases b <;> simp [elementaryVoltage,elementaryRev]

include hv hcell in
lemma elementaryVoltage_triangle (a : Top n w) (e : MacroGraph.graph.Dart) :
    (List.ofFn (fun i => elementaryVoltage n w v (elementaryTriangle n w a e i))).prod = 1 := by
  have he := macroPotential_edge n w d v hv hcell a e.adj
  simp only [elementaryTriangle,List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    List.prod_cons,List.prod_nil,elementaryOld,elementaryVoltage,mul_one]
  rw [← mul_assoc,he,mul_inv_cancel]

include hv hcell in
lemma elementaryVoltage_cell (a : ElementaryCell n w d) :
    (List.ofFn (fun i => elementaryVoltage n w v (elementarySide n w d a i))).prod = 1 := by
  rcases a with a|a
  · exact elementaryVoltage_triangle n w d v hv hcell a.1 (macroCellDart a.2)
  · exact hcell (frozenCell n w d a)

/-- Unconditional original-group values on the actual pre-compression cells. -/
lemma elementaryLetterVoltage_cell (a : ElementaryCell n w d) :
    (List.ofFn (fun i => elementaryVoltage n w (letterVoltage n w d)
      (elementarySide n w d a i))).prod = 1 :=
  elementaryVoltage_cell n w d (letterVoltage n w d)
    (letterVoltage_rev n w d) (letterVoltage_cell n w d) a

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ElementaryCover.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)

/-- Deck offset from the specified basepoint of each literal elementary cell.
For a triangle, that basepoint is its top apex; for a frozen cell it is the
initial vertex of the fixed boundary indexing. -/
def elementaryOffset (a : ElementaryCell n w d) (i : Fin (elementarySize n w d a)) : G :=
  ((List.ofFn (fun j => elementaryVoltage n w v (elementarySide n w d a j))).take i.val).prod

include hv hcell in
lemma elementaryOffset_next (a : ElementaryCell n w d) (i : Fin (elementarySize n w d a)) :
    elementaryOffset n w d v a (finRotate _ i) =
      elementaryOffset n w d v a i * elementaryVoltage n w v (elementarySide n w d a i) :=
  group_prefix_rotate _ (elementaryVoltage_cell n w d v hv hcell a) i

/-- Apex coordinate of a triangle lift is exactly its independent chain index. -/
lemma elementaryOffset_triangle_zero (a : Top n w) (c : MacroCell) :
    elementaryOffset n w d v (.inl (a,c)) (0 : Fin 3) = 1 := rfl

lemma elementaryOffset_triangle_one (a : Top n w) (c : MacroCell) :
    elementaryOffset n w d v (.inl (a,c)) (1 : Fin 3) =
      macroPotential n w v a (macroCellDart c).fst := by
  change ((List.ofFn (fun j : Fin 3 => elementaryVoltage n w v
    (elementaryTriangle n w a (macroCellDart c) j))).take 1).prod = _
  simp [elementaryTriangle,List.ofFn_succ,elementaryVoltage]

include hv hcell in
lemma elementaryOffset_triangle_two (a : Top n w) (c : MacroCell) :
    elementaryOffset n w d v (.inl (a,c)) (2 : Fin 3) =
      macroPotential n w v a (macroCellDart c).snd := by
  have he := macroPotential_edge n w d v hv hcell a (macroCellDart c).adj
  change ((List.ofFn (fun j : Fin 3 => elementaryVoltage n w v
    (elementaryTriangle n w a (macroCellDart c) j))).take 2).prod = _
  simpa [elementaryTriangle,List.ofFn_succ,elementaryVoltage,elementaryOld] using he

/-- Literal elementary boundary incidence in the voltage cover, at every deck
translate, including the wraparound side. No covering-space or CW-realization
assertion is made by this finite incidence construction. -/
def elementaryLiftedBoundary : PolygonTarget.Boundary
    (G × ElementaryCell n w d) (G × ElementaryDart n w) (G × ElementaryVertex n w) where
  size a := elementarySize n w d a.2
  positive a := (elementaryBoundary n w d).positive a.2
  label a i := (a.1 * elementaryOffset n w d v a.2 i, elementarySide n w d a.2 i)
  start e := (e.1, elementaryStart n w e.2)
  rev e := (e.1 * elementaryVoltage n w v e.2, elementaryRev n w e.2)
  inv e := by
    apply Prod.ext
    · simp only [elementaryVoltage_rev n w v hv,mul_inv_cancel_right]
    · exact elementaryRev_rev n w e.2
  closed a i := by
    apply Prod.ext
    · exact (congrArg (a.1 * ·) (elementaryOffset_next n w d v hv hcell a.2 i)).trans
        (mul_assoc _ _ _).symm
    · exact (elementaryBoundary n w d).closed a.2 i

/-- The actual original quotient supplies every triangle and frozen-cell lift;
no relator equations or nonvacuity properties are added as hypotheses. -/
def elementaryLetterLiftedBoundary :=
  elementaryLiftedBoundary n w d (letterVoltage n w d)
    (letterVoltage_rev n w d) (letterVoltage_cell n w d)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.ActualRawCount
import OAI.Geometry.HyperbolicGroups.Fragment
import OAI.Geometry.HyperbolicGroups.PathInSet
import OAI.Geometry.HyperbolicGroups.WalkClasses
import OAI.Geometry.HyperbolicGroups.BalancedGrouping
import OAI.Geometry.HyperbolicGroups.DipoleStepChain

-- OAI/Geometry/HyperbolicGroups/ActualRawAccount.lean
section

namespace OAI

noncomputable section

open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma decorationSideIndex_card :
    Fintype.card (DecorationSideIndex n w d c hc f P select) =
      4 * actualSquareCount n w d c hc f P select + 6 * actualSixCount n w d c hc f P select := by
  rw [Fintype.card_sigma,Fintype.sum_sum_type]
  simp only [Fintype.card_prod,Fintype.card_fin]
  change (∑ q : Square n w, Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inl q)))) * 4) +
    (∑ q : Six n d, Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inr q)))) * 6) = _
  rw [← Finset.sum_mul,← Finset.sum_mul]
  change actualSquareCount n w d c hc f P select * 4 + actualSixCount n w d c hc f P select * 6 = _
  omega

lemma actual_raw_lower (hb : P.NoBigon) :
    (∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).payments) +
      actualTriangleCount n w d c hc f P select + 4 * actualSquareCount n w d c hc f P select +
      6 * actualSixCount n w d c hc f P select ≤ Fintype.card (ActualRawSide n w d c hc f P select) := by
  have hh := actual_raw_account_le n w d c hc f P select hs hm hred hrad hb
  change Fintype.card (AllPaymentIndex n w d c hc f P select hs hm hred hrad ⊕
    (AllTriangleIndex n w d c hc f P select hs hm hred hrad ⊕ DecorationSideIndex n w d c hc f P select)) ≤ _ at hh
  rw [Fintype.card_sum,Fintype.card_sum] at hh
  have hp : Fintype.card (AllPaymentIndex n w d c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).payments := by
    have h0 := allPaymentIndex_card n w d c hc f P select hs hm hred hrad
    simp only [← Nat.card_eq_fintype_card] at h0 ⊢
    convert h0 using 1
  have ht : Fintype.card (AllTriangleIndex n w d c hc f P select hs hm hred hrad) =
      actualTriangleCount n w d c hc f P select := by
    have h0 := (allTriangleIndex_card n w d c hc f P select hs hm hred hrad).trans
      (selectedTriangles_eq n w d c hc f P select hs hm hred hrad hb).symm
    simpa only [actualTriangleCount,← Nat.card_eq_fintype_card] using h0
  rw [hp,ht,decorationSideIndex_card n w d c hc f P select] at hh
  omega

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ActualFragment.lean
section

namespace OAI

noncomputable section

open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction
open IncidenceTemplate.Occurrences.Shape

lemma fragment_numeric_bound {α β δ : ℝ} (ha : 0 ≤ α)
    (T Q E V W S J I Br Bd : ℕ)
    (hI : (I : ℝ) ≤ ((3-β)-7*(2-α))*T + (2-α)*W + (2-δ)*E + (3-δ)*V)
    (hA : 3*(T : ℝ) + 2*((W : ℝ)-7*T) ≤ ((Q : ℝ)+S)/2 + 2*J)
    (hQ : Q ≤ 5*W) (hJ : 2*J ≤ Bd)
    (hR : S+Q+4*E+6*V ≤ Br+2*I) :
    defectConstant α β δ * (T+Q+E+V : ℕ) ≤ (Br+Bd : ℕ) := by
  have h1 : defectConstant α β δ ≤ β-7*α := min_le_left _ _
  have h2 : defectConstant α β δ ≤ α/5 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : defectConstant α β δ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hQ' : (Q : ℝ) ≤ 5*W := by exact_mod_cast hQ
  have hQa : α/5*(Q : ℝ) ≤ α*W := by nlinarith
  have ht1 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) T)
  have ht2 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) Q)
  have ht3 := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ (E:ℝ)+V by positivity)
  have hJ' : 2*(J : ℝ) ≤ Bd := by exact_mod_cast hJ
  have hR' : (S : ℝ)+Q+4*E+6*V ≤ (Br : ℝ)+2*I := by exact_mod_cast hR
  have hBr : (0 : ℝ) ≤ Br := Nat.cast_nonneg _
  push_cast
  nlinarith

namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

def actualFanWeight := ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).weight
def actualPayments := ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).payments
def actualPartialCount := ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).partialCount
def actualBoundary := Fintype.card (ActualRawBoundary n w d c hc f P select) +
  Fintype.card (RadialBoundarySide n w d c hc f P select)

lemma actual_contacts_le {M : ℕ} {α β δ : ℝ}
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (hM : 8 * actualArea n w d c hc f P select ≤ M) :
    (Fintype.card (ActualContact n w d c hc f P select) : ℝ) ≤
      ((3-β)-7*(2-α)) * actualTopCount n w d c hc f P select +
      (2-α) * actualFanWeight n w d c hc f P select hs hm hred hrad +
      (2-δ) * actualSquareCount n w d c hc f P select +
      (3-δ) * actualSixCount n w d c hc f P select := by
  have hl := actual_layer_bounds n w d c hc f P select hs hm hred hrad hb hM
  have hh := actual_contact_bound n w d c hc f P select hs hm hred hrad hgood hb
    (fun j => (hl j).1) (fun j => (hl j).2.1) (fun j => (hl j).2.2.1) (fun j => (hl j).2.2.2)
  dsimp only at hh
  have ht : (∑ a, ((actualWeights n w d c hc f P select hs hm hred hrad).top a : ℝ)) =
      actualTopCount n w d c hc f P select := by
    exact_mod_cast actual_weights_top n w d c hc f P select hs hm hred hrad
  have hf : (∑ b, ((actualWeights n w d c hc f P select hs hm hred hrad).fan b : ℝ)) =
      actualFanWeight n w d c hc f P select hs hm hred hrad := by
    exact_mod_cast actual_weights_fan n w d c hc f P select hs hm hred hrad
  have hq : (∑ q, ((actualWeights n w d c hc f P select hs hm hred hrad).square q : ℝ)) =
      actualSquareCount n w d c hc f P select := by
    exact_mod_cast actual_weights_square n w d c hc f P select hs hm hred hrad
  have hv : (∑ q, ((actualWeights n w d c hc f P select hs hm hred hrad).six q : ℝ)) =
      actualSixCount n w d c hc f P select := by
    exact_mod_cast actual_weights_six n w d c hc f P select hs hm hred hrad
  rwa [ht,hf,hq,hv] at hh

include hs hm hred hrad in
/-- The full fragment estimate for the literal normalized mixed
picture, for ANY selected faces. All counts, weights, normal fan links,
indexed coincidences and size bounds are produced, not assumed. -/
theorem actual_fragment_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (hM : 8 * actualArea n w d c hc f P select ≤ M) :
    defectConstant α β δ * actualArea n w d c hc f P select ≤
      actualBoundary n w d c hc f P select := by
  have hI := actual_contacts_le n w d c hc f P select hs hm hred hrad hgood hb hM
  have hA := actual_nominal_apex n w d c hc f P select hs hm hred hrad hb
  have hQ := actual_triangles_le n w d c hc f P select hs hm hred hrad
  have hJ := actual_partial_le n w d c hc f P select hs hm hred hrad
  have hR := actual_raw_lower n w d c hc f P select hs hm hred hrad hb
  have hC := actual_boundary_contacts_eq n w d c hc f P select
  rw [← hC] at hR
  have hT := selectedTriangles_eq n w d c hc f P select hs hm hred hrad hb
  have hu : @Finset.univ (Fan n w) (Subtype.fintype _) =
      @Finset.univ (Fan n w) inferInstance := by ext x; simp
  try simp only [hu] at hA hQ hJ hT
  have hA' : 3*(actualTopCount n w d c hc f P select : ℝ) +
      2*((actualFanWeight n w d c hc f P select hs hm hred hrad : ℝ)-7*actualTopCount n w d c hc f P select) ≤
      ((actualTriangleCount n w d c hc f P select : ℝ)+actualPayments n w d c hc f P select hs hm hred hrad)/2 +
      2*actualPartialCount n w d c hc f P select hs hm hred hrad := by
    have ht' : (∑ b : Fan n w, ((indexedFanData n w d c hc f P select b hs hm hred hrad).triangles : ℝ)) =
        actualTriangleCount n w d c hc f P select := by
      have ht0 : (∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).triangles) =
          actualTriangleCount n w d c hc f P select := by
        simpa only [actualTriangleCount,← Nat.card_eq_fintype_card] using hT.symm
      exact_mod_cast ht0
    simpa only [actualTopCount,actualFanWeight,actualPayments,actualPartialCount,Nat.cast_sum,ht',← Nat.card_eq_fintype_card] using hA
  have hQ' : actualTriangleCount n w d c hc f P select ≤
      5 * actualFanWeight n w d c hc f P select hs hm hred hrad := by
    change Fintype.card (SelectedTriangleFace n w d c hc f P select) ≤ _
    rw [hT]
    simpa only [actualFanWeight] using hQ
  change 2 * actualPartialCount n w d c hc f P select hs hm hred hrad ≤ _ at hJ
  rw [actual_area_eq n w d c hc f P select]
  exact fragment_numeric_bound ha _ _ _ _ _ _ _ _ _ _ hI hA' hQ' hJ hR

end ConeSkeleton
end HyperbolicObstruction
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ActualPartition.lean
section

namespace OAI

noncomputable section

open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma actual_boundary_card (select : P.Face → Bool) :
    actualBoundary n w d c hc f P select =
      Fintype.card {x : P.Dart // select (P.faceClass x) = true ∧
        select (P.faceClass (P.pairing.edge x)) ≠ true} := by
  rw [actualBoundary,← Fintype.card_sum]
  let g : ActualRawBoundary n w d c hc f P select ⊕ RadialBoundarySide n w d c hc f P select →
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
    cases hr : isLetter n w (walkLabel n w d (P.index x)) with
    | false => exact ⟨.inr ⟨x,hr,hx,he⟩,rfl⟩
    | true => exact ⟨.inl ⟨x,hr,hx,he⟩,rfl⟩

variable {I : Type*} [Fintype I] (part : P.Face → I)

def partSelect (i : I) (F : P.Face) : Bool := decide (part F = i)

omit [Fintype I] in
lemma part_area (i : I) : actualArea n w d c hc f P (partSelect n w d c hc f P part i) =
    Fintype.card {F : P.Face // part F = i} := by
  apply Fintype.card_congr (Equiv.subtypeEquivRight _)
  intro F
  simp only [partSelect,decide_eq_true_eq]

omit [Fintype I] in
lemma part_boundary (i : I) : actualBoundary n w d c hc f P (partSelect n w d c hc f P part i) =
    Fintype.card (PartBoundary P.pairing (part ∘ P.faceClass) i) := by
  rw [actual_boundary_card]
  apply Fintype.card_congr (Equiv.subtypeEquivRight _)
  intro x
  simp [partSelect,Function.comp_apply]

lemma sum_part_area : (∑ i, actualArea n w d c hc f P (partSelect n w d c hc f P part i)) =
    Fintype.card P.Face := by
  simp only [part_area]
  exact sum_part_sizes part

lemma sum_part_boundary : (∑ i, actualBoundary n w d c hc f P (partSelect n w d c hc f P part i)) =
    2 * Fintype.card (CutContact P.pairing (part ∘ P.faceClass)) := by
  simp only [part_boundary]
  exact (PictureSwitch.sum_part_boundary P.pairing (part ∘ P.faceClass)).trans
    (cut_sides_twice P.pairing (part ∘ P.faceClass))

/-- Summing fragment bounds over a partition of faces bounds the total defect
by twice the number of cut contacts. -/
theorem actual_partition_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hM : ∀ i, 8 * Fintype.card {F : P.Face // part F = i} ≤ M) :
    defectConstant α β δ * Fintype.card P.Face ≤
      2 * (Fintype.card (CutContact P.pairing (part ∘ P.faceClass)) : ℝ) := by
  have hi (i : I) := actual_fragment_bound n w d c hc f P (partSelect n w d c hc f P part i)
    hs hm hred hrad ha hgood hb (by rw [part_area]; exact hM i)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hi i)
  rw [← Finset.mul_sum,← Nat.cast_sum,← Nat.cast_sum,sum_part_area,sum_part_boundary] at h
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ActualDegree.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma same_frozen_face {x y : P.Dart} {k : FrozenCell n w d} {o : Bool}
    {i : Fin ((frozenBoundary n w d).size k)} (hx : P.index x = .inr ⟨k,o,i⟩)
    (hxy : P.pairing.face.SameCycle x y) :
    ∃ o' i', P.index y = .inr ⟨k,o',i'⟩ := by
  have hk := walkKind_cycle n w d c hc f P hxy
  rw [hx] at hk
  cases hy : P.index y with
  | inl s => rw [hy] at hk; cases hk
  | inr s =>
    rcases s with ⟨k',o',i'⟩
    rw [hy] at hk
    have he : k = k' := Sum.inr.inj hk
    subst k'
    exact ⟨o',i',rfl⟩

lemma frozen_face_degree_le (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (x : P.Dart) (k : FrozenCell n w d) (o : Bool) (i : Fin ((frozenBoundary n w d).size k))
    (hx : P.index x = .inr ⟨k,o,i⟩) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y} ≤ 12 := by
  let F := {y : P.Dart // P.pairing.face.SameCycle x y}
  have hF (y : F) : ∃ p : Bool × Fin ((frozenBoundary n w d).size k), P.index y.val = .inr ⟨k,p.1,p.2⟩ := by
    obtain ⟨o',i',he⟩ := same_frozen_face n w d c hc f P hx y.property
    exact ⟨⟨o',i'⟩,he⟩
  let g : F → Bool × Fin ((frozenBoundary n w d).size k) := fun y => (hF y).choose
  have hg (y : F) : P.index y.val = .inr ⟨k,(g y).1,(g y).2⟩ := (hF y).choose_spec
  have hinj : Function.Injective g := by
    intro y z he
    apply Subtype.ext
    apply P.normalized_index_inj hs _ hm (y.property.symm.trans z.property)
    rw [hg,hg,he]
  have hcard := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hcard
  have hk : (frozenBoundary n w d).size k ≤ 6 := by rcases k with k | (k | k) <;> norm_num [frozenBoundary,frozenCell,size]
  exact hcard.trans (by omega)

/-- The uniform degree bound for the literal dual multigraph.
Degree counts side copies, so parallel edges and loops are not discarded. -/
theorem actual_face_degree_le (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f)) (F : P.Face) :
    Fintype.card {y : P.Dart // P.faceClass y = F} ≤ 15 := by
  have he : Fintype.card {y : P.Dart // P.faceClass y = F} =
      Fintype.card {y : P.Dart // P.pairing.face.SameCycle F.out y} := by
    apply Fintype.card_congr (Equiv.subtypeEquivRight _)
    intro y
    rw [← P.faceClass_eq,P.faceClass_out,eq_comm]
  rw [he]
  cases hx : P.index F.out with
  | inl s =>
    let B := mappedMacroPolygon n w d c hc f P hs hb F.out s.1 s.2 hx
    exact B.perimeter_le
  | inr s =>
    rcases s with ⟨k,o,i⟩
    exact (frozen_face_degree_le n w d c hc f P hs hm F.out k o i hx).trans (by decide)

/-- With a small sparse partition, the closed normal picture is empty. -/
theorem normal_empty_of_sparse_partition {I : Type*} [Fintype I] (part : P.Face → I)
    {K : ℕ} {α β δ η : ℝ} (ha : 0 < α) (hbeta : 7*α < β) (hd : 0 < δ)
    (heta : 2*η < defectConstant α β δ)
    (hgood : Occurrences.GoodUpTo (8*K) α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hsize : ∀ i, Fintype.card {F : P.Face // part F = i} ≤ K)
    (hcut : (Fintype.card (CutContact P.pairing (part ∘ P.faceClass)) : ℝ) ≤ η*Fintype.card P.Face) :
    IsEmpty P.Dart := by
  have halpha : 0 ≤ α := by
    have hdefect := defectConstant_pos ha hbeta hd
    have hbound : defectConstant α β δ ≤ α / 5 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hdefect, hbound]
  have h := actual_partition_bound n w d c hc f P part halpha hgood hs hm hred hrad hb
    (fun i => Nat.mul_le_mul_left 8 (hsize i))
  simp only [← Nat.card_eq_fintype_card] at h hcut
  have hz : (Nat.card P.Face : ℝ) = 0 := by
    have hnonneg := Nat.cast_nonneg (α := ℝ) (Nat.card P.Face)
    nlinarith
  have hf : Fintype.card P.Face = 0 := by rw [← Nat.card_eq_fintype_card]; exact_mod_cast hz
  have : IsEmpty P.Face := Fintype.card_eq_zero_iff.mp hf
  exact ⟨fun x => isEmptyElim (P.faceClass x)⟩

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureTriangulation.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}
namespace PictureMap
variable (M : PictureMap D)

/-- Three individually indexed sides for each old side: its old edge, and
two radii to the new center of the old face. This is literal face starring. -/
abbrev StarDart (D : Type*) := D ⊕ (D ⊕ D)

def starFace : Perm (StarDart D) where
  toFun := fun x => match x with
    | .inl x => .inr (.inl x)
    | .inr (.inl x) => .inr (.inr x)
    | .inr (.inr x) => .inl x
  invFun := fun x => match x with
    | .inl x => .inr (.inr x)
    | .inr (.inl x) => .inl x
    | .inr (.inr x) => .inr (.inl x)
  left_inv := by rintro (x | (x | x)) <;> rfl
  right_inv := by rintro (x | (x | x)) <;> rfl

def starEdgeFun : StarDart D → StarDart D
  | .inl x => .inl (M.edge x)
  | .inr (.inl x) => .inr (.inr (M.face x))
  | .inr (.inr x) => .inr (.inl (M.face⁻¹ x))

lemma starEdge_sq (x : StarDart D) : M.starEdgeFun (M.starEdgeFun x) = x := by
  rcases x with x | (x | x) <;> simp only [starEdgeFun,M.edge_edge,Perm.inv_def,
    Equiv.symm_apply_apply,Equiv.apply_symm_apply]

def starEdge : Perm (StarDart D) where
  toFun := M.starEdgeFun
  invFun := M.starEdgeFun
  left_inv := M.starEdge_sq
  right_inv := M.starEdge_sq

/-- A triangular rotation system obtained by starring every face; old edge
copies are preserved, and each old face has a distinct new center. -/
def triangulation : PictureMap (StarDart D) where
  face := starFace
  edge := M.starEdge
  edge_sq := by ext x; exact M.starEdge_sq x
  edge_ne := by
    rintro (x | (x | x)) h
    · exact M.edge_ne x (Sum.inl.inj h)
    · exact Sum.inr_ne_inl (Sum.inr.inj h)
    · exact Sum.inl_ne_inr (Sum.inr.inj h)

@[simp] lemma triangulation_face_left (x : D) :
    M.triangulation.face (.inl x) = .inr (.inl x) := rfl
@[simp] lemma triangulation_face_middle (x : D) :
    M.triangulation.face (.inr (.inl x)) = .inr (.inr x) := rfl
@[simp] lemma triangulation_face_right (x : D) :
    M.triangulation.face (.inr (.inr x)) = .inl x := rfl
@[simp] lemma triangulation_vertex_left (x : D) :
    M.triangulation.vertex (.inl x) = .inr (.inl (M.edge x)) := rfl
@[simp] lemma triangulation_vertex_middle (x : D) :
    M.triangulation.vertex (.inr (.inl x)) = .inl (M.face x) := rfl
@[simp] lemma triangulation_vertex_right (x : D) :
    M.triangulation.vertex (.inr (.inr x)) = .inr (.inr (M.face⁻¹ x)) := rfl

def starIndex : StarDart D → D := Sum.elim id (Sum.elim id id)

lemma star_face_to_left (x : StarDart D) :
    M.triangulation.face.SameCycle x (.inl (starIndex x)) := by
  rcases x with x | (x | x)
  · exact SameCycle.rfl
  · exact (SameCycle.rfl (x := Sum.inl x)).apply_left
  · exact (SameCycle.rfl (x := Sum.inr (Sum.inr x))).apply_right

lemma triangulation_face_cycle (x y : StarDart D) :
    M.triangulation.face.SameCycle x y ↔ starIndex x = starIndex y := by
  constructor
  · intro h
    apply sameCycle_one.mp (semiconj_perm_sameCycle
      (t := (1 : Perm D)) (j := starIndex) ?_ h)
    rintro (z | (z | z)) <;> rfl
  · intro h
    exact (M.star_face_to_left x).trans (by rw [h]; exact (M.star_face_to_left y).symm)

variable [DecidableEq D] [Fintype D]

lemma triangulation_face_cycles : cycles M.triangulation.face = (Fintype.card D : ℤ) := by
  rw [cycles_eq_card_classes,card_quotient_of_classifier _ starIndex M.triangulation_face_cycle ?_]
  · rw [Nat.card_eq_fintype_card]
  · intro x; exact ⟨.inl x,rfl⟩

/-- All new faces have exactly three sides, including when the old map had
loops, multiple edges, or monogons. -/
lemma triangulation_face_degree (x : StarDart D) :
    Fintype.card {y : StarDart D // M.triangulation.face.SameCycle x y} = 3 := by
  rw [Fintype.card_of_subtype
    ({.inl (starIndex x),.inr (.inl (starIndex x)),.inr (.inr (starIndex x))} : Finset (StarDart D))
    (by
      rintro (y | (y | y)) <;> rw [M.triangulation_face_cycle] <;>
        simp [starIndex,eq_comm])]
  simp

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureTriangulationEuler.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable (M : PictureMap D)

omit [DecidableEq D] in
lemma star_vertex_lift : SameCycle.setoid M.vertex ≤
    Setoid.comap Sum.inl (SameCycle.setoid M.triangulation.vertex) := by
  apply sameCycle_le_of_apply
  intro x
  have h : M.triangulation.vertex.SameCycle (.inl x)
      (M.triangulation.vertex (M.triangulation.vertex (.inl x))) :=
    SameCycle.rfl.apply_right.apply_right
  rw [M.triangulation_vertex_left,M.triangulation_vertex_middle] at h
  exact h

omit [DecidableEq D] [Fintype D] in
lemma star_center_lift {x y : D} (h : M.face.SameCycle x y) :
    M.triangulation.vertex.SameCycle (.inr (.inr x)) (.inr (.inr y)) :=
  semiconj_perm_sameCycle (f := M.face⁻¹) (t := M.triangulation.vertex)
    (j := fun x => Sum.inr (Sum.inr x)) (fun _ => rfl) h.inv

/-- The new vertices are exactly the old vertices plus the separate centers
of the old faces. This retains all original vertex identifications. -/
def starVertexClass : StarDart D → M.GraphVertex ⊕ Quotient (SameCycle.setoid M.face)
  | .inl x => .inl (M.vertexClass x)
  | .inr (.inl x) => .inl (M.vertexClass (M.face x))
  | .inr (.inr x) => .inr (Quotient.mk _ x)

omit [DecidableEq D] [Fintype D] in
lemma starVertexClass_step (z : StarDart D) :
    M.starVertexClass (M.triangulation.vertex z) = M.starVertexClass z := by
  rcases z with z | (z | z)
  · change Sum.inl (M.vertexClass (M.vertex z)) = Sum.inl (M.vertexClass z)
    exact congrArg Sum.inl (Quotient.sound SameCycle.rfl.apply_left)
  · rfl
  · change Sum.inr (Quotient.mk (SameCycle.setoid M.face) (M.face⁻¹ z)) =
      Sum.inr (Quotient.mk (SameCycle.setoid M.face) z)
    exact congrArg Sum.inr (Quotient.sound SameCycle.rfl.symm_apply_left)

omit [DecidableEq D] in
lemma star_vertex_cycle (x y : StarDart D) :
    M.triangulation.vertex.SameCycle x y ↔ M.starVertexClass x = M.starVertexClass y := by
  constructor
  · intro h
    exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (M.GraphVertex ⊕ Quotient (SameCycle.setoid M.face))))
      (j := M.starVertexClass) M.starVertexClass_step h)
  · rcases x with x | (x | x) <;> rcases y with y | (y | y)
    · intro h; exact M.star_vertex_lift (Quotient.exact (Sum.inl.inj h))
    · intro h
      have hh := M.star_vertex_lift (Quotient.exact (Sum.inl.inj h))
      change M.triangulation.vertex.SameCycle (.inl x)
        (M.triangulation.vertex (.inr (.inl y))) at hh
      exact hh.of_apply_right
    · intro h; exact False.elim (Sum.inl_ne_inr h)
    · intro h
      have hh := M.star_vertex_lift (Quotient.exact (Sum.inl.inj h))
      change M.triangulation.vertex.SameCycle
        (M.triangulation.vertex (.inr (.inl x))) (.inl y) at hh
      exact hh.of_apply_left
    · intro h
      have hh := M.star_vertex_lift (Quotient.exact (Sum.inl.inj h))
      change M.triangulation.vertex.SameCycle
        (M.triangulation.vertex (.inr (.inl x)))
        (M.triangulation.vertex (.inr (.inl y))) at hh
      exact hh.of_apply_left.of_apply_right
    · intro h; exact False.elim (Sum.inl_ne_inr h)
    · intro h; exact False.elim (Sum.inr_ne_inl h)
    · intro h; exact False.elim (Sum.inr_ne_inl h)
    · intro h; exact M.star_center_lift (Quotient.exact (Sum.inr.inj h))

omit [DecidableEq D] [Fintype D] in
lemma starVertexClass_surjective : Function.Surjective M.starVertexClass := by
  intro z
  rcases z with z | z
  · obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    exact ⟨.inl x,rfl⟩
  · obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    exact ⟨.inr (.inr x),rfl⟩

lemma triangulation_vertex_cycles : cycles M.triangulation.vertex = cycles M.vertex + cycles M.face := by
  rw [cycles_eq_card_classes,
    card_quotient_of_classifier _ M.starVertexClass M.star_vertex_cycle M.starVertexClass_surjective,
    Nat.card_sum,Nat.cast_add,← cycles_eq_card_classes,← cycles_eq_card_classes]

omit [DecidableEq D] in
lemma star_components_lift : M.components ≤ Setoid.comap Sum.inl M.triangulation.components := by
  apply M.components_le
  · intro x
    apply M.triangulation.components.trans'
      (M.triangulation.face_le_components
        (show M.triangulation.face.SameCycle (.inl x) (.inr (.inl x)) from SameCycle.rfl.apply_right))
    exact M.triangulation.vertex_le_components
      (show M.triangulation.vertex.SameCycle (.inr (.inl x)) (.inl (M.face x)) from SameCycle.rfl.apply_right)
  · intro x
    exact M.triangulation.edge_le_components
      (show M.triangulation.edge.SameCycle (.inl x) (.inl (M.edge x)) from SameCycle.rfl.apply_right)

def starComponent (x : StarDart D) : Quotient M.components :=
  Quotient.mk M.components (starIndex x)

omit [DecidableEq D] in
lemma star_components (x y : StarDart D) :
    M.triangulation.components x y ↔ M.starComponent x = M.starComponent y := by
  have hle : M.triangulation.components ≤ Setoid.ker M.starComponent := by
    apply M.triangulation.components_le
    · rintro (z | (z | z)) <;> rfl
    · rintro (z | (z | z))
      · exact Quotient.sound (M.edge_le_components SameCycle.rfl.apply_right)
      · exact Quotient.sound (M.face_le_components SameCycle.rfl.apply_right)
      · exact Quotient.sound (M.face_le_components SameCycle.rfl.symm_apply_right)
  refine ⟨fun h => hle h,?_⟩
  intro h
  exact M.triangulation.components.trans'
    (M.triangulation.face_le_components (M.star_face_to_left x))
    (M.triangulation.components.trans'
      (M.star_components_lift (Quotient.exact h))
      (M.triangulation.face_le_components (M.star_face_to_left y).symm))

omit [DecidableEq D] in
lemma triangulation_components_card : Nat.card (Quotient M.triangulation.components) =
    Nat.card (Quotient M.components) := by
  apply card_quotient_of_classifier _ M.starComponent M.star_components
  intro z
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  exact ⟨.inl x,rfl⟩

lemma triangulation_euler : M.triangulation.euler = M.euler := by
  obtain ⟨k,hk⟩ := M.card_darts_even
  rw [euler,euler,M.triangulation_vertex_cycles,M.triangulation_face_cycles]
  change cycles M.vertex + cycles M.face + (Fintype.card D : ℤ) -
    (Fintype.card (D ⊕ (D ⊕ D)) : ℤ) / 2 = _
  rw [Fintype.card_sum,Fintype.card_sum,Nat.cast_add,Nat.cast_add]
  omega

/-- Literal face starring preserves genus zero and connected-component count;
its dual is therefore a genuine degree-three genus-zero ribbon graph. -/
theorem triangulation_genusZero (h : M.GenusZero) : M.triangulation.GenusZero := by
  change M.triangulation.euler = 2*(Nat.card (Quotient M.triangulation.components) : ℤ)
  rw [M.triangulation_euler,M.triangulation_components_card]
  exact h

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureStarGraph.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

def starOldVertex : M.GraphVertex → M.triangulation.GraphVertex :=
  Quotient.map Sum.inl (fun _ _ h => M.star_vertex_lift h)

omit [DecidableEq D] in
lemma starOldVertex_class (x : D) : M.starOldVertex (M.vertexClass x) =
    M.triangulation.vertexClass (.inl x) := rfl

omit [DecidableEq D] in
lemma starOldVertex_injective : Function.Injective M.starOldVertex := by
  intro v w
  induction v using Quotient.inductionOn with | _ x =>
    induction w using Quotient.inductionOn with | _ y =>
      intro h
      have hh := (M.star_vertex_cycle (.inl x) (.inl y)).mp (Quotient.exact h)
      exact Sum.inl.inj hh

def starOldHom : M.underlyingGraph →g M.triangulation.underlyingGraph where
  toFun := M.starOldVertex
  map_rel' := by
    intro v w h
    obtain ⟨hne,x,rfl,rfl⟩ := h
    exact ⟨fun he => hne (M.starOldVertex_injective he),.inl x,rfl,rfl⟩

omit [DecidableEq D] in
lemma triangulation_connected (hc : M.underlyingGraph.Connected) :
    M.triangulation.underlyingGraph.Connected := by
  have : Nonempty M.triangulation.GraphVertex := by
    obtain ⟨v⟩ := hc.nonempty
    exact ⟨M.starOldVertex v⟩
  apply SimpleGraph.Connected.mk
  intro v w
  induction v using Quotient.inductionOn with | _ x =>
    induction w using Quotient.inductionOn with | _ y =>
      apply (M.triangulation.underlying_reachable_iff x y).mpr
      apply (M.star_components x y).mpr
      exact Quotient.sound ((M.underlying_reachable_iff _ _).mp (hc _ _))

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SeparatorRecursion.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite partition with a recorded set of removed separator vertices.
Edges between distinct labels must meet that set. This is only the recursive
combinatorial stage; no planar separator is supplied by this definition. -/
structure CutPartition (G : SimpleGraph V) (U : Finset V) (K : ℕ) where
  label : V → ℕ
  removed : Finset V
  removed_subset : removed ⊆ U
  small : ∀ i, (U.filter (fun x => label x = i)).card ≤ K
  edge_const : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → x ∉ removed → y ∉ removed → label x = label y

namespace CutPartition
variable {G : SimpleGraph V} {U : Finset V} {K : ℕ}

def trivial (h : U.card ≤ K) : CutPartition G U K where
  label := fun _ => 0
  removed := ∅
  removed_subset := Finset.empty_subset _
  small := fun i => (Finset.card_le_card (Finset.filter_subset _ _)).trans h
  edge_const := by intros; rfl

end CutPartition

def region (U : Finset V) (t : V → Fin 3) (i : Fin 3) := U.filter (fun x => t x = i)

omit [Fintype V] [DecidableEq V] in
lemma mem_region {U : Finset V} {t : V → Fin 3} {i : Fin 3} {x : V} :
    x ∈ region U t i ↔ x ∈ U ∧ t x = i := Finset.mem_filter

def vertexNumber (x : V) : ℕ := (Fintype.equivFin V x).val

omit [DecidableEq V] in
lemma vertexNumber_injective : Function.Injective (vertexNumber (V := V)) :=
  fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)

def coloredLabel (t : V → Fin 3) (p q : V → ℕ) (x : V) : ℕ :=
  if t x = 0 then 3 * vertexNumber x else if t x = 1 then 3 * p x + 1 else 3 * q x + 2

omit [DecidableEq V] in
lemma coloredLabel_mod (t : V → Fin 3) (p q : V → ℕ) (x : V) :
    coloredLabel t p q x % 3 = (t x).val := by
  have hx := (t x).isLt
  have h0 : t x = 0 ↔ (t x).val = 0 := Fin.ext_iff
  have h1 : t x = 1 ↔ (t x).val = 1 := Fin.ext_iff
  simp only [coloredLabel]
  split_ifs <;> omega

omit [DecidableEq V] in
lemma coloredLabel_tag {t : V → Fin 3} {p q : V → ℕ} {x y : V}
    (h : coloredLabel t p q x = coloredLabel t p q y) : t x = t y := by
  apply Fin.ext
  rw [← coloredLabel_mod t p q x,← coloredLabel_mod t p q y,h]

omit [DecidableEq V] in
lemma coloredLabel_zero {t : V → Fin 3} {p q : V → ℕ} {x y : V}
    (hx : t x = 0) (h : coloredLabel t p q x = coloredLabel t p q y) : x = y := by
  have hy : t y = 0 := (coloredLabel_tag h).symm.trans hx
  simp only [coloredLabel,hx,hy,ite_true] at h
  exact vertexNumber_injective (by omega)

omit [DecidableEq V] in
lemma coloredLabel_one {t : V → Fin 3} {p q : V → ℕ} {x y : V}
    (hx : t x = 1) (h : coloredLabel t p q x = coloredLabel t p q y) : p x = p y := by
  have hy : t y = 1 := (coloredLabel_tag h).symm.trans hx
  norm_num [coloredLabel,hx,hy] at h
  omega

omit [DecidableEq V] in
lemma coloredLabel_two {t : V → Fin 3} {p q : V → ℕ} {x y : V}
    (hx : t x = 2) (h : coloredLabel t p q x = coloredLabel t p q y) : q x = q y := by
  have hy : t y = 2 := (coloredLabel_tag h).symm.trans hx
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [coloredLabel,hx,hy,h20,h21,ite_false] at h
  omega

omit [Fintype V] [DecidableEq V] in
/-- The three literal regions partition the carrier. -/
lemma region_card (U : Finset V) (t : V → Fin 3) :
    (region U t 0).card + (region U t 1).card + (region U t 2).card = U.card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter U (Finset.univ : Finset (Fin 3)) t
  simp only [Finset.mem_univ,Finset.filter_true] at h
  simpa only [Fin.sum_univ_three,region] using h

lemma tag_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

namespace CutPartition
variable {G : SimpleGraph V} {U : Finset V} {K : ℕ} (t : V → Fin 3)
variable (P : CutPartition G (region U t 1) K) (Q : CutPartition G (region U t 2) K)

omit [DecidableEq V] in
lemma merge_small (hK : 0 < K) (i : ℕ) :
    (U.filter (fun x => coloredLabel t P.label Q.label x = i)).card ≤ K := by
  let F := U.filter (fun x => coloredLabel t P.label Q.label x = i)
  by_cases hF : F.Nonempty
  · obtain ⟨x,hxF⟩ := hF
    obtain ⟨hxU,hxi⟩ := Finset.mem_filter.mp hxF
    rcases tag_cases (t x) with hx | hx | hx
    · have hsub : F ⊆ {x} := by
        intro y hy
        obtain ⟨hyU,hyi⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_singleton.mpr (coloredLabel_zero hx (hxi.trans hyi.symm)).symm
      exact (Finset.card_le_card hsub).trans (by simpa only [Finset.card_singleton] using (show 1 ≤ K by omega))
    · apply (Finset.card_le_card (show F ⊆ (region U t 1).filter (fun y => P.label y = P.label x) from ?_)).trans (P.small _)
      intro y hy
      obtain ⟨hyU,hyi⟩ := Finset.mem_filter.mp hy
      have hxy := hxi.trans hyi.symm
      exact Finset.mem_filter.mpr ⟨mem_region.mpr ⟨hyU,(coloredLabel_tag hxy).symm.trans hx⟩,
        (coloredLabel_one hx hxy).symm⟩
    · apply (Finset.card_le_card (show F ⊆ (region U t 2).filter (fun y => Q.label y = Q.label x) from ?_)).trans (Q.small _)
      intro y hy
      obtain ⟨hyU,hyi⟩ := Finset.mem_filter.mp hy
      have hxy := hxi.trans hyi.symm
      exact Finset.mem_filter.mpr ⟨mem_region.mpr ⟨hyU,(coloredLabel_tag hxy).symm.trans hx⟩,
        (coloredLabel_two hx hxy).symm⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hF
    change F.card ≤ K
    rw [he,Finset.card_empty]
    exact Nat.zero_le _

/-- One literal recursive step: every separator vertex becomes a singleton,
while the two nonadjacent sides retain their recursively constructed parts. -/
def merge (hK : 0 < K)
    (hsep : ∀ x ∈ region U t 1, ∀ y ∈ region U t 2, ¬ G.Adj x y) :
    CutPartition G U K where
  label := coloredLabel t P.label Q.label
  removed := region U t 0 ∪ P.removed ∪ Q.removed
  removed_subset := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact (mem_region.mp hx).1
      · exact (mem_region.mp (P.removed_subset hx)).1
    · exact (mem_region.mp (Q.removed_subset hx)).1
  small := merge_small t P Q hK
  edge_const := by
    intro x hxU y hyU hxy hxR hyR
    have hxr : x ∉ region U t 0 ∧ x ∉ P.removed ∧ x ∉ Q.removed := by
      simpa only [Finset.mem_union,not_or,and_assoc] using hxR
    have hyr : y ∉ region U t 0 ∧ y ∉ P.removed ∧ y ∉ Q.removed := by
      simpa only [Finset.mem_union,not_or,and_assoc] using hyR
    have hx0 : t x ≠ 0 := fun h => hxr.1 (mem_region.mpr ⟨hxU,h⟩)
    have hy0 : t y ≠ 0 := fun h => hyr.1 (mem_region.mpr ⟨hyU,h⟩)
    rcases (tag_cases (t x)).resolve_left hx0 with hx | hx
    <;> rcases (tag_cases (t y)).resolve_left hy0 with hy | hy
    · have h := P.edge_const x (mem_region.mpr ⟨hxU,hx⟩) y (mem_region.mpr ⟨hyU,hy⟩) hxy hxr.2.1 hyr.2.1
      simp [coloredLabel,hx,hy,h]
    · exact (hsep x (mem_region.mpr ⟨hxU,hx⟩) y (mem_region.mpr ⟨hyU,hy⟩) hxy).elim
    · exact (hsep y (mem_region.mpr ⟨hyU,hy⟩) x (mem_region.mpr ⟨hxU,hx⟩) hxy.symm).elim
    · have h := Q.edge_const x (mem_region.mpr ⟨hxU,hx⟩) y (mem_region.mpr ⟨hyU,hy⟩) hxy hxr.2.2 hyr.2.2
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [coloredLabel,hx,hy,h20,h21,ite_false,h]

lemma merge_removed_card (hK : 0 < K)
    (hsep : ∀ x ∈ region U t 1, ∀ y ∈ region U t 2, ¬ G.Adj x y) :
    (merge t P Q hK hsep).removed.card ≤
      (region U t 0).card + P.removed.card + Q.removed.card := by
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)

end CutPartition
end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SeparatorBudget.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion

/-- A charging potential for the recursive separator construction. The
constant is deliberately inessential: only existence of K is required. -/
def budget (c K n : ℝ) : ℝ := 16 * c * n / Real.sqrt K - 8 * c * Real.sqrt n

lemma budget_nonneg {c K n : ℝ} (hc : 0 ≤ c) (hK : 0 < K)
    (hn : 0 ≤ n) (hlow : K ≤ 4 * n) : 0 ≤ budget c K n := by
  have hk := Real.sqrt_pos.2 hK
  have hx := Real.sqrt_nonneg n
  have hks := Real.sq_sqrt hK.le
  have hxs := Real.sq_sqrt hn
  have hbound : Real.sqrt K ≤ 2 * Real.sqrt n := by nlinarith
  have hprod : Real.sqrt n * Real.sqrt K ≤ 2 * n := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg n) (sub_nonneg.mpr hbound)]
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 8*c by positivity)
  unfold budget
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hk).mpr
  nlinarith

lemma sqrt_split_gain {n s a b : ℝ} (hn : 0 ≤ n) (ha : n/4 ≤ a) (hb : n/4 ≤ b)
    (hs : s ≤ n/12) (hsum : s+a+b=n) :
    (9/8 : ℝ) * Real.sqrt n ≤ Real.sqrt a + Real.sqrt b := by
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  have hx := Real.sqrt_nonneg a
  have hy := Real.sqrt_nonneg b
  have hz := Real.sqrt_nonneg n
  have hxs := Real.sq_sqrt ha0
  have hys := Real.sq_sqrt hb0
  have hzs := Real.sq_sqrt hn
  have hzx : Real.sqrt n / 2 ≤ Real.sqrt a := by nlinarith
  have hzy : Real.sqrt n / 2 ≤ Real.sqrt b := by nlinarith
  have hp := mul_le_mul hzx hzy (by positivity : 0 ≤ Real.sqrt n / 2) hx
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith

lemma split_numeric {c K n s a b : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hK : 144*c^2 ≤ K) (hKn : K ≤ n) (hsep : s ≤ c * Real.sqrt n)
    (hsum : s+a+b=n) (ha : 3*a ≤ 2*n) (hb : 3*b ≤ 2*n) :
    s ≤ n/12 ∧ n/4 ≤ a ∧ n/4 ≤ b := by
  have hz := Real.sqrt_nonneg n
  have hzs := Real.sq_sqrt hn
  have hzc : 12*c ≤ Real.sqrt n := by
    apply (mul_self_le_mul_self_iff (mul_nonneg (by norm_num) hc) hz).mpr
    nlinarith
  have hs : s ≤ n/12 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg n) (sub_nonneg.mpr hzc)]
  exact ⟨hs,by linarith,by linarith⟩

lemma budget_step {c K n s a b : ℝ} (hc : 0 ≤ c) (hK : 0 < K) (hn : 0 ≤ n)
    (hs0 : 0 ≤ s) (ha : n/4 ≤ a) (hb : n/4 ≤ b)
    (hs : s ≤ n/12) (hsep : s ≤ c * Real.sqrt n) (hsum : s+a+b=n) :
    s + budget c K a + budget c K b ≤ budget c K n := by
  have hg := sqrt_split_gain hn ha hb hs hsum
  have hp : s ≤ 8*c*(Real.sqrt a+Real.sqrt b-Real.sqrt n) := by
    have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ 8*c by positivity)
    nlinarith
  have hnon : 0 ≤ 16*c*s/Real.sqrt K := by positivity
  have hid : s + budget c K a + budget c K b = budget c K n +
      (s-8*c*(Real.sqrt a+Real.sqrt b-Real.sqrt n)-16*c*s/Real.sqrt K) := by
    unfold budget
    rw [← hsum]
    ring
  rw [hid]
  linarith

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SeparatorDecomposition.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Balanced vertex separators of size at most the square-root bound. -/
def HasBalancedSeparators (G : SimpleGraph V) (c : ℝ) : Prop :=
  ∀ U : Finset V, ∃ t : V → Fin 3,
    ((region U t 0).card : ℝ) ≤ c * Real.sqrt U.card ∧
    3 * (region U t 1).card ≤ 2 * U.card ∧
    3 * (region U t 2).card ≤ 2 * U.card ∧
    ∀ x ∈ region U t 1, ∀ y ∈ region U t 2, ¬G.Adj x y

/-- Recursive charging for finite parts and removed vertices using balanced
separators and a finite cutoff. -/
theorem partition_of_balanced_separators {G : SimpleGraph V} {c : ℝ} (hc : 0 ≤ c)
    (hsep : HasBalancedSeparators G c) (K : ℕ) (hK : 0 < K)
    (hcap : 144*c^2 ≤ (K : ℝ)) (U : Finset V) :
    ∃ P : CutPartition G U K, (P.removed.card : ℝ) ≤ 16*c*U.card/Real.sqrt K := by
  have strong : ∀ n : ℕ, ∀ W : Finset V, W.card = n → (K : ℝ) ≤ 4*(n : ℝ) →
      ∃ P : CutPartition G W K, (P.removed.card : ℝ) ≤ budget c K n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W hW hlow
      subst n
      by_cases hsmall : W.card ≤ K
      · refine ⟨CutPartition.trivial hsmall,?_⟩
        simpa only [CutPartition.trivial,Finset.card_empty,Nat.cast_zero] using
          (budget_nonneg hc (by exact_mod_cast hK) (by positivity) hlow)
      · have hlarge : K < W.card := Nat.lt_of_not_ge hsmall
        obtain ⟨t,hs,ha,hb,hnoedge⟩ := hsep W
        have hsum : ((region W t 0).card : ℝ) + (region W t 1).card +
            (region W t 2).card = W.card := by exact_mod_cast region_card W t
        have hnum := split_numeric hc (show 0 ≤ (W.card : ℝ) by positivity) hcap
          (show (K : ℝ) ≤ W.card by exact_mod_cast hlarge.le) hs hsum
          (show (3 : ℝ)*(region W t 1).card ≤ 2*W.card by exact_mod_cast ha)
          (show (3 : ℝ)*(region W t 2).card ≤ 2*W.card by exact_mod_cast hb)
        have ha_lt : (region W t 1).card < W.card := by omega
        have hb_lt : (region W t 2).card < W.card := by omega
        have hKr : (K : ℝ) ≤ W.card := by exact_mod_cast hlarge.le
        have ha_low : (K : ℝ) ≤ 4*((region W t 1).card : ℝ) := by linarith [hnum.2.1]
        have hb_low : (K : ℝ) ≤ 4*((region W t 2).card : ℝ) := by linarith [hnum.2.2]
        obtain ⟨P,hP⟩ := ih _ ha_lt (region W t 1) rfl ha_low
        obtain ⟨Q,hQ⟩ := ih _ hb_lt (region W t 2) rfl hb_low
        refine ⟨P.merge t Q hK hnoedge,?_⟩
        have hcount : ((P.merge t Q hK hnoedge).removed.card : ℝ) ≤
            (region W t 0).card + (P.removed.card : ℝ) + Q.removed.card := by
          exact_mod_cast CutPartition.merge_removed_card t P Q hK hnoedge
        have hstep := budget_step hc (show (0 : ℝ) < K by exact_mod_cast hK)
          (show 0 ≤ (W.card : ℝ) by positivity)
          (show 0 ≤ ((region W t 0).card : ℝ) by positivity)
          hnum.2.1 hnum.2.2 hnum.1 hs hsum
        linarith
  by_cases hsmall : U.card ≤ K
  · refine ⟨CutPartition.trivial hsmall,?_⟩
    simp only [CutPartition.trivial,Finset.card_empty,Nat.cast_zero]
    positivity
  · have hlarge : K < U.card := Nat.lt_of_not_ge hsmall
    have hlow : (K : ℝ) ≤ 4*(U.card : ℝ) := by
      have hh : (K : ℝ) ≤ U.card := by exact_mod_cast hlarge.le
      linarith [show 0 ≤ (U.card : ℝ) by positivity]
    obtain ⟨P,hP⟩ := strong U.card U rfl hlow
    refine ⟨P,hP.trans ?_⟩
    unfold budget
    exact sub_le_self _ (by positivity)

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SeparatorCutoff.lean
section

namespace OAI

section
section


noncomputable section
universe vertexUniverse
namespace HyperbolicObstruction.PlanarRecursion

lemma exists_separator_cutoff (c d eta : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ 144*c^2 ≤ (K : ℝ) ∧ d*(16*c/Real.sqrt K) ≤ eta := by
  let r := 16*c*d/eta
  obtain ⟨K,hK⟩ := exists_nat_gt (max (144*c^2) (max 1 (r^2)))
  have hcap : 144*c^2 ≤ (K : ℝ) := le_trans (le_max_left _ _) hK.le
  have hpos : (1 : ℝ) < K := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hk : 0 < K := by exact_mod_cast (lt_trans (by norm_num : (0 : ℝ) < 1) hpos)
  have hsq : r^2 ≤ (K : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK.le
  have hroot : r ≤ Real.sqrt K := by
    exact (Real.le_sqrt (by dsimp [r]; positivity) (by positivity)).mpr hsq
  have hh := mul_le_mul_of_nonneg_right hroot heta.le
  have hid : r*eta = 16*c*d := by dsimp only [r]; field_simp
  rw [hid] at hh
  refine ⟨K,hk,hcap,?_⟩
  calc
    d*(16*c/Real.sqrt K) = (16*c*d)/Real.sqrt K := by ring
    _ ≤ eta := (div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hk))).mpr (by nlinarith)

/-- Uniform recursive partition theorem from balanced separators. The cutoff is
chosen before the finite vertex type, graph, and all recursive subproblems. -/
theorem uniform_bounded_partition (c d eta : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ ∀ (V : Type vertexUniverse) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      HasBalancedSeparators G c → ∀ U : Finset V,
      ∃ P : CutPartition G U K, d*(P.removed.card : ℝ) ≤ eta*U.card := by
  obtain ⟨K,hK,hcap,hcoef⟩ := exists_separator_cutoff c d eta hc hd heta
  refine ⟨K,hK,?_⟩
  intro V _ _ G hsep U
  obtain ⟨P,hP⟩ := partition_of_balanced_separators hc hsep K hK hcap U
  refine ⟨P,?_⟩
  calc
    d*(P.removed.card : ℝ) ≤ d*(16*c*U.card/Real.sqrt K) := mul_le_mul_of_nonneg_left hP hd
    _ = (d*(16*c/Real.sqrt K))*U.card := by ring
    _ ≤ eta*U.card := mul_le_mul_of_nonneg_right hcoef (by positivity)

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PlanarPartitionBridge.lean
section

namespace OAI

universe u

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace CutPartition
variable {G : SimpleGraph V} {U : Finset V} {K : ℕ} (P : CutPartition G U K)

abbrev Label := ↑(Finset.univ.image P.label)
def finiteLabel (v : V) : P.Label :=
  ⟨P.label v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩

omit [DecidableEq V] in
lemma finiteLabel_small (i : P.Label) :
    (U.filter (fun x => P.finiteLabel x = i)).card ≤ K := by
  have he : U.filter (fun x => P.finiteLabel x = i) = U.filter (fun x => P.label x = i.val) := by
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => Subtype.ext_iff)
  rw [he]
  exact P.small _

end CutPartition
end HyperbolicObstruction.PlanarRecursion

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable

/-- Full uniform partition-to-multigraph-cut bridge. The required planar
separator producer remains EXPLICIT in the hypothesis; this theorem proves
all its downstream recursion, finite labeling and parallel-edge accounting.
The cutoff is chosen before the graph, its dart type, and its active carrier. -/
theorem uniform_relative_cut_partition (c : ℝ) (d : ℕ) (eta : ℝ)
    (hc : 0 ≤ c) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ ∀ (D : Type u) [Fintype D] [DecidableEq D] (M : PictureMap D),
      HasBalancedSeparators M.underlyingGraph c → ∀ U : Finset M.GraphVertex,
      (∀ v ∈ U, Nat.card {x : D // M.vertexClass x = v} ≤ d) →
      ∃ (I : Type) (_ : Fintype I) (part : M.GraphVertex → I),
        (∀ i, (U.filter (fun x => part x = i)).card ≤ K) ∧
        (Fintype.card (RelativeCutContact M (fun x => M.vertexClass x ∈ U)
          (part ∘ M.vertexClass)) : ℝ) ≤ eta * U.card := by
  obtain ⟨K,hK,huniform⟩ := uniform_bounded_partition c d eta hc (by positivity) heta
  refine ⟨K,hK,?_⟩
  intro D _ _ M hsep U hdegree
  classical
  obtain ⟨P,hP⟩ := huniform M.GraphVertex M.underlyingGraph hsep U
  refine ⟨P.Label,inferInstance,P.finiteLabel,?_,?_⟩
  · intro i
    convert P.finiteLabel_small i using 1
    congr 1
    ext x
    simp only [Finset.mem_filter]
  ·
    have hcut := M.relative_cuts_le_separator (fun x => M.vertexClass x ∈ U)
      P.finiteLabel P.removed d (fun v hv => hdegree v (P.removed_subset hv)) ?_
    · have hcR : (Fintype.card (RelativeCutContact M (fun x => M.vertexClass x ∈ U)
          (P.finiteLabel ∘ M.vertexClass)) : ℝ) ≤ d * (P.removed.card : ℝ) := by
        exact_mod_cast hcut
      exact hcR.trans hP
    · intro x hx he hne
      by_contra h
      push Not at h
      have hlabels := P.edge_const (M.vertexClass x) hx (M.vertexClass (M.edge x)) he
        (show M.underlyingGraph.Adj (M.vertexClass x) (M.vertexClass (M.edge x)) from
          ⟨fun hh => hne (congrArg P.finiteLabel hh),x,rfl,rfl⟩) h.1 h.2
      exact hne (Subtype.ext hlabels)

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SeparatorGrouping.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Convert the connected-remainder formulation into the literal three
regions required by the recursive partition theorem. -/
theorem label_of_component_separator (G : SimpleGraph V) (U S : Finset V)
    (hSU : S ⊆ U)
    (hsep : ∀ W : Finset V, W ⊆ U → Disjoint W S →
      (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    ∃ t : V → Fin 3, region U t 0 = S ∧
      3*(region U t 1).card ≤ 2*U.card ∧
      3*(region U t 2).card ≤ 2*U.card ∧
      ∀ x ∈ region U t 1, ∀ y ∈ region U t 2, ¬G.Adj x y := by
  classical
  let R := U \ S
  let H := G.induce (R : Set V)
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let color : V → Option H.ConnectedComponent := fun v =>
    if hv : v ∈ R then some (H.connectedComponentMk ⟨v,hv⟩) else none
  have hcolor (v : V) (hv : v ∈ R) : color v = some (H.connectedComponentMk ⟨v,hv⟩) :=
    dite_eq_left hv
  let fiber := fun i => R.filter (fun v => color v = i)
  have htotal : ∑ i, (fiber i).card ≤ U.card := by
    have he := Finset.sum_card_fiberwise_eq_card_filter R
      (Finset.univ : Finset (Option H.ConnectedComponent)) color
    simp only [Finset.mem_univ,Finset.filter_true] at he
    exact he.le.trans (Finset.card_le_card Finset.sdiff_subset)
  have hblock : ∀ i, 2*(fiber i).card ≤ U.card := by
    intro i
    have hsub : fiber i ⊆ U := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hdisj : Disjoint (fiber i) S := by
      apply Finset.disjoint_left.mpr
      intro v hv hvs
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 hvs
    cases i with
    | none =>
      have he : fiber none = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hvR := (Finset.mem_filter.mp hv).1
        have hn := (Finset.mem_filter.mp hv).2
        rw [hcolor v hvR] at hn
        cases hn
      simp [he]
    | some c =>
      apply hsep _ hsub hdisj
      let g : c.toSimpleGraph →g G.induce (fiber (some c) : Set V) := {
        toFun := fun v => ⟨v.val.val,Finset.mem_filter.mpr ⟨v.val.property,by
          rw [hcolor _ v.val.property]
          exact congrArg some v.property⟩⟩
        map_rel' := fun h => h }
      apply c.connected_toSimpleGraph.preconnected.map g
      intro v
      have hvR := (Finset.mem_filter.mp v.property).1
      have hvC := (Finset.mem_filter.mp v.property).2
      rw [hcolor v.val hvR] at hvC
      exact ⟨⟨⟨v.val,hvR⟩,Option.some.inj hvC⟩,Subtype.ext rfl⟩
  obtain ⟨A,hA,hAc⟩ := balanced_grouping (fun i => (fiber i).card) U.card htotal hblock
  let t : V → Fin 3 := fun v => if v ∈ S then 0 else if color v ∈ A then 1 else 2
  have hzero : region U t 0 = S := by
    ext v
    simp only [mem_region,t]
    by_cases hs : v ∈ S
    · simp [hs,hSU hs]
    · by_cases hc : color v ∈ A <;> simp [hs,hc]
  have hone : region U t 1 = R.filter (fun v => color v ∈ A) := by
    ext v
    simp only [mem_region,Finset.mem_filter,Finset.mem_sdiff,t,R]
    by_cases hs : v ∈ S <;> by_cases hc : color v ∈ A <;> simp [hs,hc]
  have htwo : region U t 2 = R.filter (fun v => color v ∈ Aᶜ) := by
    ext v
    simp only [mem_region,Finset.mem_filter,Finset.mem_sdiff,t,R,Finset.mem_compl]
    by_cases hs : v ∈ S <;> by_cases hc : color v ∈ A <;> simp [hs,hc]
  have hcardA := Finset.sum_card_fiberwise_eq_card_filter R A color
  have hcardAc := Finset.sum_card_fiberwise_eq_card_filter R Aᶜ color
  refine ⟨t,hzero,?_,?_,?_⟩
  · rw [hone,← hcardA]
    exact hA
  · rw [htwo,← hcardAc]
    exact hAc
  · intro x hx y hy hadj
    rw [hone] at hx
    rw [htwo] at hy
    obtain ⟨hxR,hxA⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyR,hyA⟩ := Finset.mem_filter.mp hy
    have he : color x = color y := by
      rw [hcolor x hxR,hcolor y hyR]
      exact congrArg some (ConnectedComponent.sound (show H.Reachable ⟨x,hxR⟩ ⟨y,hyR⟩ from
        (show H.Adj ⟨x,hxR⟩ ⟨y,hyR⟩ from hadj).reachable))
    rw [← he] at hyA
    exact Finset.mem_compl.mp hyA hxA

/-- A uniform sqrt component-separator theorem supplies the exact recursive
separator interface, with no factor depending on the carrier or graph. -/
theorem balanced_separators_of_component_separators (G : SimpleGraph V) (c : ℕ)
    (h : ∀ U : Finset V, ∃ S : Finset V, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    HasBalancedSeparators G c := by
  intro U
  obtain ⟨S,hSU,hSc,hsep⟩ := h U
  obtain ⟨t,ht,h1,h2,hno⟩ := label_of_component_separator G U S hSU hsep
  refine ⟨t,?_,h1,h2,hno⟩
  rw [ht]
  have hroot : (Nat.sqrt U.card : ℝ) ≤ Real.sqrt U.card := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    have hh := Nat.sqrt_le U.card
    norm_cast
    simpa only [pow_two] using hh
  have hh : (S.card : ℝ) ≤ (c : ℝ)*(Nat.sqrt U.card : ℝ) := by exact_mod_cast hSc
  exact hh.trans (mul_le_mul_of_nonneg_left hroot (by positivity))

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BoundaryEnumeration.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

/-- Every finite face orbit has a literal nonempty boundary enumeration,
including monogons (which Perm.toList alone omits). -/
theorem exists_boundary (p : Perm D) (a : D) :
    ∃ xs, IsBoundary p xs ∧ a ∈ xs := by
  by_cases ha : p a = a
  · refine ⟨[a],⟨by simp,?_⟩,by simp⟩
    intro x hx
    have he : x = a := by simpa only [List.mem_singleton] using hx
    subst x
    simpa only [List.formPerm_singleton,one_apply] using ha
  · have has : a ∈ p.support := mem_support.mpr ha
    refine ⟨p.toList a,⟨p.nodup_toList a,?_⟩,mem_toList_iff.mpr ⟨SameCycle.rfl,has⟩⟩
    intro x hx
    rw [formPerm_toList]
    rw [cycleOf_apply,ite_eq_left (mem_toList_iff.mp hx).1]

lemma IsBoundary.length_eq_card {p : Perm D} {xs : List D} (h : IsBoundary p xs)
    {a : D} (ha : a ∈ xs) :
    xs.length = Fintype.card {x : D // p.SameCycle a x} := by
  rw [Fintype.card_of_subtype xs.toFinset (by
    intro x
    rw [List.mem_toFinset]
    exact ⟨h.sameCycle ha,h.mem_of_sameCycle ha⟩),List.toFinset_card_of_nodup h.nodup]

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

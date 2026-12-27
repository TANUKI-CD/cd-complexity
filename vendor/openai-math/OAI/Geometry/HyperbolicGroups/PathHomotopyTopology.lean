-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.IndexedPictureBasic
import OAI.Geometry.HyperbolicGroups.BoundaryRotation
import OAI.Geometry.HyperbolicGroups.PictureFillingAlgebra
import OAI.Geometry.HyperbolicGroups.Fragment
import OAI.Geometry.HyperbolicGroups.ExteriorTarget
import OAI.Geometry.HyperbolicGroups.IndexedPayment
import OAI.Geometry.HyperbolicGroups.CouplingError
import OAI.Geometry.HyperbolicGroups.DipoleStepChain
import OAI.Geometry.HyperbolicGroups.WalkClasses

-- OAI/Geometry/HyperbolicGroups/WordPictureMarked.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A S V B K : Type*} [DecidableEq S] [AddCommMonoid B]
variable (T : CellTarget S (A × Bool) V B) (hinv : T.rev = invLetter)
variable {R : Set (Word A)} {w : Word A}
include hinv
namespace WordPicture
variable (P : WordPicture R w)

/-- Coherent indexing retains a distinguished face tag. In particular the
outside can only map to the positive exterior polygon; no opposite exterior
face or extra exterior face is silently introduced. -/
theorem cellular_index_tag (tag : S → K) (inside outside : K)
    (hR : ∀ r ∈ R, ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = r ∧
      (∀ y ∈ ys, tag y = inside ∧ tag (T.opposite y) = inside))
    (hw : ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = w ∧
      (∀ y ∈ ys, tag y = outside)) :
    ∃ j : P.Dart → S, IndexedFaceMap P.pairing.face T.next j ∧
      (∀ x, T.edge (j x) = P.label x) ∧
      ∀ x, tag (j x) = if x ∈ P.outside then outside else inside := by
  let lab : P.Dart → K × (A × Bool) :=
    fun x => (if x ∈ P.outside then outside else inside, P.label x)
  let edge : S → K × (A × Bool) := fun s => (tag s,T.edge s)
  have hex : ∀ x : P.Dart, ∃ xs : List P.Dart, ∃ ys : List S,
      IsBoundary P.pairing.face xs ∧ x ∈ xs ∧ IsBoundary T.next ys ∧
        xs.map lab = ys.map edge := by
    intro x
    by_cases hx : x ∈ P.outside
    · obtain ⟨ys,hy,hyw,hyt⟩ := hw
      refine ⟨P.outside,ys,P.boundary,hx,hy,?_⟩
      have he1 : P.outside.map lab = P.outside.map (fun x => (outside,P.label x)) := by
        apply List.map_congr_left
        intro z hz
        simp only [lab,ite_eq_left hz]
      have he2 : ys.map edge = ys.map (fun y => (outside,T.edge y)) := by
        apply List.map_congr_left
        intro z hz
        simp only [edge,hyt z hz]
      rw [he1,he2]
      change P.outside.map ((fun l => (outside,l)) ∘ P.label) =
        ys.map ((fun l => (outside,l)) ∘ T.edge)
      rw [← List.map_map,← List.map_map,P.word,hyw]
    · obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x hx
      have hout : ∀ z ∈ xs, z ∉ P.outside := by
        intro z hz hzo
        exact hx (P.boundary.mem_of_sameCycle hzo (hxs.sameCycle hz hxm))
      have he1 : xs.map lab = xs.map (fun x => (inside,P.label x)) := by
        apply List.map_congr_left
        intro z hz
        simp only [lab,ite_eq_right (hout z hz)]
      have present : ∀ ys : List S, IsBoundary T.next ys →
          ys.map T.edge = xs.map P.label → (∀ y ∈ ys, tag y = inside) →
          ∃ xs' ys', IsBoundary P.pairing.face xs' ∧ x ∈ xs' ∧ IsBoundary T.next ys' ∧
            xs'.map lab = ys'.map edge := by
        intro ys hys he htag
        refine ⟨xs,ys,hxs,hxm,hys,?_⟩
        have he2 : ys.map edge = ys.map (fun y => (inside,T.edge y)) := by
          apply List.map_congr_left
          intro z hz
          simp only [edge,htag z hz]
        rw [he1,he2]
        change xs.map ((fun l => (inside,l)) ∘ P.label) =
          ys.map ((fun l => (inside,l)) ∘ T.edge)
        rw [← List.map_map,← List.map_map,he]
      rcases hr with hr | hr
      · obtain ⟨ys,hys,hy,ht⟩ := hR _ hr
        exact present ys hys hy (fun y hy => (ht y hy).1)
      · obtain ⟨ys,hys,hy,ht⟩ := hR _ hr
        apply present (ys.reverse.map T.opposite) (T.reverse_boundary hys)
        · rw [T.reverse_boundary_labels,hinv]
          have he : (ys.map (invLetter ∘ T.edge)).reverse = FreeGroup.invRev (ys.map T.edge) := by
            simp only [FreeGroup.invRev,List.map_map,invLetter,Function.comp_def]
          rw [he,hy,FreeGroup.invRev_invRev]
        · intro y hy
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
          exact (ht z (List.mem_reverse.mp hz)).2
  obtain ⟨j,hj,hl⟩ := indexedFaceMap_exists _ _ lab edge hex
  exact ⟨j,hj,(fun x => congrArg Prod.snd (hl x)),(fun x => congrArg Prod.fst (hl x))⟩

end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PolygonDiskProducer.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open HyperbolicObstruction.PictureSwitch HyperbolicObstruction.WordPictures Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C A V M : Type*} [AddCommGroup M]
variable (B : PolygonTarget.Boundary C (A × Bool) V)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → A × Bool)
  (closed : ∀ i, B.start (word (finRotate ell i)) = B.start (B.rev (word i)))
variable (weight : C → M) (apex : V → Bool)
  (radial : ∀ l, apex (B.start l) = true → apex (B.start (B.rev l)) = false)

abbrev outsideTarget := (B.withOutside ell hell word closed).target
  (Sum.elim weight (fun _ => 0)) apex radial

/-- Every nonempty literal null word produces an actual mapped genus-zero
cell picture with ONE distinguished exterior boundary. Every other face maps
with its own indexed enumeration to a genuine attaching polygon, in either
orientation. The exterior has positive orientation and coefficient zero. -/
theorem nullWord_picture (hinv : B.rev = invLetter)
    (h : PresentedGroup.mk (FreeGroup.mk '' Set.range B.attachingWord)
      (FreeGroup.mk (List.ofFn word)) = 1) :
    ∃ (Q : CellPicture.{0} (B.outsideTarget ell hell word closed weight apex radial))
      (xs : List Q.Dart), IsBoundary Q.pairing.face xs ∧
      xs.map ((B.outsideTarget ell hell word closed weight apex radial).edge ∘ Q.index) = List.ofFn word ∧
      ∀ x, B.outsideTag ell hell word closed (Q.index x) =
        if x ∈ xs then some true else none := by
  let : DecidableEq (C ⊕ Unit) := Classical.decEq _
  let T := B.outsideTarget ell hell word closed weight apex radial
  have ht : T.rev = invLetter := hinv
  obtain ⟨P⟩ := literal_picture_existence (List.ofFn word) h
  have hR : ∀ r ∈ Set.range B.attachingWord,
      ∃ ys : List (B.withOutside ell hell word closed).Side,
        IsBoundary T.next ys ∧ ys.map T.edge = r ∧
        (∀ y ∈ ys, B.outsideTag ell hell word closed y = none ∧
          B.outsideTag ell hell word closed (T.opposite y) = none) := by
    rintro r ⟨c,rfl⟩
    refine ⟨(B.withOutside ell hell word closed).positiveSides (.inl c),
      (B.withOutside ell hell word closed).positiveSides_boundary _,?_,?_⟩
    · exact (B.withOutside ell hell word closed).positiveSides_label _
    · exact B.positive_inside_tag ell hell word closed c
  have hw : ∃ ys : List (B.withOutside ell hell word closed).Side,
      IsBoundary T.next ys ∧ ys.map T.edge = List.ofFn word ∧
      (∀ y ∈ ys, B.outsideTag ell hell word closed y = some true) := by
    refine ⟨(B.withOutside ell hell word closed).positiveSides (.inr ()),
      (B.withOutside ell hell word closed).positiveSides_boundary _,?_,?_⟩
    · exact (B.withOutside ell hell word closed).positiveSides_label _
    · exact B.positive_outside_tag ell hell word closed
  obtain ⟨j,hj,hl,hmark⟩ := P.cellular_index_tag T ht
    (B.outsideTag ell hell word closed) none (some true) hR hw
  let Q : CellPicture T := {
    Dart := P.Dart
    pairing := P.pairing
    index := j
    mapped := hj
    respects := T.respects_of_edge P.pairing j hj (by
      intro x
      rw [hl,hl,ht]
      exact P.paired x)
    genusZero := P.genusZero }
  refine ⟨Q,P.outside,P.boundary,?_,hmark⟩
  have he : T.edge ∘ j = P.label := funext hl
  exact (congrArg (List.map · P.outside) he).trans P.word

end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ConeExteriorWalk.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Dart n w)
  (closed : ∀ i, start n w (word (finRotate ell i)) = start n w (rev n w (word i)))
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)

abbrev OutsideCellSide := ((boundary n w d).withOutside ell hell word closed).Side
abbrev exteriorWalkTarget := (walkTarget n w d c hc f).withExterior ell hell word closed
abbrev exteriorWalkFrozen := (walkTarget n w d c hc f).exteriorFrozen ell hell word closed
  (walkFrozenTarget n w d c hc f)

def exteriorCellStep : OutsideCellSide n w d ell hell word closed →
    (WalkStep n w d ⊕ (walkTarget n w d c hc f).ExteriorSide ell hell word closed)
  | ⟨.inl a,b,i⟩ => .inl (cellWalkStep n w d ⟨a,b,i⟩)
  | ⟨.inr a,b,i⟩ => .inr ⟨a,b,i⟩

lemma exteriorCellStep_label (s : OutsideCellSide n w d ell hell word closed) :
    (exteriorWalkTarget n w d ell hell word closed c hc f).label
      (exteriorCellStep n w d ell hell word closed c hc f s) =
      ((boundary n w d).withOutside ell hell word closed).sideLabel s := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | a
  · exact cellWalkStep_label n w d ⟨a,b,i⟩
  · rfl

lemma exteriorCellStep_kind (s : OutsideCellSide n w d ell hell word closed) :
    (exteriorWalkTarget n w d ell hell word closed c hc f).kind
      (exteriorCellStep n w d ell hell word closed c hc f
        (((boundary n w d).withOutside ell hell word closed).next s)) =
    (exteriorWalkTarget n w d ell hell word closed c hc f).kind
      (exteriorCellStep n w d ell hell word closed c hc f s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | a
  · exact congrArg Sum.inl (cellWalkStep_kind n w d ⟨a,b,i⟩)
  · rfl

lemma exteriorCellStep_closed (s : OutsideCellSide n w d ell hell word closed) :
    (exteriorWalkTarget n w d ell hell word closed c hc f).front
      (exteriorCellStep n w d ell hell word closed c hc f
        (((boundary n w d).withOutside ell hell word closed).next s)) =
    (exteriorWalkTarget n w d ell hell word closed c hc f).back
      (exteriorCellStep n w d ell hell word closed c hc f s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | a
  · exact congrArg Sum.inl (cellWalkStep_closed n w d ⟨a,b,i⟩)
  · exact congrArg Sum.inr
      (((walkTarget n w d c hc f).exteriorBoundary ell hell word closed).next_start ⟨a,b,i⟩)

lemma exteriorCellStep_frozen_next (s : OutsideCellSide n w d ell hell word closed)
    (h : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind
        (exteriorCellStep n w d ell hell word closed c hc f s)) = false) :
    exteriorCellStep n w d ell hell word closed c hc f
      (((boundary n w d).withOutside ell hell word closed).next s) =
    (exteriorWalkFrozen n w d ell hell word closed c hc f).next
      (exteriorCellStep n w d ell hell word closed c hc f s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | a
  · exact congrArg Sum.inl (cellWalkStep_frozen_next n w d ⟨a,b,i⟩ h)
  · rfl

lemma exteriorCellStep_frozen_inj {s t : OutsideCellSide n w d ell hell word closed}
    (h : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind
        (exteriorCellStep n w d ell hell word closed c hc f s)) = false)
    (he : exteriorCellStep n w d ell hell word closed c hc f s =
      exteriorCellStep n w d ell hell word closed c hc f t) : s = t := by
  rcases s with ⟨a,b,i⟩
  rcases t with ⟨a',b',i'⟩
  rcases a with a | a <;> rcases a' with a' | a'
  · have hh := cellWalkStep_frozen_inj n w d h (Sum.inl.inj he)
    have ha := (Sigma.mk.inj hh).1
    subst a'
    have hi := eq_of_heq (Sigma.mk.inj hh).2
    cases hi
    rfl
  · cases he
  · cases he
  · have hh := Sum.inr.inj he
    have ha := (Sigma.mk.inj hh).1
    subst a'
    have hi := eq_of_heq (Sigma.mk.inj hh).2
    cases hi
    rfl

variable (weight : Cell n w d → A)
abbrev exteriorCellTarget := (boundary n w d).outsideTarget ell hell word closed weight
  (isApex n w) (radial n w)
universe u
variable (P : CellPicture.{u} (exteriorCellTarget n w d ell hell word closed weight))

/-- Transfer keeps the raw diagram and arbitrary outside word literally,
while opening top polygon steps to the checked cone surgeries. -/
def exteriorCellToWalk : WalkPicture.{u} (exteriorWalkTarget n w d ell hell word closed c hc f) where
  Dart := P.Dart
  pairing := P.pairing
  index := exteriorCellStep n w d ell hell word closed c hc f ∘ P.index
  closed := by
    intro x
    change (exteriorWalkTarget n w d ell hell word closed c hc f).front
      (exteriorCellStep n w d ell hell word closed c hc f (P.index (P.pairing.face x))) = _
    rw [P.mapped.commute]
    exact exteriorCellStep_closed n w d ell hell word closed c hc f _
  kind := by
    intro x
    change (exteriorWalkTarget n w d ell hell word closed c hc f).kind
      (exteriorCellStep n w d ell hell word closed c hc f (P.index (P.pairing.face x))) = _
    rw [P.mapped.commute]
    exact exteriorCellStep_kind n w d ell hell word closed c hc f _
  paired := by
    intro x
    change (exteriorWalkTarget n w d ell hell word closed c hc f).label
      (exteriorCellStep n w d ell hell word closed c hc f (P.index (P.pairing.edge x))) =
      rev n w ((exteriorWalkTarget n w d ell hell word closed c hc f).label
        (exteriorCellStep n w d ell hell word closed c hc f (P.index x)))
    rw [exteriorCellStep_label,exteriorCellStep_label]
    exact P.respects.2 x
  genusZero := P.genusZero

lemma exteriorCellToWalk_frozen :
    (exteriorCellToWalk n w d ell hell word closed c hc f weight P).FrozenMapped
      (exteriorWalkFrozen n w d ell hell word closed c hc f) := by
  constructor
  · intro x
    exact (congrArg (exteriorCellStep n w d ell hell word closed c hc f)
      (P.mapped.commute x.val)).trans
      (exteriorCellStep_frozen_next n w d ell hell word closed c hc f _ x.property)
  · intro x y hxy he
    apply Subtype.ext
    apply P.mapped.injective
    · exact semiconj_perm_sameCycle
        (j := fun x : (exteriorCellToWalk n w d ell hell word closed c hc f weight P).FrozenDart => (x.val : P.Dart))
        (t := P.pairing.face) (fun _ => rfl) hxy
    · exact exteriorCellStep_frozen_inj n w d ell hell word closed c hc f x.property he

lemma exteriorCellToWalk_tag (xs : List P.Dart)
    (hp : ∀ x, (boundary n w d).outsideTag ell hell word closed (P.index x) =
      if x ∈ xs then some true else none) :
    ∀ x s, (exteriorCellToWalk n w d ell hell word closed c hc f weight P).index x = .inr s →
      s.2.1 = true := by
  intro x s he
  have hx := hp x
  cases hxi : P.index x with
  | mk a bi =>
    rcases bi with ⟨b,i⟩
    cases a with
    | inl a =>
      change exteriorCellStep n w d ell hell word closed c hc f (P.index x) = _ at he
      rw [hxi] at he
      cases he
    | inr a =>
      change exteriorCellStep n w d ell hell word closed c hc f (P.index x) = _ at he
      rw [hxi] at he
      have hs : (⟨a,b,i⟩ : (walkTarget n w d c hc f).ExteriorSide ell hell word closed) = s := Sum.inr.inj he
      rw [← hs]
      rw [hxi] at hx
      change some b = _ at hx
      split_ifs at hx with hm
      · exact Option.some.inj hx

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ConeDiskNormal.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Dart n w)
  (closed : ∀ i, start n w (word (finRotate ell i)) = start n w (rev n w (word i)))
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)

lemma exteriorCellToWalk_exterior_iff
    (weight : Cell n w d → A)
    (P : CellPicture (exteriorCellTarget n w d ell hell word closed weight))
    (xs : List P.Dart)
    (hp : ∀ x, (boundary n w d).outsideTag ell hell word closed (P.index x) =
      if x ∈ xs then some true else none) :
    ∀ x, (walkTarget n w d c hc f).isExterior ell hell word closed
      ((exteriorCellToWalk n w d ell hell word closed c hc f weight P).index x) ↔ x ∈ xs := by
  intro x
  have ht : (walkTarget n w d c hc f).isExterior ell hell word closed
      ((exteriorCellToWalk n w d ell hell word closed c hc f weight P).index x) ↔
      (boundary n w d).outsideTag ell hell word closed (P.index x) ≠ none := by
    rcases hxi : P.index x with ⟨a,b,i⟩
    cases a with
    | inl a =>
      change (walkTarget n w d c hc f).isExterior ell hell word closed
        (exteriorCellStep n w d ell hell word closed c hc f (P.index x)) ↔ _
      rw [hxi]
      simp only [exteriorCellStep,WalkCellTarget.isExterior,Sum.elim_inl,
        PolygonTarget.Boundary.outsideTag,ne_eq,not_true_eq_false]
    | inr a =>
      change (walkTarget n w d c hc f).isExterior ell hell word closed
        (exteriorCellStep n w d ell hell word closed c hc f (P.index x)) ↔ _
      rw [hxi]
      simp only [exteriorCellStep,WalkCellTarget.isExterior,Sum.elim_inr,
        PolygonTarget.Boundary.outsideTag,ne_eq,Option.some_ne_none,not_false_eq_true]
  refine ht.trans ⟨?_, ?_⟩
  · intro h
    by_contra hnot
    exact h ((hp x).trans (ite_eq_right hnot))
  · intro h he
    exact (Option.some_ne_none true) (((hp x).trans (ite_eq_left h)).symm.trans he)

/-- Disk producer for the finite polygonal cone target:
a nonempty closed literal nullword has a genus-zero mixed picture in the
full normal form, with all outside positions and labels preserved. No
existence of a disk diagram, normal form, or boundary matching is assumed. -/
theorem nullWord_normal_picture
    (h : PresentedGroup.mk (FreeGroup.mk '' Set.range (boundary n w d).attachingWord)
      (FreeGroup.mk (List.ofFn word)) = 1) :
    ∃ (Q : WalkPicture.{0} (exteriorWalkTarget n w d ell hell word closed c hc f))
      (xs : List Q.Dart),
      Q.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f) ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective (isApex n w) ∧
      IsBoundary Q.pairing.face xs ∧
      xs.map ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ Q.index) = List.ofFn word ∧
      (∀ x, (walkTarget n w d c hc f).isExterior ell hell word closed (Q.index x) ↔ x ∈ xs) ∧
      (∀ x s, Q.index x = .inr s → s.2.1 = true) := by
  let wt : Cell n w d → A := fun _ => 0
  obtain ⟨P,xs,hb,hl,ht⟩ := (boundary n w d).nullWord_picture ell hell word closed wt
    (isApex n w) (radial n w) rfl h
  let P' := exteriorCellToWalk n w d ell hell word closed c hc f wt P
  have hm := exteriorCellToWalk_frozen n w d ell hell word closed c hc f wt P
  have hp := exteriorCellToWalk_tag n w d ell hell word closed c hc f wt P xs ht
  have hk := exteriorCellToWalk_exterior_iff n w d ell hell word closed c hc f wt P xs ht
  obtain ⟨Q,⟨hr⟩,hqm,hqs,hqb,hqr,hqa,hchain⟩ :=
    (walkTarget n w d c hc f).normalize_exterior ell hell word closed
      (walkFrozenTarget n w d c hc f) P' hm hp (isApex n w) (radial n w)
  obtain ⟨ys,hy,he,hword,hkeep⟩ := hr.boundary
    ((walkTarget n w d c hc f).exterior_frozen ell hell word closed) xs hb hk
  refine ⟨Q,ys,hqm,hqs,hqb,hqr,hqa,hy,?_,hkeep,?_⟩
  · rw [hword]
    have hv : (exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P'.index =
        (exteriorCellTarget n w d ell hell word closed wt).edge ∘ P.index := by
      funext x
      exact exteriorCellStep_label n w d ell hell word closed c hc f _
    rw [hv]
    exact hl
  · intro x s hx
    apply hp (hr.map x) s
    rw [← hr.index]
    exact hx

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/LetterNormalPicture.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (word : Fin ell → Alphabet n)

theorem letterWordClosed : ∀ i,
    start n w ((letterDart n w ∘ word) (finRotate ell i)) =
    start n w (rev n w ((letterDart n w ∘ word) i)) := by
  intro i
  exact (start_letter n w _).trans (start_letter n w (inverseLetter n _)).symm

variable (hell : 0 < ell)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)

/-- Diagram existence and normalization for the original letter
presentation, not merely for a surrogate cone presentation. All literal
outside positions survive. Every mixed interior face maps to an actual
included source row, and no injectivity of random letter labels is assumed. -/
theorem null_letter_word_normal_picture
    (h : PresentedGroup.mk (Relator n w d) (FreeGroup.mk (List.ofFn word)) = 1) :
    ∃ (Q : WalkPicture.{0} (exteriorWalkTarget n w d ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) c hc f)) (xs : List Q.Dart),
      Q.FrozenMapped (exteriorWalkFrozen n w d ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) c hc f) ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective (isApex n w) ∧
      IsBoundary Q.pairing.face xs ∧
      xs.map ((exteriorWalkTarget n w d ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) c hc f).label ∘ Q.index) =
        List.ofFn (letterDart n w ∘ word) ∧
      (∀ x, (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) (Q.index x) ↔ x ∈ xs) ∧
      (∀ x s, Q.index x = .inr s → s.2.1 = true) := by
  apply nullWord_normal_picture n w d ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) c hc f
  have hh := nullWord_to_polygon n w d (List.ofFn word) h
  simpa only [List.map_ofFn] using hh

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/IndexedPictureFold.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*} {R : Set (Word E)} {w : Word E}
  {B : PolygonTarget.Boundary C (E × Bool) V} {P : WordPicture R w}
namespace Indexing
variable (I : Indexing B P) {l r : List P.Dart} {a b : P.Dart}
  (he : P.outside = l++a::b::r) (hc : P.label a = invLetter (P.label b))

lemma fold_outside (x : (P.foldAt he hc).Dart) :
    x.val ∈ P.outside ↔ x ∈ (P.foldAt he hc).outside := by
  change {x : P.Dart // OffPair a b x} at x
  change x.val ∈ P.outside ↔ x ∈ (l++r).attachWith (OffPair a b) _
  rw [List.mem_attachWith,he]
  simp only [List.mem_append,List.mem_cons,x.property.1,x.property.2,false_or]

def foldAt : Indexing B (P.foldAt he hc) where
  index x := I.index x.val
  outside x := (I.outside x.val).trans (fold_outside he hc x)
  commute x := by
    by_cases hxo : x.val ∈ P.outside
    · have hxo' := (fold_outside he hc x).mp hxo
      have hfo := (P.foldAt he hc).boundary.invariant hxo'
      have hh := (fold_outside he hc _).mpr hfo
      rw [(I.outside _).mpr hh,(I.outside _).mpr hxo]
      rfl
    · have hb : IsBoundary P.pairing.face (l++a::b::r) := he ▸ P.boundary
      have hab : a ≠ b := by
        have hn := (List.nodup_append.mp hb.nodup).2.1
        exact fun h => (List.nodup_cons.mp hn).1 (by simp [h])
      have hh := P.pairing.boundaryFold_other_face hab hb.middle_next x (by
        intro hh
        exact hxo (P.boundary.mem_of_sameCycle (by rw [he]; simp) hh))
      change I.index ((P.pairing.boundaryFold hab hb.middle_next).face x).val = _
      rw [hh]
      exact I.commute x.val
  injective hxy s hx hy := by
    have hb : IsBoundary P.pairing.face (l++a::b::r) := he ▸ P.boundary
    have hab : a ≠ b := by
      have hn := (List.nodup_append.mp hb.nodup).2.1
      exact fun h => (List.nodup_cons.mp hn).1 (by simp [h])
    apply Subtype.ext
    apply I.injective _ s hx hy
    exact (P.pairing.boundaryFold_face_orbits hab hb.middle_next _ _).mp hxy
  label x s hx := I.label x.val s hx

variable {A : Type*} [AddCommGroup A]
lemma fold_chain (weight : C → A) : (I.foldAt he hc).chain weight = I.chain weight := by
  have ha : I.index a = none := (I.outside a).mpr (by rw [he]; simp)
  have hb : I.index b = none := (I.outside b).mpr (by rw [he]; simp)
  change (∑ x : {x : P.Dart // OffPair a b x}, cornerWeight weight (I.index x.val)) = _
  erw [HyperbolicObstruction.sum_subtype_eq_ite (OffPair a b)
    (fun x : P.Dart => cornerWeight weight (I.index x))]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hxa : x = a
  · subst x; simp [OffPair,ha,cornerWeight]
  by_cases hxb : x = b
  · subst x; simp [OffPair,hb,cornerWeight]
  simp [OffPair,hxa,hxb]

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/IndexedPictureReduction.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V A : Type*} [AddCommGroup A]
  {R : Set (Word E)} {w : Word E}
  {B : PolygonTarget.Boundary C (E × Bool) V} {P : WordPicture R w}
namespace Indexing
variable (I : Indexing B P) (weight : C → A)

lemma of_eq {v : Word E} (hw : w = v) :
    ∃ Q : WordPicture R v, ∃ J : Indexing B Q, J.chain weight = I.chain weight := by
  subst v
  exact ⟨P,I,rfl⟩

lemma of_step {v : Word E} (h : FreeGroup.Red.Step w v) :
    ∃ Q : WordPicture R v, ∃ J : Indexing B Q, J.chain weight = I.chain weight := by
  cases h with
  | @not l r x b =>
    obtain ⟨ls,rs,he,hl,hrs⟩ := List.map_eq_append_iff.mp P.word
    obtain ⟨a,rs',hr,ha,hrs'⟩ := List.map_eq_cons_iff.mp hrs
    obtain ⟨b',rs'',hr',hb,hrs''⟩ := List.map_eq_cons_iff.mp hrs'
    have hout : P.outside = ls++a::b'::rs'' := by rw [he,hr,hr']
    have hc : P.label a = invLetter (P.label b') := by rw [ha,hb]; simp [invLetter]
    have hw : (ls++rs'').map P.label = l++r := by rw [List.map_append,hl,hrs'']
    obtain ⟨Q,J,hJ⟩ := (I.foldAt hout hc).of_eq weight hw
    exact ⟨Q,J,hJ.trans (I.fold_chain hout hc weight)⟩

lemma of_red {v : Word E} (h : FreeGroup.Red w v) :
    ∃ Q : WordPicture R v, ∃ J : Indexing B Q, J.chain weight = I.chain weight := by
  induction h with
  | refl => exact ⟨P,I,rfl⟩
  | tail h h' ih =>
    obtain ⟨Q,J,hJ⟩ := ih
    obtain ⟨S,K,hK⟩ := J.of_step weight h'
    exact ⟨S,K,hK.trans hJ⟩

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/IndexedDiskUniqueness.lean
section

namespace OAI

/-! Disk-chain uniqueness follows from actual genus-zero sphere vanishing.
All operations retain the originally chosen precise interior cell identities. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture.Indexing
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V A : Type*} [AddCommGroup A]
  {R : Set (Word E)} {B : PolygonTarget.Boundary C (E × Bool) V}
  (hrev : B.rev = invLetter) (weight : C → A)
  (H : ∀ (S : WordPicture R []) (K : Indexing B S), K.chain weight = 0)

include hrev H in
lemma chain_unique {w : Word E} (P Q : WordPicture R w)
    (I : Indexing B P) (J : Indexing B Q) : I.chain weight = J.chain weight := by
  classical
  by_cases hw : w = []
  · subst w
    rw [H P I,H Q J]
  have hp : P.outside ≠ [] := by
    intro hp; apply hw; rw [← P.word,hp]; rfl
  have hq : Q.mirror.outside ≠ [] := by
    intro hq
    have hq' : Q.outside = [] := List.reverse_eq_nil_iff.mp hq
    apply hw; rw [← Q.word,hq']; rfl
  let K := I.appendNonempty (J.mirror hrev) hp hq
  have hred : FreeGroup.Red (w ++ FreeGroup.invRev w) [] := by
    have he : FreeGroup.reduce (w ++ FreeGroup.invRev w) = [] := by
      rw [← FreeGroup.toWord_mk,← FreeGroup.mul_mk,← FreeGroup.inv_mk,mul_inv_cancel,FreeGroup.toWord_one]
    simpa only [he] using (FreeGroup.reduce.red (L := w ++ FreeGroup.invRev w))
  obtain ⟨S,L,hL⟩ := K.of_red weight hred
  have hz := H S L
  rw [hL] at hz
  change (I.appendNonempty (J.mirror hrev) hp hq).chain weight = 0 at hz
  rw [append_chain,mirror_chain] at hz
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hz)

include hrev H in
lemma chain_free_eq {u v : Word E} (P : WordPicture R u) (Q : WordPicture R v)
    (I : Indexing B P) (J : Indexing B Q) (he : FreeGroup.mk u = FreeGroup.mk v) :
    I.chain weight = J.chain weight := by
  obtain ⟨w,hu,hv⟩ := FreeGroup.Red.exact.mp he
  obtain ⟨P',I',hI⟩ := I.of_red weight hu
  obtain ⟨Q',J',hJ⟩ := J.of_red weight hv
  exact hI.symm.trans ((chain_unique hrev weight H P' Q' I' J').trans hJ)

end HyperbolicObstruction.WordPictures.WordPicture.Indexing
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureLeaf.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma cycles_le_half_of_no_fixed (p : Perm D) (h : ∀ x, p x ≠ x) :
    2 * cycles p ≤ Fintype.card D := by
  have hb : ∀ s : Multiset ℕ, (∀ t ∈ s, 2 ≤ t) → 2*s.card ≤ s.sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      intro hs
      have ha := hs a (by simp)
      have hi := ih (fun t ht => hs t (by simp [ht]))
      simp only [Multiset.card_cons,Multiset.sum_cons]
      omega
  have hc := hb p.cycleType (fun _ hm => two_le_of_mem_cycleType hm)
  have hs : p.support = Finset.univ := by ext x; simp [mem_support,h x]
  rw [sum_cycleType,hs,Finset.card_univ] at hc
  simp only [cycles,defect,hs,Finset.card_univ]
  omega

lemma IsBoundary.cycles_eq_one {p : Perm D} {xs : List D}
    (h : IsBoundary p xs) (hall : ∀ x, x ∈ xs) (hne : xs ≠ []) : cycles p = 1 := by
  have hp : p = xs.formPerm := by ext x; exact h.turn x (hall x)
  have hf : xs.toFinset = Finset.univ := by ext x; simp [hall x]
  have hl : xs.length = Fintype.card D := by
    rw [← List.toFinset_card_of_nodup h.nodup,hf,Finset.card_univ]
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons a s =>
    rw [hp,cycles,defect_list a s h.nodup]
    simp only [List.length_cons] at hl
    omega

/-- A one-face genus-zero side pairing has a genuine valence-one vertex.
The genus assumption is essential: the analogous torus pairing has none. -/
theorem PictureMap.single_face_leaf (M : PictureMap D) (hG : M.GenusZero)
    {xs : List D} (hb : IsBoundary M.face xs) (hall : ∀ x, x ∈ xs)
    (hne : xs ≠ []) : ∃ x, M.face (M.edge x) = x := by
  have : Nonempty D := by
    cases xs with
    | nil => exact False.elim (hne rfl)
    | cons a xs => exact ⟨a⟩
  have : Nonempty (Quotient M.components) := ⟨Quotient.mk _ (Classical.choice ‹Nonempty D›)⟩
  have hco : 0 < Nat.card (Quotient M.components) := Nat.card_pos
  have hf := hb.cycles_eq_one hall hne
  by_contra hn
  push Not at hn
  have hv := cycles_le_half_of_no_fixed M.vertex hn
  change M.euler = _ at hG
  rw [PictureMap.euler,hf] at hG
  omega

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/OneFaceFilling.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)}

/-- Base case of planar extraction, proved from the combinatorial Euler
definition: a genus-zero picture with no interior darts has a zero-area
word filling. It is NOT postulated as a property of a picture. -/
theorem one_face_filling {w : Word A} (P : WordPicture R w) (hall : ∀ x, x ∈ P.outside) :
    Homotopy R w [] 0 := by
  by_cases he : P.outside = []
  · have hw : w = [] := by rw [← P.word,he]; rfl
    subst w
    exact .refl _
  obtain ⟨x,hx⟩ := P.pairing.single_face_leaf P.genusZero P.boundary hall he
  obtain ⟨i,hi,z,hz⟩ := P.boundary.adjacent_rotate (hall (P.pairing.edge x))
    (P.pairing.edge_ne x) hx
  let Q := P.rotate i
  have hq : Q.outside = []++P.pairing.edge x::x::z := hz
  have hc : Q.label (P.pairing.edge x) = invLetter (Q.label x) := P.paired x
  have H := one_face_filling (w := _) (Q.foldAt hq hc)
    (Q.all_outside_fold hq hc (P.all_outside_rotate hall i))
  have hword : w.rotate i = Q.label (P.pairing.edge x) :: Q.label x :: z.map Q.label :=
    Q.word.symm.trans (congrArg (List.map Q.label) hq)
  have hf : Homotopy R (w.rotate i) (z.map P.label) 0 := by
    rw [hword]
    apply Homotopy.free
    have hh : FreeGroup.mk [Q.label (P.pairing.edge x),Q.label x] = 1 := by
      rw [hc]
      change FreeGroup.mk (FreeGroup.invRev [Q.label x] ++ [Q.label x]) = 1
      rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk,inv_mul_cancel]
    change FreeGroup.mk ([Q.label (P.pairing.edge x),Q.label x] ++ z.map Q.label) = _
    rw [← FreeGroup.mul_mk,hh,one_mul]
    rfl
  have hfill : Homotopy R (w.rotate i) [] 0 := by
    simpa only [List.nil_append,Nat.zero_add] using hf.trans H
  apply Homotopy.unrotate_null i _ hfill
  have heq : P.outside.length = w.length := by simpa using congrArg List.length P.word
  omega
termination_by Fintype.card P.Dart
decreasing_by
  have hc := card_offPair (P.pairing.edge_ne x)
  change Fintype.card {y : P.Dart // OffPair (P.pairing.edge x) x y} < Fintype.card P.Dart
  omega

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/OutsideComponentFilling.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
variable (P : WordPicture R w)

/-- Components with no relator face are trees in genus zero even when the
whole picture has unrelated closed components. -/
theorem isolated_outside_filling
    (hclosed : ∀ x ∈ P.outside, P.pairing.edge x ∈ P.outside) :
    Homotopy R w [] 0 := by
  let p : P.Dart → Prop := fun x => x ∈ P.outside
  have hf : ∀ x, p (P.pairing.face x) ↔ p x := by
    intro x
    constructor
    · intro hx
      exact P.boundary.mem_of_sameCycle hx (SameCycle.rfl.apply_right.symm)
    · exact P.boundary.invariant
  have he : ∀ x, p (P.pairing.edge x) ↔ p x := by
    intro x
    constructor
    · intro hx
      simpa only [P.pairing.edge_edge] using hclosed _ hx
    · exact hclosed x
  let Q : WordPicture R w := {
    Dart := {x // p x}
    finite := @Subtype.fintype P.Dart p (fun x => Classical.propDecidable (p x)) P.finite
    pairing := P.pairing.restrict p hf he
    genusZero := P.pairing.restrict_genusZero p P.genusZero hf he
    label := fun x => P.label x.val
    paired := fun x => P.paired x.val
    outside := P.outside.attachWith p (fun _ hx => hx)
    boundary := P.boundary.lift (fun _ hx => hx) _ (fun _ _ => rfl)
    word := by
      rw [List.attachWith_map_val]
      exact P.word
    interior := fun x hx => False.elim (hx ((List.mem_attachWith _ x).mpr x.property)) }
  apply Q.one_face_filling
  intro x
  change x ∈ P.outside.attachWith p (fun _ hx => hx)
  exact (List.mem_attachWith _ x).mpr x.property

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/EdgeErase.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable (M : PictureMap D) (a : D)

omit [DecidableEq D] [Fintype D] in
lemma eraseEdge_invariant (x : D) :
    OffPair a (M.edge a) (M.edge x) ↔ OffPair a (M.edge a) x := by
  have h₁ : M.edge x = a ↔ x = M.edge a := by
    constructor
    · intro h; simpa only [M.edge_edge] using congrArg M.edge h
    · intro h; rw [h,M.edge_edge]
  have h₂ : M.edge x = M.edge a ↔ x = a := M.edge.apply_eq_iff_eq
  simp only [OffPair,ne_eq,h₁,h₂,and_comm]

/-- Deletion of an actual paired edge: its incident face boundaries are
spliced and the two indexed sides erased. No label or surface premise is
hidden in this finite permutation construction. -/
def eraseEdge : PictureMap {x // OffPair a (M.edge a) x} where
  face := erasePair (M.face * swap a (M.edge a)) (M.edge_ne a).symm
  edge := M.edge.subtypePerm (M.eraseEdge_invariant a)
  edge_sq := by ext x; change M.edge (M.edge x.val) = x.val; exact M.edge_edge _
  edge_ne := fun x he => M.edge_ne x.val (congrArg Subtype.val he)

omit [Fintype D] in
lemma eraseEdge_vertex (x : {x // OffPair a (M.edge a) x}) :
    ((M.eraseEdge a).vertex x).val = (erasePair M.vertex (M.edge_ne a).symm x).val := by
  change bypassPair (M.face * swap a (M.edge a)) a (M.edge a) (M.edge x.val) =
    bypassPair M.vertex a (M.edge a) x.val
  have hx := (M.eraseEdge_invariant a x.val).mpr x.property
  rw [bypassPair,bypassPair,bypass_away _ _ _ hx.2,bypass_away _ _ _ x.property.2,
    bypass_away _ _ _ hx.1,bypass_away _ _ _ x.property.1]
  simp only [vertex,mul_apply,swap_apply_of_ne_of_ne hx.1 hx.2,swap_apply_left]
  have hh : bypass (M.face * swap a (M.edge a)) a (M.edge a) =
      bypass (M.face * M.edge) a (M.edge a) := by
    simp only [bypass_away _ _ _ (M.edge_ne a),mul_apply,swap_apply_right,
      swap_apply_left,M.edge_edge]
  rw [hh]

lemma eraseEdge_face_orbits (x y : {x // OffPair a (M.edge a) x}) :
    (M.eraseEdge a).face.SameCycle x y ↔
      (M.face * swap a (M.edge a)).SameCycle x.val y.val :=
  erasePair_orbits _ (M.edge_ne a).symm _ _

omit [Fintype D] in
lemma eraseEdge_vertex_perm : (M.eraseEdge a).vertex =
    erasePair M.vertex (M.edge_ne a).symm := by
  ext x
  exact M.eraseEdge_vertex a x

end PictureMap
end HyperbolicObstruction.PictureSwitch
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/EdgeEraseBoundary.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]
namespace IsBoundary

lemma erase_head {f : Perm D} {a : D} {xs : List D} (h : IsBoundary f (a::xs)) :
    IsBoundary (bypass f a) xs := by
  refine ⟨h.nodup.of_cons,?_⟩
  intro x hx
  have ha : x ≠ a := fun he => (List.nodup_cons.mp h.nodup).1 (he ▸ hx)
  rw [← bypass_formPerm_head a xs h.nodup]
  rw [bypass_away _ _ _ ha,bypass_away _ _ _ ha,
    h.turn x (List.mem_cons_of_mem _ hx),h.turn a (by simp)]

lemma erase_at {f : Perm D} {a : D} {l r : List D} (h : IsBoundary f (l++a::r)) :
    IsBoundary (bypass f a) (l++r) := by
  have hh : IsBoundary f (a::(r++l)) := by
    simpa only [List.cons_append] using h.rotate_append
  exact hh.erase_head.rotate_append

/-- The two actual face cycles are spliced at the deleted paired sides. -/
lemma splice_heads {f : Perm D} {a b : D} {l r : List D}
    (hl : IsBoundary f (a::l)) (hr : IsBoundary f (b::r))
    (hd : ∀ x ∈ a::l, x ∉ b::r) :
    IsBoundary (f * swap a b) (a::(r++b::l)) := by
  have hl' : IsBoundary f (l++[a]) := by
    simpa using (hl.rotate_append (l := [a]) (r := l))
  have hr' : IsBoundary f (r++[b]) := by
    simpa using (hr.rotate_append (l := [b]) (r := r))
  obtain ⟨c,s,hs⟩ : ∃ c s, r++[b] = c::s := List.exists_cons_of_ne_nil (by simp)
  have hh := hl'.splice_append (hs ▸ hr') (by
    intro x hx hy
    apply hd x (by simpa only [List.mem_append,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false,false_or,or_comm] using hx)
    rw [← hs] at hy
    simpa only [List.mem_append,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false,false_or,or_comm] using hy)
  have hb : (c::s).getLast (by simp) = b := by simpa only [hs] using (List.getLast_append_singleton (a := b) r)
  rw [hb,← hs,List.append_assoc] at hh
  have hh' : IsBoundary (f*swap a b) (([a]++(r++[b]))++l) := hh.rotate_append
  simpa only [List.singleton_append,List.append_assoc,List.cons_append,List.nil_append] using hh'

omit [DecidableEq D] in
lemma splice_heads_offpair {a b : D} {l r : List D}
    (hn : (a::(r++b::l)).Nodup) : ∀ x ∈ r++l, OffPair a b x := by
  intro x hx
  have hh := List.nodup_cons.mp hn
  have hrl := List.nodup_append.mp hh.2
  refine ⟨?_,?_⟩
  · intro he
    apply hh.1
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (he ▸ hx)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (he ▸ hx))
  · intro he
    rcases List.mem_append.mp hx with hx | hx
    · exact hrl.2.2 x hx b (by simp) he
    · exact (List.nodup_cons.mp hrl.2.1).1 (he ▸ hx)

end IsBoundary
namespace PictureMap
variable (M : PictureMap D) {a : D} {l r : List D}

theorem eraseEdge_boundary (hl : IsBoundary M.face (a::l))
    (hr : IsBoundary M.face (M.edge a::r))
    (hne : ¬ M.face.SameCycle a (M.edge a)) :
    ∃ hp : ∀ x ∈ r++l, OffPair a (M.edge a) x,
      IsBoundary (M.eraseEdge a).face ((r++l).attachWith _ hp) := by
  have hs := hl.splice_heads hr (hl.disjoint hr (by simp) (by simp) hne)
  have hp := IsBoundary.splice_heads_offpair hs.nodup
  refine ⟨hp,?_⟩
  have hh : IsBoundary (bypassPair (M.face*swap a (M.edge a)) a (M.edge a)) (r++l) :=
    hs.erase_head.erase_at
  apply hh.lift hp (M.eraseEdge a).face
  intro x hx
  rfl

end PictureMap
end HyperbolicObstruction.PictureSwitch
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/EdgeEraseComponents.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D) (a : D)

/-- When the spliced face retains a side, deleting its paired edge cannot
create a new component. This is a quotient-of-darts proof, not a drawing. -/
lemma eraseEdge_components_le (c : {x // OffPair a (M.edge a) x})
    (ha : (M.face * swap a (M.edge a)).SameCycle a c.val)
    (hb : (M.face * swap a (M.edge a)).SameCycle (M.edge a) c.val) :
    Nat.card (Quotient (M.eraseEdge a).components) ≤ Nat.card (Quotient M.components) := by
  let rep : D → {x // OffPair a (M.edge a) x} :=
    fun x => if hx : OffPair a (M.edge a) x then ⟨x,hx⟩ else c
  let j : D → Quotient (M.eraseEdge a).components :=
    fun x => Quotient.mk _ (rep x)
  have hr (x : D) : (M.face * swap a (M.edge a)).SameCycle x (rep x).val := by
    by_cases hx : OffPair a (M.edge a) x
    · simp only [rep,dite_eq_left hx]; exact SameCycle.rfl
    · simp only [rep,dite_eq_right hx]
      have hx' : x = a ∨ x = M.edge a := by unfold OffPair at hx; tauto
      rcases hx' with rfl | rfl
      · exact ha
      · exact hb
  have hf : ∀ x y, (M.face * swap a (M.edge a)).SameCycle x y → j x = j y := by
    intro x y hxy
    apply Quotient.sound
    apply (M.eraseEdge a).face_le_components
    apply (M.eraseEdge_face_orbits a _ _).mpr
    exact (hr x).symm.trans (hxy.trans (hr y))
  have hrepA : rep a = c := dite_eq_right (fun h => h.1 rfl)
  have hrepB : rep (M.edge a) = c := dite_eq_right (fun h => h.2 rfl)
  have hswap : ∀ x, j (swap a (M.edge a) x) = j x := by
    intro x
    by_cases hxa : x = a
    · subst x
      rw [swap_apply_left]
      exact congrArg (Quotient.mk (M.eraseEdge a).components) (hrepB.trans hrepA.symm)
    by_cases hxb : x = M.edge a
    · subst x
      rw [swap_apply_right]
      exact congrArg (Quotient.mk (M.eraseEdge a).components) (hrepA.trans hrepB.symm)
    · rw [swap_apply_of_ne_of_ne hxa hxb]
  have he : ∀ x, j x = j (M.edge x) := by
    intro x
    by_cases hx : OffPair a (M.edge a) x
    · have hx' := (M.eraseEdge_invariant a x).mpr hx
      simp only [j,rep,dite_eq_left hx,dite_eq_left hx']
      apply Quotient.sound
      exact (M.eraseEdge a).edge_le_components (SameCycle.rfl (f := (M.eraseEdge a).edge) (x := ⟨x,hx⟩)).apply_right
    · have hx' : ¬ OffPair a (M.edge a) (M.edge x) :=
        fun h => hx ((M.eraseEdge_invariant a x).mp h)
      simp only [j,rep,dite_eq_right hx,dite_eq_right hx']
  have hj : M.components ≤ Setoid.ker j := by
    apply M.components_le
    · intro x
      have hh := hf (swap a (M.edge a) x) (M.face x) (by
        have hz := (SameCycle.rfl (f := M.face * swap a (M.edge a))
          (x := swap a (M.edge a) x)).apply_right
        simpa only [mul_apply,swap_apply_self] using hz)
      exact (hswap x).symm.trans hh
    · exact he
  let q : Quotient M.components → Quotient (M.eraseEdge a).components :=
    Quotient.lift j (fun _ _ h => hj h)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x,rfl⟩ := Quotient.exists_rep y
    refine ⟨Quotient.mk _ x.val,?_⟩
    change j x.val = Quotient.mk _ x
    simp only [j,rep,dite_eq_left x.property]
  let : Fintype (Quotient M.components) := Fintype.ofFinite _
  let : Fintype (Quotient (M.eraseEdge a).components) := Fintype.ofFinite _
  simpa only [← Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective q hq

lemma eraseEdge_component_witness (hne : ¬ M.face.SameCycle a (M.edge a))
    (hfixed : ¬ (M.face a = a ∧ M.face (M.edge a) = M.edge a)) :
    ∃ c : {x // OffPair a (M.edge a) x},
      (M.face * swap a (M.edge a)).SameCycle a c.val ∧
      (M.face * swap a (M.edge a)).SameCycle (M.edge a) c.val := by
  have hab : (M.face * swap a (M.edge a)).SameCycle a (M.edge a) :=
    sameCycle_after_swap_right M.face hne
  have hfa : M.face a ≠ M.edge a := by
    intro he; apply hne; rw [← he]; exact SameCycle.rfl.apply_right
  have hfb : M.face (M.edge a) ≠ a := by
    intro he
    have hh := (SameCycle.rfl (f := M.face) (x := M.edge a)).apply_right
    rw [he] at hh
    exact hne hh.symm
  by_cases haa : M.face a = a
  · have hbb : M.face (M.edge a) ≠ M.edge a := fun h => hfixed ⟨haa,h⟩
    have hc : (M.face * swap a (M.edge a)).SameCycle a (M.face (M.edge a)) := by
      simpa only [mul_apply,swap_apply_left] using
        (SameCycle.rfl (f := M.face * swap a (M.edge a)) (x := a)).apply_right
    exact ⟨⟨M.face (M.edge a),hfb,hbb⟩,hc,hab.symm.trans hc⟩
  · have hc : (M.face * swap a (M.edge a)).SameCycle (M.edge a) (M.face a) := by
      simpa only [mul_apply,swap_apply_right] using
        (SameCycle.rfl (f := M.face * swap a (M.edge a)) (x := M.edge a)).apply_right
    exact ⟨⟨M.face a,haa,hfa⟩,hab.trans hc,hc⟩

end HyperbolicObstruction.PictureSwitch.PictureMap
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/EdgeEraseGenus.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D) (a : D)

lemma eraseEdge_euler (hne : ¬ M.face.SameCycle a (M.edge a))
    (hfixed : ¬ (M.face a = a ∧ M.face (M.edge a) = M.edge a)) :
    (M.eraseEdge a).euler = M.euler := by
  have hfa : M.face a ≠ M.edge a := by
    intro he; apply hne; rw [← he]; exact SameCycle.rfl.apply_right
  have hfb : M.face (M.edge a) ≠ a := by
    intro he
    have hh := (SameCycle.rfl (f := M.face) (x := M.edge a)).apply_right
    rw [he] at hh
    exact hne hh.symm
  have hv : M.vertex a ≠ a := hfb
  have hf : (M.face * swap a (M.edge a)) a ≠ a := by
    simpa only [mul_apply,swap_apply_left] using hfb
  have hbvp : bypass M.vertex a (M.edge a) ≠ M.edge a := by
    rw [bypass_away _ _ _ (M.edge_ne a)]
    simp only [vertex,mul_apply,M.edge_edge]
    by_cases h : M.face a = a
    · rw [ite_eq_left h]; exact fun hb => hfixed ⟨h,hb⟩
    · rw [ite_eq_right h]; exact hfa
  have hbfp : bypass (M.face * swap a (M.edge a)) a (M.edge a) ≠ M.edge a := by
    simpa only [bypass_away _ _ _ (M.edge_ne a),vertex,mul_apply,M.edge_edge,
      swap_apply_right,swap_apply_left] using hbvp
  have hcV := erasePair_cycles M.vertex (M.edge_ne a).symm hv hbvp
  have hcF := erasePair_cycles (M.face * swap a (M.edge a)) (M.edge_ne a).symm hf hbfp
  have hm := cycles_merge_right M.face hne
  have hD := card_offPair (M.edge_ne a).symm
  rw [euler,euler,M.eraseEdge_vertex_perm a,hcV]
  change cycles M.vertex + cycles (erasePair (M.face * swap a (M.edge a)) (M.edge_ne a).symm) - _ = _
  rw [hcF]
  omega

/-- Deleting an edge separating two distinct face cycles preserves actual
combinatorial genus zero, including the component consisting of two monogons. -/
theorem eraseEdge_genusZero (hG : M.GenusZero)
    (hne : ¬ M.face.SameCycle a (M.edge a)) : (M.eraseEdge a).GenusZero := by
  by_cases hfixed : M.face a = a ∧ M.face (M.edge a) = M.edge a
  · have hinv := offPair_invariant hfixed.1 hfixed.2
    have heq : M.eraseEdge a = M.restrict (OffPair a (M.edge a)) hinv (M.eraseEdge_invariant a) := by
      apply PictureMap.ext
      · ext x
        change bypassPair (M.face * swap a (M.edge a)) a (M.edge a) x.val = M.face x.val
        have hx := (hinv x.val).mpr x.property
        rw [bypassPair,bypass_away _ _ _ x.property.2,bypass_away _ _ _ x.property.1]
        simp only [mul_apply,swap_apply_of_ne_of_ne x.property.1 x.property.2,
          ite_eq_right hx.1,ite_eq_right hx.2]
      · rfl
    rw [heq]
    exact M.restrict_genusZero _ hG hinv (M.eraseEdge_invariant a)
  · obtain ⟨c,ha,hb⟩ := M.eraseEdge_component_witness a hne hfixed
    have hc := M.eraseEdge_components_le a c ha hb
    have he := M.eraseEdge_euler a hne hfixed
    have hh := (M.eraseEdge a).euler_le
    change M.euler = _ at hG
    change (M.eraseEdge a).euler = _
    omega

end HyperbolicObstruction.PictureSwitch.PictureMap
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WordPicturePeel.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]
namespace PictureMap
variable (M : PictureMap D) {a : D} {xs : List D}

lemma eraseEdge_other_boundary (h : IsBoundary M.face xs)
    (ha : a ∉ xs) (hb : M.edge a ∉ xs) :
    IsBoundary (M.eraseEdge a).face
      (xs.attachWith (OffPair a (M.edge a))
        (fun _ hx => ⟨fun he => ha (he ▸ hx), fun he => hb (he ▸ hx)⟩)) := by
  apply h.lift
  intro x hx
  have hxa : x ≠ a := fun he => ha (he ▸ hx)
  have hxb : x ≠ M.edge a := fun he => hb (he ▸ hx)
  have hfa : M.face x ≠ a := fun he => ha (he ▸ h.invariant hx)
  have hfb : M.face x ≠ M.edge a := fun he => hb (he ▸ h.invariant hx)
  change bypassPair (M.face*swap a (M.edge a)) a (M.edge a) x = M.face x
  rw [bypassPair,bypass_away _ _ _ hxb,bypass_away _ _ _ hxa]
  simp only [mul_apply,swap_apply_of_ne_of_ne hxa hxb,ite_eq_right hfa,ite_eq_right hfb]

end PictureMap
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
variable (P : WordPicture R w)

/-- Peeling a genuine interior face adjacent to the outside deletes one
paired edge and retains every other indexed relator boundary and label. -/
def peelAt {a : P.Dart} {l r : List P.Dart} (he : P.outside = a::l)
    (hr : IsBoundary P.pairing.face (P.pairing.edge a::r))
    (hne : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) :
    WordPicture R ((r++l).map P.label) := by
  have hl : IsBoundary P.pairing.face (a::l) := he ▸ P.boundary
  have hs := hl.splice_heads hr (hl.disjoint hr (by simp) (by simp) hne)
  have hp := IsBoundary.splice_heads_offpair hs.nodup
  let M := P.pairing.eraseEdge a
  refine {
    Dart := {x // OffPair a (P.pairing.edge a) x}
    pairing := M
    genusZero := P.pairing.eraseEdge_genusZero a P.genusZero hne
    label := P.label ∘ Subtype.val
    paired := fun x => P.paired x.val
    outside := (r++l).attachWith (OffPair a (P.pairing.edge a)) hp
    boundary := ?_
    word := List.attachWith_map_val hp
    interior := ?_ }
  · apply hs.erase_head.erase_at.lift hp
    intro x hx
    rfl
  · intro x hx
    have hxrl : x.val ∉ r++l := fun h => hx ((List.mem_attachWith hp x).mpr h)
    have hxo : x.val ∉ P.outside := by
      rw [he]
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact x.property.1 h
      · exact hxrl (List.mem_append_right _ h)
    have hxi : x.val ∉ P.pairing.edge a::r := by
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact x.property.2 h
      · exact hxrl (List.mem_append_left _ h)
    obtain ⟨xs,hxs,hxm,hrel⟩ := P.interior x.val hxo
    have ha : a ∉ xs := by
      intro ha
      exact hxo (P.boundary.mem_of_sameCycle (by rw [he]; simp) (hxs.sameCycle ha hxm))
    have hb : P.pairing.edge a ∉ xs := by
      intro hb
      exact hxi (hr.mem_of_sameCycle (by simp) (hxs.sameCycle hb hxm))
    have hp' : ∀ y ∈ xs, OffPair a (P.pairing.edge a) y :=
      fun y hy => ⟨fun he => ha (he ▸ hy),fun he => hb (he ▸ hy)⟩
    refine ⟨xs.attachWith _ hp',P.pairing.eraseEdge_other_boundary hxs ha hb,
      (List.mem_attachWith hp' x).mpr hxm,?_⟩
    simpa only [Function.comp_def,List.attachWith_map_val] using hrel

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/EdgeEraseCount.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma erasePair_cycles_le (p : Perm D) {a b : D} (hab : a ≠ b) :
    cycles (erasePair p hab) ≤ cycles p := by
  let q := bypassPair p a b
  have hqA : q a = a := bypassPair_a p hab
  have hqB : q b = b := bypassPair_b p a b
  let s := q.subtypePerm (p := fun x => ¬ OffPair a b x)
    (fun x => not_congr (offPair_invariant hqA hqB x))
  have hc : cycles q = cycles (erasePair p hab) + cycles s := by
    simpa only [cycles_eq_card_classes,erasePair,q,s] using
      (cycles_subtype_split (P := OffPair a b) q (offPair_invariant hqA hqB))
  have hs : s = 1 := by
    ext x
    change q x.val = x.val
    have hx : x.val = a ∨ x.val = b := by
      have hh := x.property
      unfold OffPair at hh
      tauto
    rcases hx with hx | hx
    · rw [hx,hqA]
    · rw [hx,hqB]
  have hcard : Fintype.card {x : D // ¬ OffPair a b x} = 2 := by
    rw [Fintype.card_of_subtype ({a,b} : Finset D) (by intro x; simp only [Finset.mem_insert,Finset.mem_singleton,OffPair]; tauto)]
    simp [hab]
  have hsC : cycles s = 2 := by rw [hs]; simp [cycles,defect,hcard]
  have hqC : cycles q ≤ cycles p + 2 := by
    change cycles (bypass (bypass p a) b) ≤ _
    rw [bypass_cycles,bypass_cycles]
    split_ifs <;> omega
  rw [hsC] at hc
  omega

namespace PictureMap
lemma eraseEdge_faces_le (M : PictureMap D) (a : D)
    (hne : ¬ M.face.SameCycle a (M.edge a)) :
    cycles (M.eraseEdge a).face + 1 ≤ cycles M.face := by
  have h₁ := erasePair_cycles_le (M.face*swap a (M.edge a)) (M.edge_ne a).symm
  have h₂ := cycles_merge_right M.face hne
  change cycles (erasePair (M.face*swap a (M.edge a)) (M.edge_ne a).symm) + 1 ≤ _
  omega
end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PathHomotopyTopology.lean
section

namespace OAI

section


/-! The genuine compact-open path space realizes relative homotopies as paths.
This is the two-dimensional path-space interface used for cellular obstructions. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.PathHomotopyTopology
variable {X : Type*} [TopologicalSpace X] {a b : X} {p q : Path a b}

def fromHomotopy (H : p.Homotopy q) : Path p q where
  toFun := H.eval
  continuous_toFun := Path.continuous_uncurry_iff.mp H.continuous
  source' := H.eval_zero
  target' := H.eval_one

def toHomotopy (P : Path p q) : p.Homotopy q where
  toFun tx := P tx.1 tx.2
  continuous_toFun := Path.continuous_uncurry_iff.mpr P.continuous
  map_zero_left x := by simp
  map_one_left x := by simp
  prop' t x hx := by
    rcases hx with hx|hx
    · subst x; simp
    · simp only [Set.mem_singleton_iff] at hx
      subst x; simp

@[simp] lemma fromHomotopy_apply (H : p.Homotopy q) (t s : I) :
    fromHomotopy H t s = H (t,s) := rfl
@[simp] lemma toHomotopy_apply (P : Path p q) (t s : I) :
    toHomotopy P (t,s) = P t s := rfl

/-- No homotopy classes are collapsed by this change of representation. -/
def equiv : (p.Homotopy q) ≃ Path p q where
  toFun := fromHomotopy
  invFun := toHomotopy
  left_inv H := by ext tx; rfl
  right_inv P := by ext t s; rfl

lemma joined_iff_homotopic : Joined p q ↔ p.Homotopic q := by
  exact ⟨fun h => h.somePath |> toHomotopy |> Nonempty.intro,
    fun ⟨H⟩ => ⟨fromHomotopy H⟩⟩

end HyperbolicObstruction.PathHomotopyTopology
end
end

section

end

end OAI

end

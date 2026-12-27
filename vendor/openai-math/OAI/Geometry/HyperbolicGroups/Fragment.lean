-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.GraphGroupWalk
import OAI.Geometry.HyperbolicGroups.FrozenWalk
import OAI.Geometry.HyperbolicGroups.CouplingError
import OAI.Geometry.HyperbolicGroups.IndexedPictureBasic
import OAI.Geometry.HyperbolicGroups.WalkClasses
import OAI.Geometry.HyperbolicGroups.DipoleStepChain
import OAI.Geometry.HyperbolicGroups.BoundaryRotation
import OAI.Geometry.HyperbolicGroups.IndexedPayment

-- OAI/Geometry/HyperbolicGroups/ConeFrozenTarget.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

private def freeReverse : Perm (Top n w × MacroGraph.graph.Dart) where
  toFun s := (s.1,s.2.symm)
  invFun s := (s.1,s.2.symm)
  left_inv := by intro s; rcases s with ⟨a,e⟩; rfl
  right_inv := by intro s; rcases s with ⟨a,e⟩; rfl

variable {A : Type*} [AddCommGroup A]

def walkFrozenTarget (c : Top n w → MacroGraph.graph.Dart → A)
    (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A) :
    FrozenTarget (walkTarget n w d c hc f) where
  next := Equiv.sumCongr 1 (frozenBoundary n w d).next
  reverse := Equiv.sumCongr (freeReverse n w) (frozenBoundary n w d).opposite
  reverse_eq := by rintro (s | s) <;> rfl
  reverse_sq := by
    apply Equiv.ext
    rintro (⟨a,e⟩ | ⟨a,b,i⟩)
    · rfl
    · cases b <;> rfl
  reverse_next := by
    rintro (s | s)
    · rfl
    · exact congrArg Sum.inr ((frozenBoundary n w d).reverse_next s)
  opposite_cycle := by
    let F : WalkStep n w d → Option (Top n w × MacroGraph.graph.Dart) :=
      fun s => match s with | .inl a => some a | .inr _ => none
    let G : WalkStep n w d → Option Bool :=
      fun s => match s with | .inl _ => none | .inr a => some a.2.1
    have hF : ∀ s, F ((Equiv.sumCongr (1 : Perm (Top n w × MacroGraph.graph.Dart)) (frozenBoundary n w d).next) s) = F s := by
      rintro (s | s) <;> rfl
    have hG : ∀ s, G ((Equiv.sumCongr (1 : Perm (Top n w × MacroGraph.graph.Dart)) (frozenBoundary n w d).next) s) = G s := by
      rintro (s | s) <;> rfl
    rintro (⟨a,e⟩ | ⟨a,b,i⟩) h
    · have hh := sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Option (Top n w × MacroGraph.graph.Dart)))) hF h)
      have he : e = e.symm := congrArg Prod.snd (Option.some.inj hh)
      exact e.fst_ne_snd (congrArg (fun e : MacroGraph.graph.Dart => e.fst) he)
    · have hh := sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Option Bool))) hG h)
      cases b <;> cases hh
  opposite_weight := by
    rintro (s | s)
    · exact walkWeight_opposite n w d c hc f (.inl s)
    · exact walkWeight_opposite n w d c hc f (.inr s)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/FrozenSideExists.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open Equiv Equiv.Perm
variable {C L V : Type*} (B : Boundary C L V)
lemma side_sameCycle (c : C) (o : Bool) (i j : Fin (B.size c)) :
    B.next.SameCycle ⟨c,o,i⟩ ⟨c,o,j⟩ := by
  have hr : (finRotate (B.size c)).SameCycle i j := by
    by_cases hh : 2 ≤ B.size c
    · apply (isCycle_finRotate_of_le hh).sameCycle
      · exact mem_support.mp (by rw [support_finRotate_of_le hh]; exact Finset.mem_univ i)
      · exact mem_support.mp (by rw [support_finRotate_of_le hh]; exact Finset.mem_univ j)
    · have hij : i = j := Fin.ext (by omega)
      exact hij.sameCycle _
  cases o
  · apply sameCycle_inv.mp
    apply semiconj_perm_sameCycle (f := finRotate (B.size c))
      (j := fun i => (⟨c,false,i⟩ : B.Side)) _ hr
    intro i
    rfl
  · apply semiconj_perm_sameCycle (f := finRotate (B.size c))
      (j := fun i => (⟨c,true,i⟩ : B.Side)) _ hr
    intro i
    rfl
end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma frozen_side_exists (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {k : FrozenCell n w d} {o : Bool} {i : Fin ((frozenBoundary n w d).size k)}
    (hx : P.index x = .inr ⟨k,o,i⟩) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ y, P.pairing.face.SameCycle x y ∧ P.index y = .inr ⟨k,o,j⟩ := by
  let x' : P.FrozenDart := ⟨x,by rw [hx]; rfl⟩
  have hh : (walkFrozenTarget n w d c hc f).next.SameCycle (P.index x) (.inr ⟨k,o,j⟩) := by
    rw [hx]
    apply semiconj_perm_sameCycle (f := (frozenBoundary n w d).next)
      (j := Sum.inr) (fun s => rfl) ((frozenBoundary n w d).side_sameCycle k o i j)
  obtain ⟨y,hy,he⟩ := hm.orbit_surjective x' hh
  exact ⟨y.val,sameCycle_subtypePerm.mp hy,he⟩

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ConeCellWalk.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The actual oriented macro edge in the indexed attaching polygon. -/
def topDart (a : TopPolygon n w) (i : Fin a.2.2.val.length) : MacroGraph.graph.Dart :=
  ⟨(a.2.2.val.getVert i.val,
    a.2.2.val.getVert ((finRotate a.2.2.val.length) i).val),
    (MacroGraph.ofCycle a.2.2.val a.2.2.property).adjacent i⟩

/-- Forget only the choice of simple circuit surrounding a top step.
Frozen fan/decorative cell identities and all their positions are retained. -/
def cellWalkStep : (boundary n w d).Side → WalkStep n w d
  | ⟨.inl a,b,i⟩ => .inr ⟨.inl a,b,i⟩
  | ⟨.inr (.inl a),b,i⟩ => .inl (a.1,if b then topDart n w a i else (topDart n w a i).symm)
  | ⟨.inr (.inr a),b,i⟩ => .inr ⟨.inr a,b,i⟩

lemma cellWalkStep_label (s : (boundary n w d).Side) :
    walkLabel n w d (cellWalkStep n w d s) = (boundary n w d).sideLabel s := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a)
  · rfl
  · cases b with
    | false => exact macroStep_reverse n w a.1 _
    | true => rfl
  · rfl

lemma cellWalkStep_kind (s : (boundary n w d).Side) :
    walkKind n w d (cellWalkStep n w d ((boundary n w d).next s)) =
      walkKind n w d (cellWalkStep n w d s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a) <;> rfl

lemma cellWalkStep_closed (s : (boundary n w d).Side) :
    walkFront n w d (cellWalkStep n w d ((boundary n w d).next s)) =
      walkBack n w d (cellWalkStep n w d s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a)
  · exact congrArg Sum.inr ((frozenBoundary n w d).next_start ⟨.inl a,b,i⟩)
  · cases b with
    | false =>
      change Sum.inl (a.1,a.2.2.val.getVert
        ((finRotate a.2.2.val.length) ((finRotate a.2.2.val.length)⁻¹ i)).val) =
          Sum.inl (a.1,a.2.2.val.getVert i.val)
      change Fin a.2.2.val.length at i
      rw [Perm.inv_def,Equiv.apply_symm_apply]
    | true => rfl
  · exact congrArg Sum.inr ((frozenBoundary n w d).next_start ⟨.inr a,b,i⟩)

lemma cellWalkStep_frozen_next (s : (boundary n w d).Side)
    (h : walkFree n w d (walkKind n w d (cellWalkStep n w d s)) = false) :
    cellWalkStep n w d ((boundary n w d).next s) =
      (Equiv.sumCongr (1 : Perm (Top n w × MacroGraph.graph.Dart)) (frozenBoundary n w d).next)
        (cellWalkStep n w d s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a)
  · rfl
  · cases h
  · rfl

lemma cellWalkStep_frozen_inj {s t : (boundary n w d).Side}
    (h : walkFree n w d (walkKind n w d (cellWalkStep n w d s)) = false)
    (he : cellWalkStep n w d s = cellWalkStep n w d t) : s = t := by
  rcases s with ⟨a,b,i⟩
  rcases t with ⟨a',b',i'⟩
  rcases a with a | (a | a)
  · rcases a' with a' | (a' | a')
    · have hh := Sum.inr.inj he
      have ha : a = a' := Sum.inl.inj (Sigma.mk.inj hh).1
      subst a'
      have hi := eq_of_heq (Sigma.mk.inj hh).2
      cases hi
      rfl
    · cases he
    · have hh := (Sigma.mk.inj (Sum.inr.inj he)).1
      cases hh
  · cases h
  · rcases a' with a' | (a' | a')
    · have hh := (Sigma.mk.inj (Sum.inr.inj he)).1
      cases hh
    · cases he
    · have hh := Sum.inr.inj he
      have ha : a = a' := Sum.inr.inj (Sigma.mk.inj hh).1
      subst a'
      have hi := eq_of_heq (Sigma.mk.inj hh).2
      cases hi
      rfl

variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (weight : Cell n w d → A)
universe u
variable (P : CellPicture.{u} (target n w d weight))

/-- Raw mixed pictures are now produced from actual indexed cellular pictures;
no simple/reduced/fan-link condition is assumed at this bridge. -/
def cellToWalk : WalkPicture.{u} (walkTarget n w d c hc f) where
  Dart := P.Dart
  pairing := P.pairing
  index := cellWalkStep n w d ∘ P.index
  closed := by
    intro x
    change walkFront n w d (cellWalkStep n w d (P.index (P.pairing.face x))) = _
    rw [P.mapped.commute]
    exact cellWalkStep_closed n w d _
  kind := by
    intro x
    change walkKind n w d (cellWalkStep n w d (P.index (P.pairing.face x))) = _
    rw [P.mapped.commute]
    exact cellWalkStep_kind n w d _
  paired := by
    intro x
    change walkLabel n w d (cellWalkStep n w d (P.index (P.pairing.edge x))) =
      rev n w (walkLabel n w d (cellWalkStep n w d (P.index x)))
    rw [cellWalkStep_label,cellWalkStep_label]
    exact P.respects.2 x
  genusZero := P.genusZero

lemma cellToWalk_frozen : (cellToWalk n w d c hc f weight P).FrozenMapped
    (walkFrozenTarget n w d c hc f) := by
  constructor
  · intro x
    change cellWalkStep n w d (P.index (P.pairing.face x.val)) = _
    exact (congrArg (cellWalkStep n w d) (P.mapped.commute x.val)).trans
      (cellWalkStep_frozen_next n w d _ x.property)
  · intro x y hxy he
    apply Subtype.ext
    apply P.mapped.injective
    · exact semiconj_perm_sameCycle (j := fun x : (cellToWalk n w d c hc f weight P).FrozenDart => (x.val : P.Dart))
        (t := P.pairing.face) (fun _ => rfl) hxy
    · exact cellWalkStep_frozen_inj n w d x.property he

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/FaceChainSelection.lean
section

namespace OAI

section


/-! Counting one selected position on each actual indexed face. -/
noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D S A : Type*} [Fintype D] [DecidableEq D] [AddCommMonoid A]

omit [DecidableEq D] in
lemma faceChain_eq_selected (f : Perm D) (w : D → A) (hw : ∀ x, w (f x) = w x)
    (p : D → Prop) (hp : ∀ a, ∃! b, f.SameCycle a b ∧ p b) :
    faceChain f w hw = ∑ x : Subtype p, w x.val := by
  let j : Subtype p → Quotient (SameCycle.setoid f) := fun x => Quotient.mk _ x.val
  have hj : Function.Bijective j := by
    constructor
    · intro x y he
      have hxy : f.SameCycle x.val y.val := Quotient.exact he
      obtain ⟨b,hb,hub⟩ := hp x.val
      exact Subtype.ext ((hub x.val ⟨SameCycle.rfl,x.property⟩).trans
        (hub y.val ⟨hxy,y.property⟩).symm)
    · intro q
      induction q using Quotient.inductionOn with | h a =>
        obtain ⟨b,hb,_⟩ := hp a
        exact ⟨⟨b,hb.2⟩,Quotient.sound hb.1.symm⟩
  let e := Equiv.ofBijective j hj
  unfold faceChain classSum
  exact (Fintype.sum_equiv e (fun x : Subtype p => w x.val) _ (fun x => rfl)).symm

omit [DecidableEq D] in
lemma faceChain_eq_ite (f : Perm D) (w : D → A) (hw : ∀ x, w (f x) = w x)
    (p : D → Prop) (hp : ∀ a, ∃! b, f.SameCycle a b ∧ p b) :
    faceChain f w hw = ∑ x : D, if p x then w x else 0 := by
  rw [faceChain_eq_selected f w hw p hp]
  exact HyperbolicObstruction.sum_subtype_eq_ite p w

omit [Fintype D] [DecidableEq D] in
lemma IndexedFaceMap.selected (f : Perm D) (t : Perm S) (j : D → S)
    (hm : IndexedFaceMap f t j) (p : S → Prop)
    (hp : ∀ s, ∃! z, t.SameCycle s z ∧ p z) :
    ∀ a, ∃! b, f.SameCycle a b ∧ p (j b) := by
  intro a
  obtain ⟨s,hs,hus⟩ := hp (j a)
  obtain ⟨b,hb,hjb⟩ := hm.orbit_surjective a hs.1
  refine ⟨b,⟨hb,hjb ▸ hs.2⟩,?_⟩
  intro y hy
  have hys := hus (j y) ⟨semiconj_perm_sameCycle hm.commute hy.1,hy.2⟩
  exact hm.injective (hy.1.symm.trans hb) (hys.trans hjb.symm)

namespace PolygonTarget.Boundary
variable {C L V : Type*} (B : Boundary C L V)

lemma cell_cycle {s t : B.Side} (h : B.next.SameCycle s t) : s.1 = t.1 := by
  exact sameCycle_one.mp (semiconj_perm_sameCycle
    (t := (1 : Perm C)) (j := fun s : B.Side => s.1) (fun _ => rfl) h)

lemma marked_unique (mark : ∀ c, Fin (B.size c)) (s : B.Side) :
    ∃! t : B.Side, B.next.SameCycle s t ∧ t.2.2 = mark t.1 := by
  rcases s with ⟨c,b,i⟩
  refine ⟨⟨c,b,mark c⟩,⟨B.side_sameCycle c b i (mark c),rfl⟩,?_⟩
  rintro ⟨a,z,j⟩ ⟨hh,hj⟩
  have ha := B.cell_cycle hh
  have hz := B.orientation_cycle hh
  dsimp at ha hz hj
  subst a; subst z; subst j
  rfl
end PolygonTarget.Boundary
end HyperbolicObstruction.PictureSwitch
end
end

section

end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/IndexedPictureClosed.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*} {R : Set (Word E)}
  {B : PolygonTarget.Boundary C (E × Bool) V} {P : WordPicture R []}
namespace Indexing
variable (I : Indexing B P)

lemma closed_index_exists (x : P.Dart) : ∃ s, I.index x = some s := by
  have hout : P.outside = [] := List.map_eq_nil_iff.mp P.word
  cases hx : I.index x with
  | none => have hh := (I.outside x).mp hx; simp [hout] at hh
  | some s => exact ⟨s,rfl⟩

def closedIndex (x : P.Dart) : B.Side := (I.closed_index_exists x).choose
lemma closedIndex_spec (x : P.Dart) : I.index x = some (I.closedIndex x) :=
  (I.closed_index_exists x).choose_spec

lemma closed_mapped : IndexedFaceMap P.pairing.face B.next I.closedIndex := by
  constructor
  · intro x
    apply Option.some.inj
    rw [← I.closedIndex_spec, I.commute,I.closedIndex_spec]
    rfl
  · intro x y hxy he
    exact I.injective hxy (I.closedIndex x) (I.closedIndex_spec x)
      ((I.closedIndex_spec y).trans (congrArg some he.symm))

variable {A : Type*} [AddCommGroup A]
  (hrev : B.rev = invLetter) (weight : C → A)

def closedPicture : CellPicture (B.target weight (fun _ => false) (by intro _ impossible; cases impossible)) where
  Dart := P.Dart
  pairing := P.pairing
  genusZero := P.genusZero
  index := I.closedIndex
  mapped := I.closed_mapped
  respects := (B.target weight (fun _ => false) (by intro _ impossible; cases impossible)).respects_of_edge
    P.pairing I.closedIndex I.closed_mapped (by
      intro x
      change B.sideLabel (I.closedIndex (P.pairing.edge x)) = B.rev (B.sideLabel (I.closedIndex x))
      rw [← I.label _ _ (I.closedIndex_spec _),← I.label _ _ (I.closedIndex_spec _),hrev]
      exact P.paired x)

lemma closed_chain : (I.closedPicture hrev weight).chain = I.chain weight := by
  let T := B.target weight (fun _ => false) (by intro _ impossible; cases impossible)
  have hh := faceChain_eq_ite P.pairing.face (B.weight weight ∘ I.closedIndex)
    (fun x => by rw [Function.comp_apply,I.closed_mapped.commute]; rfl)
    (fun x => (I.closedIndex x).2.2 = (⟨0,B.positive (I.closedIndex x).1⟩ : Fin _))
    (I.closed_mapped.selected _ _ _ _ (B.marked_unique (fun c => ⟨0,B.positive c⟩)))
  change faceChain P.pairing.face (B.weight weight ∘ I.closedIndex) _ = _
  rw [hh]
  apply Finset.sum_congr rfl
  intro x _
  rw [I.closedIndex_spec]
  simp only [cornerWeight,Function.comp_apply,Fin.ext_iff]

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/MergeWalk.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D C L V : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable {M : PictureMap D} {a b : D} (h : M.MergeSide a b)

lemma mergeEdge_respects {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) :
    (M.mergeEdge h).Respects (label ∘ Subtype.val) start rev := by
  constructor
  · intro x
    have hc : M.vertex.SameCycle x.val ((M.mergeEdge h).vertex x).val := by
      apply (erasePair_orbits M.vertex h.ne x ((M.mergeEdge h).vertex x)).mp
      rw [← M.mergeEdge_vertex h]
      exact SameCycle.rfl.apply_right
    exact ((sameCycle_le_of_apply (s := Setoid.ker (start ∘ label))
      (fun x => (hM.1 x).symm)) hc).symm
  · intro x
    exact hM.2 x.val

lemma mergeEdge_kind {kind : D → C} (hk : M.FaceKind kind) (hab : kind a = kind b) :
    (M.mergeEdge h).FaceKind (kind ∘ Subtype.val) := by
  intro x
  have hc : (M.splice a b).face.SameCycle x.val ((M.mergeEdge h).face x).val := by
    exact (erasePair_orbits (M.face * swap a b) h.ne x ((M.mergeEdge h).face x)).mp SameCycle.rfl.apply_right
  exact (kind_cycle (splice_kind hk hab) hc).symm

omit [Fintype D] in
lemma mergeEdge_face_of_away (x : {x // OffPair a b x})
    (ha : M.face x.val ≠ a) (hb : M.face x.val ≠ b) :
    ((M.mergeEdge h).face x).val = M.face x.val := by
  change bypass (bypass (M.face * swap a b) a) b x.val = M.face x.val
  rw [bypass_away _ _ _ x.property.2,bypass_away _ _ _ x.property.1]
  simp only [mul_apply,swap_apply_of_ne_of_ne x.property.1 x.property.2,ite_eq_right ha,ite_eq_right hb]

omit [Fintype D] in
lemma mergeEdge_face_hit_left (x : {x // OffPair a b x})
    (hx : M.face x.val = a) : ((M.mergeEdge h).face x).val = M.face b := by
  change bypass (bypass (M.face * swap a b) a) b x.val = M.face b
  rw [bypass_away _ _ _ x.property.2,bypass_away _ _ _ x.property.1]
  simp only [mul_apply,swap_apply_of_ne_of_ne x.property.1 x.property.2,hx,ite_eq_left,
    swap_apply_left,ite_eq_right h.right_nonmonogon]

omit [Fintype D] in
lemma mergeEdge_face_hit_right (x : {x // OffPair a b x})
    (hx : M.face x.val = b) : ((M.mergeEdge h).face x).val = M.face a := by
  change bypass (bypass (M.face * swap a b) a) b x.val = M.face a
  rw [bypass_away _ _ _ x.property.2,bypass_away _ _ _ x.property.1]
  simp only [mul_apply,swap_apply_of_ne_of_ne x.property.1 x.property.2,hx,ite_eq_right h.ne.symm,ite_eq_left]
  exact h.crossed_b

omit [Fintype D] in
/-- Closure in indexed template vertices is retained even though adjacent
polygons belonging to OTHER occurrences use different template vertex types.
Only the two cancelling sides need agree as opposite template steps. -/
lemma mergeEdge_closed_local {source target : D → V} (hc : M.FaceClosed source target)
    (ha : source a = target b) (hb : source b = target a) :
    (M.mergeEdge h).FaceClosed (source ∘ Subtype.val) (target ∘ Subtype.val) := by
  intro x
  change source ((M.mergeEdge h).face x).val = target x.val
  by_cases hxa : M.face x.val = a
  · rw [mergeEdge_face_hit_left h x hxa,hc,← ha]
    exact (congrArg source hxa).symm.trans (hc x.val)
  by_cases hxb : M.face x.val = b
  · rw [mergeEdge_face_hit_right h x hxb,hc,← hb]
    exact (congrArg source hxb).symm.trans (hc x.val)
  · rw [mergeEdge_face_of_away h x hxa hxb,hc]

omit [Fintype D] in
/-- Any frozen kind disjoint from the cancelled kind retains its complete
face cycles and side indices under the common-side cancellation. -/
lemma mergeEdge_face_frozen {kind : D → C} (hk : M.FaceKind kind)
    (free : C → Bool) (ha : free (kind a) = true) (hb : free (kind b) = true)
    (x : {x // OffPair a b x}) (hx : free (kind x.val) = false) :
    ((M.mergeEdge h).face x).val = M.face x.val := by
  apply mergeEdge_face_of_away h x
  · intro he
    have hh := congrArg free (hk x.val)
    rw [he,ha,hx] at hh
    cases hh
  · intro he
    have hh := congrArg free (hk x.val)
    rw [he,hb,hx] at hh
    cases hh

/-- Closed target face walks remain closed after deleting the common side.
This uses only edge reversal and original closure, and is unaffected by any
other common vertices or edges of the two polygons. -/
lemma mergeEdge_closed {source target : D → V} (hc : M.FaceClosed source target)
    (he : ∀ x, source (M.edge x) = target x) :
    (M.mergeEdge h).FaceClosed (source ∘ Subtype.val) (target ∘ Subtype.val) := by
  have hv : ∀ x, source (M.vertex x) = source x := by
    intro x
    change source (M.face (M.edge x)) = source x
    rw [hc,← he,M.edge_edge]
  intro x
  let y := (M.mergeEdge h).edge x
  have hcyc : M.vertex.SameCycle y.val ((M.mergeEdge h).vertex y).val := by
    apply (erasePair_orbits M.vertex h.ne y ((M.mergeEdge h).vertex y)).mp
    rw [← M.mergeEdge_vertex h]
    exact SameCycle.rfl.apply_right
  have hs := (sameCycle_le_of_apply (s := Setoid.ker source) (fun x => (hv x).symm)) hcyc
  have hface : (M.mergeEdge h).vertex y = (M.mergeEdge h).face x := by
    change (M.mergeEdge h).face ((M.mergeEdge h).edge ((M.mergeEdge h).edge x)) = _
    rw [edge_edge]
  change source ((M.mergeEdge h).face x).val = target x.val
  rw [hface] at hs
  exact hs.symm.trans (he x.val)

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WalkCancel.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

lemma free_of_opposite {a b : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hab : P.index b = T.opposite (P.index a)) : T.free (T.kind (P.index b)) = true := by
  rw [hab,T.opposite_kind]; exact ha

lemma reverse_label {a b : P.Dart} (hab : P.index b = T.opposite (P.index a)) :
    T.label (P.index a) = T.rev (T.label (P.index b)) := by
  rw [hab,T.opposite_label,T.rev_rev]

def deletedBigon {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (h₂ : P.pairing.face (P.pairing.face a) = a) : WalkPicture.{u} T := by
  let h : P.pairing.Bigon a (P.pairing.face a) :=
    ⟨(P.nonmonogon ha).symm,rfl,h₂⟩
  exact {
    Dart := {x : P.Dart // OffPair a (P.pairing.face a) x}
    pairing := h.remove
    index := P.index ∘ Subtype.val
    closed := h.remove_closed P.closed
    kind := h.remove_kind P.kind
    paired := (h.remove_respects P.respects (P.reverse_label (P.bigon_opposite ha h₂))).2
    genusZero := h.remove_genusZero P.genusZero }

lemma deletedBigon_retains {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (h₂ : P.pairing.face (P.pairing.face a) = a) :
    Nonempty (P.Retains (P.deletedBigon ha h₂)) := by
  refine ⟨⟨Subtype.val,Subtype.val_injective,fun _ => rfl,fun _ _ => rfl,?_⟩⟩
  intro x hx
  have hxa : x ≠ a := by intro he; rw [he,ha] at hx; cases hx
  have hxb : x ≠ P.pairing.face a := by intro he; rw [he,P.free_face ha] at hx; cases hx
  exact ⟨⟨x,hxa,hxb⟩,rfl⟩

lemma deletedBigon_chain {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (h₂ : P.pairing.face (P.pairing.face a) = a) : (P.deletedBigon ha h₂).chain = P.chain := by
  change (∑ x : {x : P.Dart // OffPair a (P.pairing.face a) x}, T.weight (P.index x.val)) =
    ∑ x : P.Dart, T.weight (P.index x)
  apply sum_offPair (P.nonmonogon ha).symm (T.weight ∘ P.index)
  change T.weight (P.index a) + T.weight (P.index (P.pairing.face a)) = 0
  rw [P.bigon_opposite ha h₂]
  exact T.opposite_weight _ ha

lemma mergeSide {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a))
    (hf : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) :
    P.pairing.MergeSide a (P.pairing.edge a) :=
  ⟨rfl,hf,P.nonmonogon ha,P.nonmonogon (P.free_of_opposite ha hop)⟩

def cancelledSide {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a))
    (hf : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) : WalkPicture.{u} T := by
  let h := P.mergeSide ha hop hf
  exact {
    Dart := {x : P.Dart // OffPair a (P.pairing.edge a) x}
    pairing := P.pairing.mergeEdge h
    index := P.index ∘ Subtype.val
    closed := PictureMap.mergeEdge_closed_local h P.closed
      (by change T.front (P.index a) = T.back (P.index (P.pairing.edge a)); rw [hop,T.opposite_back])
      (by change T.front (P.index (P.pairing.edge a)) = T.back (P.index a); rw [hop,T.opposite_front])
    kind := PictureMap.mergeEdge_kind h P.kind
      (by change T.kind (P.index a) = T.kind (P.index (P.pairing.edge a)); rw [hop,T.opposite_kind])
    paired := (PictureMap.mergeEdge_respects h P.respects).2
    genusZero := P.pairing.mergeEdge_genusZero h P.genusZero }

lemma cancelledSide_retains {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a))
    (hf : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) :
    Nonempty (P.Retains (P.cancelledSide ha hop hf)) := by
  refine ⟨⟨Subtype.val,Subtype.val_injective,fun _ => rfl,?_,?_⟩⟩
  · intro x hx
    exact PictureMap.mergeEdge_face_frozen (P.mergeSide ha hop hf) P.kind T.free ha
      (P.free_of_opposite ha hop) x hx
  · intro x hx
    have hxa : x ≠ a := by intro he; rw [he,ha] at hx; cases hx
    have hxb : x ≠ P.pairing.edge a := by
      intro he; rw [he,P.free_of_opposite ha hop] at hx; cases hx
    exact ⟨⟨x,hxa,hxb⟩,rfl⟩

lemma cancelledSide_chain {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a))
    (hf : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) :
    (P.cancelledSide ha hop hf).chain = P.chain := by
  change (∑ x : {x : P.Dart // OffPair a (P.pairing.edge a) x}, T.weight (P.index x.val)) =
    ∑ x : P.Dart, T.weight (P.index x)
  apply sum_offPair (P.pairing.edge_ne a).symm (T.weight ∘ P.index)
  change T.weight (P.index a) + T.weight (P.index (P.pairing.edge a)) = 0
  rw [hop]
  exact T.opposite_weight _ ha

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/FrozenPrevious.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.WalkPicture
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

lemma free_previous {x : P.Dart} :
    T.free (T.kind (P.index (P.pairing.face⁻¹ x))) = T.free (T.kind (P.index x)) := by
  have h := congrArg T.free (P.kind (P.pairing.face⁻¹ x))
  simpa only [Function.comp_apply,Perm.inv_def,apply_symm_apply] using h.symm

lemma frozen_previous_index (B : FrozenTarget T) (hm : P.FrozenMapped B)
    {x : P.Dart} (hx : T.free (T.kind (P.index x)) = false) :
    P.index (P.pairing.face⁻¹ x) = B.next⁻¹ (P.index x) := by
  have hy : T.free (T.kind (P.index (P.pairing.face⁻¹ x))) = false := P.free_previous.trans hx
  have h := hm.commute ⟨P.pairing.face⁻¹ x,hy⟩
  change P.index (P.pairing.face (P.pairing.face⁻¹ x)) = B.next (P.index (P.pairing.face⁻¹ x)) at h
  apply B.next.injective
  simpa only [Perm.inv_def,apply_symm_apply] using h.symm

lemma faceClass_apply (x : P.Dart) : P.faceClass (P.pairing.face x) = P.faceClass x :=
  P.faceClass_eq.mpr (SameCycle.rfl.apply_left)
lemma faceClass_previous (x : P.Dart) : P.faceClass (P.pairing.face⁻¹ x) = P.faceClass x :=
  P.faceClass_eq.mpr (sameCycle_inv.mp (SameCycle.rfl.apply_left))

end HyperbolicObstruction.PictureSwitch.WalkPicture
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WeightedCoincidence.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace Coincidence

variable {V C E : Type*} [Fintype V] [DecidableEq C]

/-- Coincidence rank on an actual subset of field positions. -/
def rankOn (c : V → C) (s : Finset V) : ℕ := s.card - (s.image c).card

/-- A maximum-weight representative of each nonempty unsigned class. -/
def maxRepresentative (c : V → C) (w : V → ℕ) (v : V) : V :=
  Classical.choose (Finset.exists_max_image (Finset.univ.filter (fun x => c x = c v)) w
    (by exact ⟨v,by simp⟩))

lemma maxRepresentative_mem (c : V → C) (w : V → ℕ) (v : V) :
    c (maxRepresentative c w v) = c v := by
  have h := (Classical.choose_spec (Finset.exists_max_image
    (Finset.univ.filter (fun x => c x = c v)) w (by exact ⟨v,by simp⟩))).1
  exact (Finset.mem_filter.mp h).2

lemma le_maxRepresentative (c : V → C) (w : V → ℕ) (v : V) :
    w v ≤ w (maxRepresentative c w v) := by
  exact (Classical.choose_spec (Finset.exists_max_image
    (Finset.univ.filter (fun x => c x = c v)) w (by exact ⟨v,by simp⟩))).2 v (by simp)

lemma maxRepresentative_eq (c : V → C) (w : V → ℕ) {u v : V} (h : c u = c v) :
    maxRepresentative c w u = maxRepresentative c w v := by
  unfold maxRepresentative
  congr 2
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [h]

lemma maxRepresentative_idem (c : V → C) (w : V → ℕ) (v : V) :
    maxRepresentative c w (maxRepresentative c w v) = maxRepresentative c w v :=
  maxRepresentative_eq c w (maxRepresentative_mem c w v)

variable [DecidableEq V]

/-- The representative/nonrepresentative partition computes rank at every
level. A maximal position remains selected whenever any class member does. -/
lemma rank_level (c : V → C) (w : V → ℕ) (j : ℕ) :
    rankOn c (Finset.univ.filter (fun v => j < w v)) =
      (Finset.univ.filter (fun v => j < w v ∧ v ≠ maxRepresentative c w v)).card := by
  let s : Finset V := Finset.univ.filter (fun v => j < w v)
  let t := s.filter (fun v => v = maxRepresentative c w v)
  have ht : s.image c = t.image c := by
    ext a
    constructor
    · intro ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_image.mpr ⟨maxRepresentative c w v,?_,maxRepresentative_mem c w v⟩
      simp only [t,Finset.mem_filter,s,Finset.mem_univ,true_and]
      exact ⟨lt_of_lt_of_le (Finset.mem_filter.mp hv).2 (le_maxRepresentative c w v),
        (maxRepresentative_idem c w v).symm⟩
    · intro ha
      obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨v,(Finset.mem_filter.mp hv).1,hv'⟩
  have hi : Set.InjOn c t := by
    intro u hu v hv hc
    rw [(Finset.mem_filter.mp hu).2,(Finset.mem_filter.mp hv).2]
    exact maxRepresentative_eq c w hc
  have hh := Finset.card_filter_add_card_filter_not
    (s := s) (p := fun v => v = maxRepresentative c w v)
  change s.card - (s.image c).card = _
  rw [ht,Finset.card_image_of_injOn hi]
  have hfilter : s.filter (fun v => ¬v = maxRepresentative c w v) =
      Finset.univ.filter (fun v => j < w v ∧ v ≠ maxRepresentative c w v) := by
    ext v
    simp [s]
  change t.card + _ = s.card at hh
  rw [hfilter] at hh
  omega

omit [Fintype V] [DecidableEq V] in
lemma layer_cake (s : Finset V) (w : V → ℕ) (K : ℕ) (hK : ∀ v ∈ s, w v ≤ K) :
    ∑ j ∈ Finset.range K, (s.filter (fun v => j < w v)).card = ∑ v ∈ s, w v := by
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  have hf : (Finset.range K).filter (fun j => j < w v) = Finset.range (w v) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    have hh := hK v hv
    omega
  rw [← Finset.sum_filter,hf]
  simp

/-- Exact integer layer-cake identity. -/
theorem sum_rank_levels (c : V → C) (w : V → ℕ) (K : ℕ) (hK : ∀ v, w v ≤ K) :
    ∑ j ∈ Finset.range K, rankOn c (Finset.univ.filter (fun v => j < w v)) =
      ∑ v ∈ Finset.univ.filter (fun v => v ≠ maxRepresentative c w v), w v := by
  simp_rw [rank_level]
  have he (j : ℕ) : Finset.univ.filter (fun v => j < w v ∧ v ≠ maxRepresentative c w v) =
      (Finset.univ.filter (fun v => v ≠ maxRepresentative c w v)).filter (fun v => j < w v) := by
    ext v
    simp [and_comm]
  simp_rw [he]
  exact layer_cake _ w K (fun v _ => hK v)

/-- Each letter contact is charged to an endpoint other than the class maximum.
This uses actual side capacities, not a forest assumption on the contact graph. -/
def contactCharge (c : V → C) (w : V → ℕ) (l r : E → V) (e : E) : V :=
  if l e = maxRepresentative c w (l e) then r e else l e

lemma contactCharge_endpoint (c : V → C) (w : V → ℕ) (l r : E → V) (e : E) :
    contactCharge c w l r e = l e ∨ contactCharge c w l r e = r e := by
  unfold contactCharge
  split_ifs <;> simp

lemma contactCharge_not_max (c : V → C) (w : V → ℕ) (l r : E → V)
    (hneq : ∀ e, l e ≠ r e) (hc : ∀ e, c (l e) = c (r e)) (e : E) :
    contactCharge c w l r e ≠ maxRepresentative c w (contactCharge c w l r e) := by
  unfold contactCharge
  split_ifs with h
  · intro h'
    apply hneq e
    exact h.trans ((maxRepresentative_eq c w (hc e)).trans h'.symm)
  · exact h

variable [Fintype E]

/-- The contact bound, valid for arbitrary cycles, multiple edges and repeats
of cell copies. Normality is precisely the inequality of the two field indices. -/
theorem contacts_le_weighted_rank (c : V → C) (w : V → ℕ) (l r : E → V)
    (hneq : ∀ e, l e ≠ r e) (hc : ∀ e, c (l e) = c (r e))
    (hcap : ∀ v, (Finset.univ.filter (fun e => l e = v ∨ r e = v)).card ≤ w v)
    (K : ℕ) (hK : ∀ v, w v ≤ K) :
    Fintype.card E ≤ ∑ j ∈ Finset.range K,
      rankOn c (Finset.univ.filter (fun v => j < w v)) := by
  rw [sum_rank_levels c w K hK]
  let f := contactCharge c w l r
  let s := Finset.univ.filter (fun v => v ≠ maxRepresentative c w v)
  have hf (e : E) : f e ∈ s := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact contactCharge_not_max c w l r hneq hc e
  have hcard : Fintype.card E = ∑ v ∈ s, (Finset.univ.filter (fun e => f e = v)).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [hf]
  rw [hcard]
  apply Finset.sum_le_sum
  intro v hv
  apply le_trans (Finset.card_le_card ?_) (hcap v)
  intro e he
  have hh := (Finset.mem_filter.mp he).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(contactCharge_endpoint c w l r e).imp
    (fun h => h.symm.trans hh) (fun h => h.symm.trans hh)⟩

end Coincidence
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RestrictOccurrence.lean
section

namespace OAI

noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace IncidenceTemplate.Occurrences.Shape

variable {s u q v : ℕ} (T : Shape s u q)

/-- Integer weights on the occurrences, with fan slots retained at every level. -/
structure Weights where
  top : Fin s → ℕ
  fan : Fin u → ℕ
  square : Fin q → ℕ
  six : Fin v → ℕ
  slot : ∀ a i, top a ≤ fan (T.2.1 a i).val

namespace Weights
variable {T}
variable (W : T.Weights (v := v))
local instance : DecidableEq (T.Pos v) := Classical.typeDecidableEq _

def position : T.Pos v → ℕ
  | .inl a => W.top a
  | .inr (.inl ⟨b,_⟩) => W.fan b
  | .inr (.inr (.inl ⟨e,_⟩)) => W.square e
  | .inr (.inr (.inr (e,_))) => W.six e

abbrev TopAt (j : ℕ) := {a : Fin s // j < W.top a}
abbrev FanAt (j : ℕ) := {b : Fin u // j < W.fan b}
abbrev SquareAt (j : ℕ) := {e : Fin q // j < W.square e}
abbrev SixAt (j : ℕ) := {e : Fin v // j < W.six e}

abbrev topEnum (j : ℕ) := Fintype.equivFin (W.TopAt j)
abbrev fanEnum (j : ℕ) := Fintype.equivFin (W.FanAt j)
abbrev squareEnum (j : ℕ) := Fintype.equivFin (W.SquareAt j)
abbrev sixEnum (j : ℕ) := Fintype.equivFin (W.SixAt j)

abbrev topIndex (j : ℕ) (a : Fin (Fintype.card (W.TopAt j))) : Fin s := ((W.topEnum j).symm a).val
abbrev fanIndex (j : ℕ) (b : Fin (Fintype.card (W.FanAt j))) : Fin u := ((W.fanEnum j).symm b).val
abbrev squareIndex (j : ℕ) (e : Fin (Fintype.card (W.SquareAt j))) : Fin q := ((W.squareEnum j).symm e).val
abbrev sixIndex (j : ℕ) (e : Fin (Fintype.card (W.SixAt j))) : Fin v := ((W.sixEnum j).symm e).val

/-- The literal collection at level j; a retained top keeps every fan slot. -/
def atLevel (j : ℕ) : Shape (Fintype.card (W.TopAt j)) (Fintype.card (W.FanAt j))
    (Fintype.card (W.SquareAt j)) :=
  ⟨fun b => T.1 (W.fanIndex j b),
    (fun a i => ⟨W.fanEnum j ⟨(T.2.1 (W.topIndex j a) i).val,
      lt_of_lt_of_le ((W.topEnum j).symm a).property (W.slot _ i)⟩, by
        simp only [fanIndex,Equiv.symm_apply_apply]
        exact (T.2.1 (W.topIndex j a) i).property⟩),
    fun e => T.2.2 (W.squareIndex j e)⟩

/-- Positions and trials embed in the unchanged original arrays. -/
def embedPosition (j : ℕ) : (W.atLevel j).Pos (Fintype.card (W.SixAt j)) → T.Pos v
  | .inl a => .inl (W.topIndex j a)
  | .inr (.inl ⟨b,f⟩) => .inr (.inl ⟨W.fanIndex j b,f⟩)
  | .inr (.inr (.inl ⟨e,f⟩)) => .inr (.inr (.inl ⟨W.squareIndex j e,f⟩))
  | .inr (.inr (.inr (e,i))) => .inr (.inr (.inr (W.sixIndex j e,i)))

def embedTrial (j : ℕ) : Trial (Fintype.card (W.TopAt j)) (Fintype.card (W.FanAt j))
    (Fintype.card (W.SquareAt j)) (Fintype.card (W.SixAt j)) → Trial s u q v
  | .inl a => .inl (W.topIndex j a)
  | .inr (.inl b) => .inr (.inl (W.fanIndex j b))
  | .inr (.inr (.inl e)) => .inr (.inr (.inl (W.squareIndex j e)))
  | .inr (.inr (.inr e)) => .inr (.inr (.inr (W.sixIndex j e)))

lemma embedPosition_injective (j : ℕ) : Function.Injective (W.embedPosition j) := by
  intro x y h
  rcases x with a | (⟨b,f⟩ | (⟨e,f⟩ | ⟨e,i⟩)) <;>
    rcases y with a' | (⟨b',f'⟩ | (⟨e',f'⟩ | ⟨e',i'⟩)) <;>
    simp only [embedPosition,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at h ⊢
  · exact (W.topEnum j).symm.injective (Subtype.ext h)
  · have hb : b = b' := (W.fanEnum j).symm.injective (Subtype.ext (congrArg Sigma.fst h))
    subst b'
    cases h
    rfl
  · have he : e = e' := (W.squareEnum j).symm.injective (Subtype.ext (congrArg Sigma.fst h))
    subst e'
    cases h
    rfl
  · obtain ⟨he,hi⟩ := Prod.mk.inj h
    exact Prod.ext ((W.sixEnum j).symm.injective (Subtype.ext he)) hi

lemma embedTrial_injective (j : ℕ) : Function.Injective (W.embedTrial j) := by
  intro x y h
  rcases x with a | (b | (e | e)) <;>
    rcases y with a' | (b' | (e' | e')) <;>
    simp only [embedTrial,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at h ⊢
  · exact (W.topEnum j).symm.injective (Subtype.ext h)
  · exact (W.fanEnum j).symm.injective (Subtype.ext h)
  · exact (W.squareEnum j).symm.injective (Subtype.ext h)
  · exact (W.sixEnum j).symm.injective (Subtype.ext h)

lemma image_embedPosition (j : ℕ) : Finset.univ.image (W.embedPosition j) =
    Finset.univ.filter (fun p => j < W.position p) := by
  ext p
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter]
  constructor
  · rintro ⟨x,rfl⟩
    rcases x with a | (⟨b,f⟩ | (⟨e,f⟩ | ⟨e,i⟩))
    · exact ((W.topEnum j).symm a).property
    · exact ((W.fanEnum j).symm b).property
    · exact ((W.squareEnum j).symm e).property
    · exact ((W.sixEnum j).symm e).property
  · intro hp
    rcases p with a | (⟨b,f⟩ | (⟨e,f⟩ | ⟨e,i⟩))
    · exact ⟨.inl (W.topEnum j ⟨a,hp⟩),by simp only [embedPosition,topIndex,Equiv.symm_apply_apply]⟩
    · refine ⟨.inr (.inl ⟨W.fanEnum j ⟨b,hp⟩,⟨f.val,?_⟩⟩),?_⟩
      · simpa only [atLevel,fanIndex,Equiv.symm_apply_apply] using f.property
      · simp only [embedPosition,Sum.inr.injEq,Sum.inl.injEq]
        refine Sigma.ext ?_ ?_
        · exact congrArg Subtype.val ((W.fanEnum j).symm_apply_apply ⟨b,hp⟩)
        · refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
          · intro x; simp only [fanIndex,Equiv.symm_apply_apply]
          · rfl
    · refine ⟨.inr (.inr (.inl ⟨W.squareEnum j ⟨e,hp⟩,⟨f.val,?_⟩⟩)),?_⟩
      · simpa only [atLevel,squareIndex,Equiv.symm_apply_apply] using f.property
      · simp only [embedPosition,Sum.inr.injEq,Sum.inl.injEq]
        refine Sigma.ext ?_ ?_
        · exact congrArg Subtype.val ((W.squareEnum j).symm_apply_apply ⟨e,hp⟩)
        · refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
          · intro x; simp only [squareIndex,Equiv.symm_apply_apply]
          · rfl
    · exact ⟨.inr (.inr (.inr (W.sixEnum j ⟨e,hp⟩,i))),by simp only [embedPosition,sixIndex,Equiv.symm_apply_apply]⟩

lemma coreCoord_embed (j : ℕ) (a : Fin (Fintype.card (W.TopAt j))) (e : Edge) :
    W.embedPosition j ((W.atLevel j).coreCoord (v := Fintype.card (W.SixAt j)) a e) =
      T.coreCoord (v := v) (W.topIndex j a) e := by
  simp only [coreCoord]
  split_ifs <;> simp [embedPosition,atLevel,fanIndex]
  refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
  · intro f; simp only [Equiv.symm_apply_apply]
  · rfl

lemma row_embed {A : Type*} (j : ℕ) (σ : T.Pos v → A)
    (r : Trial (Fintype.card (W.TopAt j)) (Fintype.card (W.FanAt j))
    (Fintype.card (W.SquareAt j)) (Fintype.card (W.SixAt j))) :
    (W.atLevel j).row (σ ∘ W.embedPosition j) r = T.row σ (W.embedTrial j r) := by
  rcases r with a | (b | (e | e))
  · simp only [row,embedTrial]
    apply congrArg Sum.inl
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    funext f
    rcases f with ⟨f,hf⟩
    rcases f with e | x
    · simp only [Function.comp_apply,topCoord,coreCoord_embed]
    · simp [rowSupport] at hf
  · rfl
  · rfl
  · rfl

lemma rank_embed {n : ℕ} (j : ℕ) (σ : T.Pos v → SymmetricAlphabet n) :
    Coincidence.unsignedRank (σ ∘ W.embedPosition j) =
      Coincidence.rankOn (fun p => (σ p).1) (Finset.univ.filter (fun p => j < W.position p)) := by
  rw [← image_embedPosition]
  simp only [Coincidence.unsignedRank,Coincidence.rankOn,Coincidence.unsignedValues,
    Finset.card_image_of_injective _ (W.embedPosition_injective j),Finset.card_univ,
    Finset.image_image,Function.comp_def]

/-- Any good bounded-rank table supplies the full weighted-level estimates on
actual field positions; the restricted collection is reindexed rather than
assumed to satisfy a new condition. -/
theorem rank_level_bound {M n : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w) (hs : s ≤ M) (hu : u ≤ M) (hq : q ≤ M) (hv : v ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ) (j : ℕ) :
    (Coincidence.rankOn (fun p => (σ p).1) (Finset.univ.filter (fun p => j < W.position p)) : ℝ) ≤
      ((3-β)-7*(2-α)) * Fintype.card (W.TopAt j) + (2-α) * Fintype.card (W.FanAt j) +
        (2-δ) * Fintype.card (W.SquareAt j) + (3-δ) * Fintype.card (W.SixAt j) := by
  have hh := h.rank_bound (v := Fintype.card (W.SixAt j)) (W.atLevel j)
    ((Fintype.card_subtype_le _).trans (by simpa using hs))
    ((Fintype.card_subtype_le _).trans (by simpa using hu))
    ((Fintype.card_subtype_le _).trans (by simpa using hq))
    ((Fintype.card_subtype_le _).trans (by simpa using hv))
  rw [← W.rank_embed j σ]
  apply hh
  · intro a b hab
    simp only [W.row_embed] at hab
    exact W.embedTrial_injective j (hi hab)
  · intro r
    rw [W.row_embed]
    exact hp _

end Weights
end IncidenceTemplate.Occurrences.Shape
end HyperbolicObstruction
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WeightedRank.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace IncidenceTemplate.Occurrences.Shape.Weights

variable {s u q v : ℕ} {T : Shape s u q} (W : T.Weights (v := v))
local instance : DecidableEq (T.Pos v) := Classical.typeDecidableEq _

lemma positions_le {K : ℕ} (ht : ∀ a, W.top a ≤ K) (hf : ∀ b, W.fan b ≤ K)
    (hq : ∀ e, W.square e ≤ K) (hd : ∀ e, W.six e ≤ K) (p : T.Pos v) : W.position p ≤ K := by
  rcases p with a | (⟨b,f⟩ | (⟨e,f⟩ | ⟨e,i⟩))
  · exact ht a
  · exact hf b
  · exact hq e
  · exact hd e

lemma layer_card {I : Type*} [Fintype I] (r : I → ℕ) (K : ℕ) (h : ∀ i, r i ≤ K) :
    (∑ j ∈ Finset.range K, (Fintype.card {i : I // j < r i} : ℝ)) = ∑ i, (r i : ℝ) := by
  classical
  have hh := Coincidence.layer_cake Finset.univ r K (fun i _ => h i)
  exact_mod_cast (by simpa only [Fintype.card_subtype] using hh :
    (∑ j ∈ Finset.range K, Fintype.card {i : I // j < r i}) = ∑ i, r i)

/-- Source weighted-coincidence for literal field positions and the SAME good
arrays that were selected with all conditional tests. -/
theorem weighted_rank_bound {M n K : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w) (hs : s ≤ M) (hu : u ≤ M) (hq : q ≤ M) (hv : v ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ)
    (htK : ∀ a, W.top a ≤ K) (hfK : ∀ b, W.fan b ≤ K)
    (hqK : ∀ e, W.square e ≤ K) (hdK : ∀ e, W.six e ≤ K) :
    ((∑ j ∈ Finset.range K, Coincidence.rankOn (fun p => (σ p).1)
      (Finset.univ.filter (fun p => j < W.position p)) : ℕ) : ℝ) ≤
      ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) + (2-α) * (∑ b, (W.fan b : ℝ)) +
        (2-δ) * (∑ e, (W.square e : ℝ)) + (3-δ) * (∑ e, (W.six e : ℝ)) := by
  push_cast
  have hh := Finset.sum_le_sum (s := Finset.range K)
    (fun j _ => W.rank_level_bound h hs hu hq hv σ hi hp j)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  simpa only [TopAt,FanAt,SquareAt,SixAt,layer_card W.top K htK,layer_card W.fan K hfK,
    layer_card W.square K hqK,layer_card W.six K hdK] using hh

/-- Literal internal-letter-contact estimate. The hypotheses on contacts are
exactly the indexed-side normality and side multiplicity conditions supplied
by source normal form; arbitrary cycles of contacts are allowed. -/
theorem contact_bound {M n K : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w) (hs : s ≤ M) (hu : u ≤ M) (hq : q ≤ M) (hv : v ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ)
    (htK : ∀ a, W.top a ≤ K) (hfK : ∀ b, W.fan b ≤ K)
    (hqK : ∀ e, W.square e ≤ K) (hdK : ∀ e, W.six e ≤ K)
    {E : Type*} [Fintype E] [DecidableEq E] (l r : E → T.Pos v)
    (hne : ∀ e, l e ≠ r e) (hc : ∀ e, (σ (l e)).1 = (σ (r e)).1)
    (hcap : ∀ p, (Finset.univ.filter (fun e => l e = p ∨ r e = p)).card ≤ W.position p) :
    (Fintype.card E : ℝ) ≤ ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) +
      (2-α) * (∑ b, (W.fan b : ℝ)) + (2-δ) * (∑ e, (W.square e : ℝ)) +
      (3-δ) * (∑ e, (W.six e : ℝ)) := by
  have hh := Coincidence.contacts_le_weighted_rank (fun p => (σ p).1) W.position l r hne hc hcap K
    (W.positions_le htK hfK hqK hdK)
  exact (Nat.cast_le.mpr hh).trans (W.weighted_rank_bound h hs hu hq hv σ hi hp htK hfK hqK hdK)

end IncidenceTemplate.Occurrences.Shape.Weights
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/LocalWeightedRank.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.IncidenceTemplate.Occurrences.Shape.Weights
attribute [local instance] Classical.propDecidable
variable {s u q v : ℕ} {T : Shape s u q} (W : T.Weights (v := v))
local instance : DecidableEq (T.Pos v) := Classical.typeDecidableEq _

/-- Only the occurrence collections retained at each positive weight level
need be small; the complete alphabet's array is not bounded by the fragment.
This is the literal layer application of source diagram:weighted-rank. -/
theorem rank_level_bound_local {M n : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w) (j : ℕ)
    (hs : Fintype.card (W.TopAt j) ≤ M) (hu : Fintype.card (W.FanAt j) ≤ M)
    (hq : Fintype.card (W.SquareAt j) ≤ M) (hv : Fintype.card (W.SixAt j) ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ) :
    (Coincidence.rankOn (fun p => (σ p).1) (Finset.univ.filter (fun p => j < W.position p)) : ℝ) ≤
      ((3-β)-7*(2-α)) * Fintype.card (W.TopAt j) + (2-α) * Fintype.card (W.FanAt j) +
        (2-δ) * Fintype.card (W.SquareAt j) + (3-δ) * Fintype.card (W.SixAt j) := by
  rw [← W.rank_embed j σ]
  apply h.rank_bound (v := Fintype.card (W.SixAt j)) (W.atLevel j) hs hu hq hv
  · intro a b hab
    simp only [W.row_embed] at hab
    exact W.embedTrial_injective j (hi hab)
  · intro r
    rw [W.row_embed]
    exact hp _

theorem weighted_rank_bound_local {M n K : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w)
    (hs : ∀ j, Fintype.card (W.TopAt j) ≤ M) (hu : ∀ j, Fintype.card (W.FanAt j) ≤ M)
    (hq : ∀ j, Fintype.card (W.SquareAt j) ≤ M) (hv : ∀ j, Fintype.card (W.SixAt j) ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ)
    (htK : ∀ a, W.top a ≤ K) (hfK : ∀ b, W.fan b ≤ K)
    (hqK : ∀ e, W.square e ≤ K) (hdK : ∀ e, W.six e ≤ K) :
    ((∑ j ∈ Finset.range K, Coincidence.rankOn (fun p => (σ p).1)
      (Finset.univ.filter (fun p => j < W.position p)) : ℕ) : ℝ) ≤
      ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) + (2-α) * (∑ b, (W.fan b : ℝ)) +
        (2-δ) * (∑ e, (W.square e : ℝ)) + (3-δ) * (∑ e, (W.six e : ℝ)) := by
  push_cast
  have hh := Finset.sum_le_sum (s := Finset.range K)
    (fun j _ => W.rank_level_bound_local h j (hs j) (hu j) (hq j) (hv j) σ hi hp)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  simpa only [TopAt,FanAt,SquareAt,SixAt,layer_card W.top K htK,layer_card W.fan K hfK,
    layer_card W.square K hqK,layer_card W.six K hdK] using hh

theorem contact_bound_local {M n K : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w)
    (hs : ∀ j, Fintype.card (W.TopAt j) ≤ M) (hu : ∀ j, Fintype.card (W.FanAt j) ≤ M)
    (hq : ∀ j, Fintype.card (W.SquareAt j) ≤ M) (hv : ∀ j, Fintype.card (W.SixAt j) ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ)
    (htK : ∀ a, W.top a ≤ K) (hfK : ∀ b, W.fan b ≤ K)
    (hqK : ∀ e, W.square e ≤ K) (hdK : ∀ e, W.six e ≤ K)
    {E : Type*} [Fintype E] [DecidableEq E] (l r : E → T.Pos v)
    (hne : ∀ e, l e ≠ r e) (hc : ∀ e, (σ (l e)).1 = (σ (r e)).1)
    (hcap : ∀ p, (Finset.univ.filter (fun e => l e = p ∨ r e = p)).card ≤ W.position p) :
    (Fintype.card E : ℝ) ≤ ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) +
      (2-α) * (∑ b, (W.fan b : ℝ)) + (2-δ) * (∑ e, (W.square e : ℝ)) +
      (3-δ) * (∑ e, (W.six e : ℝ)) := by
  have hh := Coincidence.contacts_le_weighted_rank (fun p => (σ p).1) W.position l r hne hc hcap K
    (W.positions_le htK hfK hqK hdK)
  exact (Nat.cast_le.mpr hh).trans (W.weighted_rank_bound_local h hs hu hq hv σ hi hp htK hfK hqK hdK)
end HyperbolicObstruction.IncidenceTemplate.Occurrences.Shape.Weights
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Fragment.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction
namespace IncidenceTemplate.Occurrences.Shape

/-- Exact source defect constant. It depends on the fixed parameters, not on
alphabet size, the picture or fragment. -/
def defectConstant (α β δ : ℝ) : ℝ := min (β-7*α) (min (α/5) δ)

lemma defectConstant_pos {α β δ : ℝ} (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    0 < defectConstant α β δ := by
  exact lt_min (sub_pos.mpr hb) (lt_min (div_pos ha (by norm_num)) hd)

/-- Per-fan normal link data, all indexed sides, and elementary side counts of
an actual fragment. No filling or area inequality is a field of this structure. -/
structure FragmentData {s u q v : ℕ} (T : Shape s u q) (W : T.Weights (v := v)) where
  r : Fin u → ℕ
  slots : Fin u → ℕ
  links : (b : Fin u) → FanLink.FanData (r b) (slots b) s
  weight_eq : ∀ b, (links b).weight = W.fan b
  slots_eq : (∑ b, slots b) = 7 * ∑ a, W.top a
  turns_ge : 3 * (∑ a, W.top a) ≤ ∑ b, (links b).turns
  contacts : ℕ
  left : Fin contacts → T.Pos v
  right : Fin contacts → T.Pos v
  different : ∀ e, left e ≠ right e
  capacity : ∀ p, (Finset.univ.filter (fun e => left e = p ∨ right e = p)).card ≤ W.position p
  rawBoundary : ℕ
  radialBoundary : ℕ
  raw_sides : rawBoundary + 2*contacts = (∑ b, (links b).triangles) +
    (∑ b, (links b).payments) + 4*(∑ e, W.square e) + 6*(∑ e, W.six e)
  radial_sides : (∑ b, (links b).boundary) ≤ radialBoundary

namespace FragmentData
variable {s u q v : ℕ} {T : Shape s u q} {W : T.Weights (v := v)} (F : FragmentData T W)

def tops (_F : FragmentData T W) : ℕ := ∑ a, W.top a
def triangles : ℕ := ∑ b, (F.links b).triangles
def squares (_F : FragmentData T W) : ℕ := ∑ e, W.square e
def hexagons (_F : FragmentData T W) : ℕ := ∑ e, W.six e
def fanWeight (_F : FragmentData T W) : ℕ := ∑ b, W.fan b
def payments : ℕ := ∑ b, (F.links b).payments
def partialCount : ℕ := ∑ b, (F.links b).partialCount
def area : ℕ := F.tops + F.triangles + F.squares + F.hexagons
def boundary : ℕ := F.rawBoundary + F.radialBoundary

def defect (α β δ : ℝ) : ℝ := (β-7*α)*F.tops + α*F.fanWeight + δ*(F.squares+F.hexagons)

lemma nominal_apex :
    3*(F.tops:ℝ) + 2*((F.fanWeight:ℝ)-7*F.tops) ≤
      ((F.triangles:ℝ)+F.payments)/2 + 2*F.partialCount := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun b _ => (F.links b).apex_bound)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,
    F.weight_eq] at hh
  have hs : (∑ b, (F.slots b:ℝ)) = 7*(F.tops:ℝ) := by
    exact_mod_cast F.slots_eq
  have ht : 3*(F.tops:ℝ) ≤ ∑ b, ((F.links b).turns:ℝ) := by
    exact_mod_cast F.turns_ge
  simp only [hs] at hh
  have hh' : (∑ b, ((F.links b).turns:ℝ)) + 2*((F.fanWeight:ℝ)-7*F.tops) ≤
    ((F.triangles:ℝ)+F.payments)/2+2*F.partialCount := by
    simpa only [fanWeight,triangles,payments,partialCount,Nat.cast_sum] using hh
  linarith

lemma triangles_le : F.triangles ≤ 5*F.fanWeight := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ => (F.links b).triangles_le)
  simpa only [triangles,fanWeight,F.weight_eq,← Finset.mul_sum] using h

lemma partial_le : 2*F.partialCount ≤ F.radialBoundary := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ => (F.links b).partial_le_boundary)
  have h' : 2*F.partialCount ≤ ∑ b, (F.links b).boundary := by
    simpa only [partialCount,← Finset.mul_sum] using h
  exact h'.trans F.radial_sides

lemma defect_ge {α β δ : ℝ} (ha : 0 ≤ α) :
    defectConstant α β δ * F.area ≤ F.defect α β δ := by
  have h1 : defectConstant α β δ ≤ β-7*α := min_le_left _ _
  have h2 : defectConstant α β δ ≤ α/5 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : defectConstant α β δ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have ht := F.triangles_le
  have ht' : (F.triangles:ℝ) ≤ 5*F.fanWeight := by exact_mod_cast ht
  have hq : α/5*(F.triangles:ℝ) ≤ α*F.fanWeight := by nlinarith
  have ht1 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg F.tops)
  have ht2 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg F.triangles)
  have ht3 := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ F.squares+F.hexagons by positivity)
  dsimp [defect,area]
  push_cast
  dsimp [tops,triangles,squares,hexagons,fanWeight] at *
  push_cast at *
  nlinarith

/-- Full source fragment inequality, derived from the produced rank event on
the actual same arrays and the normal links/indexed side data above. -/
theorem bound {M n K : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (ha : 0 ≤ α) (h : GoodUpTo M α β δ w)
    (hs : s ≤ M) (hu : u ≤ M) (hq : q ≤ M) (hv : v ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ)
    (htK : ∀ a, W.top a ≤ K) (hfK : ∀ b, W.fan b ≤ K)
    (hqK : ∀ e, W.square e ≤ K) (hdK : ∀ e, W.six e ≤ K)
    (hc : ∀ e, (σ (F.left e)).1 = (σ (F.right e)).1) :
    defectConstant α β δ * F.area ≤ F.boundary := by
  have hcontact := W.contact_bound h hs hu hq hv σ hi hp htK hfK hqK hdK
    F.left F.right F.different hc (fun p => by
      convert F.capacity p using 1
      congr 1
      exact Finset.filter_congr_decidable _ _ _)
  simp only [Fintype.card_fin] at hcontact
  have hcontact' : (F.contacts:ℝ) ≤ ((3-β)-7*(2-α))*F.tops + (2-α)*F.fanWeight +
    (2-δ)*F.squares+(3-δ)*F.hexagons := by
    simpa only [tops,fanWeight,squares,hexagons,Nat.cast_sum] using hcontact
  have hapex := F.nominal_apex
  have hd := F.defect_ge (β := β) (δ := δ) ha
  have hj : 2*(F.partialCount:ℝ) ≤ F.radialBoundary := by exact_mod_cast F.partial_le
  have hr : (F.rawBoundary:ℝ)+2*F.contacts = (F.triangles:ℝ)+F.payments+
      4*F.squares+6*F.hexagons := by exact_mod_cast F.raw_sides
  have hb : (0:ℝ) ≤ F.rawBoundary := Nat.cast_nonneg _
  dsimp [defect] at hd
  simp only [boundary,Nat.cast_add]
  nlinarith

theorem area_le {κ C : ℝ} (hk : 0 < κ) (hC : C = 1/κ)
    (h : κ * F.area ≤ F.boundary) : (F.area:ℝ) ≤ C*F.boundary := by
  rw [hC,one_div,← div_eq_inv_mul]
  exact (le_div_iff₀ hk).mpr (by simpa [mul_comm] using h)

end FragmentData
end IncidenceTemplate.Occurrences.Shape
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

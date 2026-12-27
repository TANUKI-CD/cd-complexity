-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.PathHomotopyTopology
import OAI.Geometry.HyperbolicGroups.PictureFillingAlgebra
import OAI.Geometry.HyperbolicGroups.BoundaryRotation
import OAI.Geometry.HyperbolicGroups.RelativeFaceSide
import OAI.Geometry.HyperbolicGroups.IndexedPictureBasic
import OAI.Geometry.HyperbolicGroups.WalkTopTurns
import OAI.Geometry.HyperbolicGroups.ActualRawCount

-- OAI/Geometry/HyperbolicGroups/WordPictureArea.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)}

lemma cycles_positive {D : Type*} [DecidableEq D] [Fintype D] (p : Perm D) (a : D) :
    1 ≤ cycles p := by
  rw [cycles_eq_card_classes]
  let : Nonempty (Quotient (SameCycle.setoid p)) := ⟨Quotient.mk _ a⟩
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')

/-- The distinguished outside is not paid for: a nonempty literal boundary
has a filling costing at most the number of INTERIOR face cycles. -/
theorem filling_interior {w : Word A} (P : WordPicture R w) (ho : P.outside ≠ []) :
    ∃ n, Homotopy R w [] n ∧ n ≤ Fintype.card P.Dart / 2 ∧
      (n : ℤ) + 1 ≤ cycles P.pairing.face := by
  by_cases hc : ∀ x ∈ P.outside, P.pairing.edge x ∈ P.outside
  · refine ⟨0,P.isolated_outside_filling hc,Nat.zero_le _,?_⟩
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ho
    exact cycles_positive P.pairing.face a
  push Not at hc
  obtain ⟨a,hao,hai⟩ := hc
  obtain ⟨ol,orr,ho⟩ := List.mem_iff_append.mp hao
  let Q := P.rotate ol.length
  have hqo : Q.outside = a::(orr++ol) := by
    change P.outside.rotate ol.length = _
    rw [ho,List.rotate_append_length_eq,List.cons_append]
  have hqi : Q.pairing.edge a ∉ Q.outside := by
    change P.pairing.edge a ∉ P.outside.rotate ol.length
    simpa only [List.mem_rotate] using hai
  have hne : ¬ Q.pairing.face.SameCycle a (Q.pairing.edge a) := by
    intro hh
    have haQ : a ∈ Q.outside := hqo.symm ▸ List.mem_cons_self
    exact hqi (Q.boundary.mem_of_sameCycle haQ hh)
  obtain ⟨xs,hs,hm,hrel⟩ := Q.interior (Q.pairing.edge a) hqi
  obtain ⟨il,irr,hi⟩ := List.mem_iff_append.mp hm
  have hin : IsBoundary Q.pairing.face (Q.pairing.edge a::(irr++il)) := by
    simpa only [List.cons_append] using (hi ▸ hs).rotate_append
  have hface : Homotopy R ((Q.pairing.edge a::(irr++il)).map Q.label) [] 1 := by
    have hh := hrel.filling
    rw [hi,List.map_append] at hh
    simpa only [List.map_append,List.map_cons,List.cons_append] using hh.rotate_null
  let S := Q.peelAt hqo hin hne
  have hrem : ∃ n, Homotopy R (((irr++il) ++ (show List Q.Dart from orr++ol)).map Q.label) [] n ∧
      n ≤ Fintype.card S.Dart / 2 ∧ (n : ℤ) + 2 ≤ cycles P.pairing.face := by
    by_cases hz : S.outside = []
    · have hempty : (irr++il) ++ (show List Q.Dart from orr++ol) = [] := by
        have he := congrArg (List.map Subtype.val) hz
        simpa only [S,WordPicture.peelAt,List.map_attachWith,List.map_nil,List.attach_map_subtype_val] using he
      refine ⟨0,?_,Nat.zero_le _,?_⟩
      · rw [hempty,List.map_nil]; exact Homotopy.refl []
      · have hp := cycles_positive (Q.pairing.face * swap (show Q.Dart from a) (Q.pairing.edge a)) a
        have hm := cycles_merge_right Q.pairing.face hne
        change 0 + 2 ≤ cycles Q.pairing.face
        calc
          (0 : ℤ) + 2 = 1 + 1 := rfl
          _ ≤ cycles (Q.pairing.face * swap (show Q.Dart from a) (Q.pairing.edge a)) + 1 := by simpa only [add_comm] using add_le_add_right hp 1
          _ = cycles Q.pairing.face := hm
    · obtain ⟨n,hn,he,hf⟩ := filling_interior (w := _) S hz
      refine ⟨n,hn,he,?_⟩
      have hF := Q.pairing.eraseEdge_faces_le a hne
      change cycles S.pairing.face + 1 ≤ cycles P.pairing.face at hF
      omega
  obtain ⟨n,hn,he,hf⟩ := hrem
  refine ⟨1+n,?_,?_,?_⟩
  · have hword : w.rotate ol.length = Q.label a :: (orr ++ ol).map Q.label :=
      Q.word.symm.trans (congrArg (List.map Q.label) hqo)
    have hh : Homotopy R (w.rotate ol.length) [] (1+n) := by
      rw [hword]
      have hn' : Homotopy R ((irr++il).map Q.label ++ (orr++ol).map Q.label) [] n := by
        exact (List.map_append (f := Q.label) (l₁ := irr ++ il) (l₂ := orr ++ ol)) ▸ hn
      exact Homotopy.peel (Q.paired a) hface hn'
    apply Homotopy.unrotate_null ol.length _ hh
    have hl : P.outside.length = w.length := by simpa using congrArg List.length P.word
    simp only [ho,List.length_append,List.length_cons] at hl
    omega
  · have hD := card_offPair (Q.pairing.edge_ne a).symm
    simp only [← Nat.card_eq_fintype_card] at hD he ⊢
    change Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} + 2 =
      Nat.card P.Dart at hD
    change n ≤ Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} / 2 at he
    omega
  · omega
termination_by Fintype.card P.Dart
decreasing_by
  have hD := card_offPair (Q.pairing.edge_ne a).symm
  simp only [← Nat.card_eq_fintype_card] at hD ⊢
  change Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} < Nat.card P.Dart
  change Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} + 2 =
    Nat.card P.Dart at hD
  omega

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/NormalDiskArea.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm WordPictures
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Only locally PROVED fillings are admitted to this auxiliary relator set.
It is used for derivation substitution, not to alter either presentation. -/
def BoundedConeRelator : Set (List (Dart n w)) :=
  {r | ∃ k ≤ 30, Homotopy (SimpleWordRelator n w d) (r.flatMap (collapse n w)) [] k}

variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Dart n w)
  (closed : ∀ i, start n w (word (finRotate ell i)) = start n w (rev n w (word i)))
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (exteriorWalkTarget n w d ell hell word closed c hc f))
variable (hm : P.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f))
  (hs : P.Simple) (hb : P.NoBigon)
variable (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
  (hw : xs.map ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index) =
    List.ofFn word)
  (ht : ∀ x, (walkTarget n w d c hc f).isExterior ell hell word closed (P.index x) ↔ x ∈ xs)

/-- A normalized actual cone disk defines a word picture whose every interior
face has a proved cost30 replacement. The protected exterior is EXCLUDED. -/
def normalWordPicture : WordPicture (BoundedConeRelator n w d) (List.ofFn word) where
  Dart := P.Dart
  pairing := P.pairing
  genusZero := P.genusZero
  label := (exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index
  paired := P.paired
  outside := xs
  boundary := hx
  word := hw
  interior := by
    intro x hxo
    cases hi : P.index x with
    | inl s =>
      cases s with
      | inl s =>
        obtain ⟨ys,hys,hym,hfill⟩ := exterior_top_filling n w d ell hell word closed c hc f P hs hb
          x s.1 s.2 hi
        exact ⟨ys,hys,hym,Or.inl hfill⟩
      | inr s =>
        obtain ⟨ys,hys,hym,hfill⟩ := exterior_frozen_filling n w d ell hell word closed c hc f P hm x s hi
        exact ⟨ys,hys,hym,Or.inl hfill⟩
    | inr s =>
      have he : (walkTarget n w d c hc f).isExterior ell hell word closed (P.index x) := by
        rw [hi]; trivial
      exact False.elim (hxo ((ht x).mp he))

include hm hs hb xs hx hw ht in
/-- The genuine normalized cone disk costs at most
THIRTY times its number of INTERIOR cells in the finite simple presentation.
No bound on the number of diagram cells is assumed or claimed here. -/
theorem normal_disk_area :
    ∃ a, Homotopy (SimpleWordRelator n w d) ((List.ofFn word).flatMap (collapse n w)) [] a ∧
      (a : ℤ) ≤ 30 * (cycles P.pairing.face - 1) := by
  let Q := normalWordPicture n w d ell hell word closed c hc f P hm hs hb xs hx hw ht
  have ho : Q.outside ≠ [] := by
    intro he
    have hh := hw
    change xs = [] at he
    rw [he,List.map_nil] at hh
    have hl := congrArg List.length hh
    simp only [List.length_nil,List.length_ofFn] at hl
    omega
  obtain ⟨k,hk,he,hF⟩ := Q.filling_interior ho
  obtain ⟨a,ha,hfill⟩ := hk.substitute (collapse n w) (fun e => collapse_rev n w e)
    (fun r hr => hr)
  refine ⟨a,hfill,?_⟩
  have hb' : (a : ℤ) ≤ 30 * (k : ℤ) := by exact_mod_cast ha
  change (k : ℤ) + 1 ≤ cycles P.pairing.face at hF
  omega

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/IndexedPictureExistence.lean
section

namespace OAI

/-! Literal nullword disks with chosen persistent cell identities. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*} {R : Set (Word E)} {w : Word E}

lemma outsideInvariant (P : WordPicture R w) (x : P.Dart) :
    P.pairing.face x ∈ P.outside ↔ x ∈ P.outside :=
  ⟨fun h => P.boundary.mem_of_sameCycle h SameCycle.rfl.apply_left,
    fun h => P.boundary.mem_of_sameCycle h SameCycle.rfl.apply_right⟩

abbrev InsideDart (P : WordPicture R w) := {x : P.Dart // x ∉ P.outside}
def insideFace (P : WordPicture R w) : Perm P.InsideDart :=
  P.pairing.face.subtypePerm (fun x => not_congr (P.outsideInvariant x))

variable {B : PolygonTarget.Boundary C (E × Bool) V} (P : WordPicture R w)

/-- Convert a coherent map on the genuine interior faces into a persistent
optional index on the entire diagram. -/
def Indexing.ofInterior (j : P.InsideDart → B.Side)
    (hj : IndexedFaceMap P.insideFace B.next j)
    (hl : ∀ x, P.label x.val = B.sideLabel (j x)) : Indexing B P where
  index x := if hx : x ∈ P.outside then none else some (j ⟨x,hx⟩)
  outside x := by by_cases hx : x ∈ P.outside <;> simp [hx]
  commute x := by
    by_cases hx : x ∈ P.outside
    · simp [hx,(P.outsideInvariant x).mpr hx]
    · have hf : P.pairing.face x ∉ P.outside := fun h => hx ((P.outsideInvariant x).mp h)
      simp only [dite_eq_right hx,dite_eq_right hf,Option.map_some]
      exact congrArg some (hj.commute ⟨x,hx⟩)
  injective := by
    intro x y hxy s hx hy
    by_cases hxo : x ∈ P.outside
    · simp [hxo] at hx
    by_cases hyo : y ∈ P.outside
    · simp [hyo] at hy
    simp only [dite_eq_right hxo,dite_eq_right hyo,Option.some.injEq] at hx hy
    exact congrArg Subtype.val (hj.injective (sameCycle_subtypePerm.mpr hxy) (hx.trans hy.symm))
  label x s hx := by
    by_cases hxo : x ∈ P.outside
    · simp [hxo] at hx
    simp only [dite_eq_right hxo,Option.some.injEq] at hx
    exact (hl ⟨x,hxo⟩).trans (congrArg B.sideLabel hx)

variable (B)
lemma indexing_exists (hrev : B.rev = invLetter)
    (P : WordPicture (Set.range B.attachingWord) w) : Nonempty (Indexing B P) := by
  let T := B.target (fun _ => (0 : ℤ)) (fun _ => false) (by intro l h; cases h)
  have hex : ∀ x : P.InsideDart, ∃ xs : List P.InsideDart, ∃ ys : List B.Side,
      IsBoundary P.insideFace xs ∧ x ∈ xs ∧ IsBoundary B.next ys ∧
        xs.map (P.label ∘ Subtype.val) = ys.map B.sideLabel := by
    intro x
    obtain ⟨xs,hs,hxm,hr⟩ := P.interior x.val x.property
    have hdis : ∀ a ∈ xs, a ∉ P.outside := by
      intro a ha hoa
      exact x.property (P.boundary.mem_of_sameCycle hoa (hs.sameCycle ha hxm))
    have hb : IsBoundary P.insideFace (xs.attachWith (fun a => a ∉ P.outside) hdis) :=
      hs.lift hdis P.insideFace (fun _ _ => rfl)
    have hm : x ∈ xs.attachWith (fun a => a ∉ P.outside) hdis :=
      (List.mem_attachWith hdis x).mpr hxm
    rcases hr with ⟨c,hc⟩ | ⟨c,hc⟩
    · refine ⟨_,B.positiveSides c,hb,hm,B.positiveSides_boundary c,?_⟩
      simpa only [Function.comp_def,List.attachWith_map_val,B.positiveSides_label] using hc.symm
    · refine ⟨_,(B.positiveSides c).reverse.map B.opposite,hb,hm,T.reverse_boundary (B.positiveSides_boundary c),?_⟩
      have hh := T.reverse_boundary_labels (xs := B.positiveSides c)
      change ((B.positiveSides c).reverse.map B.opposite).map B.sideLabel =
        ((B.positiveSides c).map (B.rev ∘ B.sideLabel)).reverse at hh
      rw [hh,hrev]
      have he : ((B.positiveSides c).map (invLetter ∘ B.sideLabel)).reverse =
          FreeGroup.invRev (B.attachingWord c) := by
        rw [← List.map_map,B.positiveSides_label]
        rfl
      rw [he,hc,FreeGroup.invRev_invRev]
      exact List.attachWith_map_val hdis
  obtain ⟨j,hj,hl⟩ := indexedFaceMap_exists P.insideFace B.next
    (P.label ∘ Subtype.val) B.sideLabel hex
  exact ⟨Indexing.ofInterior P j hj (fun x => (hl x).symm)⟩

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeSlots.lean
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

abbrev SelectedTopFace := {F : P.Face // select F = true ∧ ∃ a : Top n w, P.faceKind F = .inl (.inl a)}
noncomputable instance : Fintype (SelectedTopFace n w d ell hell word c hc f P select) := Fintype.ofFinite _

def faceOccurrence (F : SelectedTopFace n w d ell hell word c hc f P select) : Top n w := F.property.2.choose
lemma faceOccurrence_kind (F : SelectedTopFace n w d ell hell word c hc f P select) :
    P.faceKind F.val = .inl (.inl (faceOccurrence n w d ell hell word c hc f P select F)) := F.property.2.choose_spec

def topSlot (F : SelectedTopFace n w d ell hell word c hc f P select) (i : Fin 7) :
    Σ b : Fan n w, SelectedTop n w d ell hell word c hc f P select b :=
  ⟨slot n w (faceOccurrence n w d ell hell word c hc f P select F) i,
    F.val,F.property.1,faceOccurrence n w d ell hell word c hc f P select F,
    faceOccurrence_kind n w d ell hell word c hc f P select F,i,rfl⟩

lemma topSlot_injective : Function.Injective
    (fun p : SelectedTopFace n w d ell hell word c hc f P select × Fin 7 => topSlot n w d ell hell word c hc f P select p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun z : Σ b : Fan n w, SelectedTop n w d ell hell word c hc f P select b => z.2.val) h
  · exact congrArg (fun z : Σ b : Fan n w, SelectedTop n w d ell hell word c hc f P select b => z.1.val.1) h

lemma topSlot_surjective : Function.Surjective
    (fun p : SelectedTopFace n w d ell hell word c hc f P select × Fin 7 => topSlot n w d ell hell word c hc f P select p.1 p.2) := by
  rintro ⟨b,F⟩
  obtain ⟨a,ha,i,hi⟩ := F.property.2
  let H : SelectedTopFace n w d ell hell word c hc f P select := ⟨F.val,F.property.1,a,ha⟩
  have hocc : faceOccurrence n w d ell hell word c hc f P select H = a :=
    Sum.inl.inj (Sum.inl.inj ((faceOccurrence_kind n w d ell hell word c hc f P select H).symm.trans ha))
  have hslot : slot n w (faceOccurrence n w d ell hell word c hc f P select H) i = b := by rw [hocc,hi]
  refine ⟨(H,i),?_⟩
  apply Sigma.ext hslot
  apply (Subtype.heq_iff_coe_eq (fun z => by change (select z = true ∧ ∃ a, P.faceKind z = .inl (.inl a) ∧ ∃ j, slot n w a j = slot n w (faceOccurrence n w d ell hell word c hc f P select H) i) ↔ _; rw [hslot])).mpr
  rfl

/-- Each selected top polygon contributes all seven indexed fan slots,
including the fan slots its simple boundary omits. -/
theorem fragment_slots_eq :
    (∑ b : Fan n w, Fintype.card (SelectedTop n w d ell hell word c hc f P select b)) =
      7 * Fintype.card (SelectedTopFace n w d ell hell word c hc f P select) := by
  rw [← Fintype.card_sigma]
  have h := Fintype.card_congr (Equiv.ofBijective _
    ⟨topSlot_injective n w d ell hell word c hc f P select,topSlot_surjective n w d ell hell word c hc f P select⟩)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using h.symm

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeApexProducer.lean
section

namespace OAI

noncomputable section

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

abbrev SelectedOccurrence := {a : Top n w // ∃ F : P.Face, select F = true ∧ P.faceKind F = .inl (.inl a)}

noncomputable instance : Fintype (SelectedOccurrence n w d ell hell word c hc f P select) := Fintype.ofFinite _

variable (b : Fan n w)

def selectedOccurrence' (F : SelectedTop n w d ell hell word c hc f P select b) :
    SelectedOccurrence n w d ell hell word c hc f P select :=
  ⟨selectedOccurrence n w d ell hell word c hc f P select b F,F.val,F.property.1,
    selectedOccurrence_kind n w d ell hell word c hc f P select b F⟩

/-- The actual selected fragment of an actual normalized genus-zero mapped
picture supplies EVERY field of the local fan-link data. No apex bound,
no triangle-link normality and no contact separation is assumed. -/
def indexedFanData (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) :
    FanLink.IndexedFanData (ApexInstance n w d ell hell word c hc f P select b)
      (SelectedTop n w d ell hell word c hc f P select b) (SelectedOccurrence n w d ell hell word c hc f P select)
      (fun z => P.Link z.val) where
  next := fun z => P.linkNext z.val
  cyclic := fun z => P.link_cyclic z.val
  mark := fragmentMark n w d ell hell word c hc f P select b
  line := fun _ x => dartPart n w ((target n w d ell hell word c hc f).label (P.index x.val))
  occurrence := selectedOccurrence' n w d ell hell word c hc f P select b
  represented := fragment_represented n w d ell hell word c hc f P select b
  card_le := fragment_card n w d ell hell word c hc f P select b hrad
  no_fixed := fragment_no_fixed n w d ell hell word c hc f P select b hm hred
  bipartite := fragment_bipartite n w d ell hell word c hc f P select b hm
  no_backtrack := fragment_no_backtrack n w d ell hell word c hc f P select b hm hred
  no_same_side := by
    intro z x F G hx hy h
    exact fragment_no_same_side n w d ell hell word c hc f P select b hred z x F G hx hy (congrArg Subtype.val h)
  unique_turn := fragment_unique_turn n w d ell hell word c hc f P select b hs

def actualFanData (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) :
    FanLink.FanData (Fintype.card (ApexInstance n w d ell hell word c hc f P select b))
      (Fintype.card (SelectedTop n w d ell hell word c hc f P select b))
      (Fintype.card (SelectedOccurrence n w d ell hell word c hc f P select)) :=
  (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).toFin

/-- Source03's complete one-fan nominal apex inequality, now for the actual
link extraction, and for EVERY selection of source faces in the picture. -/
theorem actual_apex_bound (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) :
    let L := actualFanData n w d ell hell word c hc f P select b hs hm hred hrad
    (L.turns : ℝ) + 2 * ((L.weight : ℝ) - Fintype.card (SelectedTop n w d ell hell word c hc f P select b)) ≤
      ((L.triangles : ℝ) + L.payments) / 2 + 2 * L.partialCount := by
  exact (actualFanData n w d ell hell word c hc f P select b hs hm hred hrad).apex_bound

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeRadialBoundary.lean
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

def walkApex (x : P.Dart) := isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x)))
def walkSelected (x : P.Dart) := select (P.faceClass x)
def walkRadial (x : P.Dart) : Prop := isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = false

abbrev RadialBoundarySide := P.pairing.BoundarySide (fun x => walkSelected n w d ell hell word c hc f P select x = true)
  (walkRadial n w d ell hell word c hc f P)

lemma walk_apex_previous (x : P.Dart) :
    walkApex n w d ell hell word c hc f P (P.pairing.vertex⁻¹ x) = walkApex n w d ell hell word c hc f P x := by
  exact congrArg (isApex n w) (start_link_constant n w d ell hell word c hc f P
    (sameCycle_inv.mp (SameCycle.rfl.apply_left)))
lemma walk_apex_paired (x : P.Dart) (hx : walkApex n w d ell hell word c hc f P x = true) :
    walkApex n w d ell hell word c hc f P (P.pairing.edge x) = false := by
  change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)))) = false
  have he : (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) := P.paired x
  rw [he]
  exact radial n w _ hx
lemma walk_apex_radial (x : P.Dart) (hx : walkApex n w d ell hell word c hc f P x = true) :
    walkRadial n w d ell hell word c hc f P x := by
  change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true at hx
  change isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = false
  generalize hh : (target n w d ell hell word c hc f).label (P.index x) = l at *
  rcases l with ⟨e,o⟩
  cases e with
  | inl a => cases hx
  | inr e => rfl
lemma walk_radial_paired (x : P.Dart) :
    walkRadial n w d ell hell word c hc f P (P.pairing.edge x) ↔ walkRadial n w d ell hell word c hc f P x := by
  unfold walkRadial
  have he : (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) := P.paired x
  rw [he]
  rfl

lemma walk_transitions_le_boundary : Fintype.card
    (P.pairing.VertexTransition (walkApex n w d ell hell word c hc f P) (walkSelected n w d ell hell word c hc f P select)) ≤
    Fintype.card (RadialBoundarySide n w d ell hell word c hc f P select) := by
  apply P.pairing.vertex_transitions_le_boundary
  · intro x; exact congrArg select (P.faceClass_apply x)
  · exact walk_apex_previous n w d ell hell word c hc f P
  · exact walk_apex_paired n w d ell hell word c hc f P
  · exact walk_apex_radial n w d ell hell word c hc f P
  · exact walk_radial_paired n w d ell hell word c hc f P

lemma fragment_active (b : Fan n w) (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    (fragmentMark n w d ell hell word c hc f P select b z x).plain.active = select (P.faceClass x.val) := by
  unfold fragmentMark
  split_ifs with hs ht <;> simp_all [FanLink.Mark.plain,FanLink.State.active]

/-- Tags on actual apex corners are determined by their source dart. -/
lemma apexCorner_injective : Function.Injective
    (fun p : Σ b : Fan n w, Σ z : ApexInstance n w d ell hell word c hc f P select b, P.Link z.val => p.2.2.val) := by
  rintro ⟨b,z,x⟩ ⟨a,y,k⟩ h
  have hb : b = a := Sum.inr.inj ((instance_start n w d ell hell word c hc f P select b z x).symm.trans
    ((congrArg (fun t => start n w ((target n w d ell hell word c hc f).label (P.index t))) h).trans
      (instance_start n w d ell hell word c hc f P select a y k)))
  subst a
  have hz : z = y := Subtype.ext (x.property.symm.trans ((congrArg P.vertexClass h).trans k.property))
  subst y
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext h))))

variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllBoundaryIndex := Σ b : Fan n w,
  (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).BoundaryIndex

def boundaryTransition (p : AllBoundaryIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    P.pairing.VertexTransition (walkApex n w d ell hell word c hc f P) (walkSelected n w d ell hell word c hc f P select) := by
  refine ⟨p.2.val.2.val,instance_apex n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2,?_⟩
  have hh := p.2.property
  change (fragmentMark n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2).plain.active ≠
    (fragmentMark n w d ell hell word c hc f P select p.1 p.2.val.1 (P.linkNext p.2.val.1.val p.2.val.2)).plain.active at hh
  rw [fragment_active,fragment_active] at hh
  exact hh

lemma boundaryTransition_injective : Function.Injective
    (boundaryTransition n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q h
  have hh : (⟨p.1,p.2.val⟩ : Σ b : Fan n w, Σ z : ApexInstance n w d ell hell word c hc f P select b, P.Link z.val) =
      ⟨q.1,q.2.val⟩ := apexCorner_injective n w d ell hell word c hc f P select (congrArg Subtype.val h)
  rcases p with ⟨b,x⟩; rcases q with ⟨a,y⟩
  have hb : b = a := congrArg Sigma.fst hh
  subst a
  have hv : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))

lemma allBoundaryIndex_card : Fintype.card (AllBoundaryIndex n w d ell hell word c hc f P select hs hm hred hrad) =
    ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).boundary := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natBoundaryIndex_card
    (fun b => indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad)

/-- The partial-apex error is paid by actual radial boundary sides. No
radial-side accounting identity is supplied as an extra hypothesis. -/
theorem actual_radial_sides :
    (∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).boundary) ≤
      Fintype.card (RadialBoundarySide n w d ell hell word c hc f P select) := by
  rw [← allBoundaryIndex_card n w d ell hell word c hc f P select hs hm hred hrad]
  exact (Fintype.card_le_of_injective _
    (boundaryTransition_injective n w d ell hell word c hc f P select hs hm hred hrad)).trans
    (walk_transitions_le_boundary n w d ell hell word c hc f P select)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativePayment.lean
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

lemma top_exceptional_incoming {x : P.Dart} {a : Top n w} {e : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (.inl (a,e)))
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true)
    (hl : dartPart n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x))) = false) :
    P.index (P.pairing.face⁻¹ x) = .inl (.inl (a,exceptionalMacro.symm)) := by
  obtain ⟨k,hk⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx
    (sameCycle_inv.mp (SameCycle.rfl.apply_right))
  have hei : (target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x)) =
      rev n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.face⁻¹ x))) := by
    rw [vertex_inverse]
    exact P.paired _
  have hax : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x)))) = true :=
    (walk_apex_previous n w d ell hell word c hc f P x).trans ha
  rw [hei,hk] at hl hax
  have hlab : macroStep n w a k.symm.adj = rev n w (macroStep n w a k.adj) :=
    macroStep_reverse n w a k.adj
  have he : k.symm = exceptionalMacro := macro_exceptional_port n w a k.symm
    (by rw [hlab]; exact hax)
    (by rw [hlab]; exact hl)
  have hh : k = exceptionalMacro.symm := congrArg SimpleGraph.Dart.symm he
  rw [hk,hh]

variable (hs : P.Simple) (hb : P.NoBigon)
  (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllPaymentIndex := Σ b : Fan n w,
  (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).PaymentIndex

abbrev paymentCorner (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) := p.2.val.1.2.val
abbrev paymentBool (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) := p.2.val.2

def paymentRawDart (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) : P.Dart :=
  if paymentBool n w d ell hell word c hc f P select hs hm hred hrad p then
    P.pairing.face (paymentCorner n w d ell hell word c hc f P select hs hm hred hrad p)
  else P.pairing.face⁻¹ (P.pairing.face⁻¹ (paymentCorner n w d ell hell word c hc f P select hs hm hred hrad p))

include hb in
lemma payment_raw_index (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    ∃ a, P.index (paymentRawDart n w d ell hell word c hc f P select hs hm hred hrad p) =
      .inl (.inl (a,if paymentBool n w d ell hell word c hc f P select hs hm hred hrad p then looseMacro else looseMacro.symm)) := by
  obtain ⟨F,hF⟩ := p.2.property.1
  obtain ⟨e,he⟩ := mark_top_index n w d ell hell word c hc f P select p.1 p.2.val.1.1 p.2.val.1.2 F hF
  let a := selectedOccurrence n w d ell hell word c hc f P select p.1 F
  refine ⟨a,?_⟩
  have ha := instance_apex n w d ell hell word c hc f P select p.1 p.2.val.1.1 p.2.val.1.2
  have hl := p.2.property.2
  cases ho : paymentBool n w d ell hell word c hc f P select hs hm hred hrad p
  · have hl' : dartPart n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ p.2.val.1.2.val))) = false := by
      simpa only [indexedFanData,ho,Bool.false_eq_true,↓reduceIte,P.linkNext_val] using hl
    have hx := top_exceptional_incoming n w d ell hell word c hc f P he ha hl'
    simpa only [paymentRawDart,ho,Bool.false_eq_true,↓reduceIte] using
      exceptional_previous n w d ell hell word c hc f P hs hb hx
  · have hl' : dartPart n w (macroStep n w a e.adj) = false := by
      simpa only [indexedFanData,ho,↓reduceIte,he,target,exteriorWalkTarget,WalkCellTarget.withExterior,Sum.elim_inl,walkTarget,walkLabel] using hl
    have hh : e = exceptionalMacro := macro_exceptional_port n w a e
      (by simpa only [he,target,exteriorWalkTarget,WalkCellTarget.withExterior,Sum.elim_inl,walkTarget,walkLabel] using ha) hl'
    have hx : P.index p.2.val.1.2.val = .inl (.inl (a,exceptionalMacro)) := by rw [he,hh]
    simpa only [paymentRawDart,ho,↓reduceIte] using
      exceptional_next n w d ell hell word c hc f P hs hb hx

lemma payment_selected (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    select (P.faceClass (paymentRawDart n w d ell hell word c hc f P select hs hm hred hrad p)) = true := by
  obtain ⟨F,hF⟩ := p.2.property.1
  have hf := mark_top_face n w d ell hell word c hc f P select p.1 p.2.val.1.1 p.2.val.1.2 F hF
  have hx : select (P.faceClass p.2.val.1.2.val) = true := by rw [← hf]; exact F.property.1
  unfold paymentRawDart
  split_ifs <;> simpa only [P.faceClass_apply,P.faceClass_previous] using hx

lemma payment_param_injective : Function.Injective (fun p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad =>
    (paymentCorner n w d ell hell word c hc f P select hs hm hred hrad p,paymentBool n w d ell hell word c hc f P select hs hm hred hrad p)) := by
  rintro ⟨b,⟨⟨⟨z,x⟩,o⟩,hp⟩⟩ ⟨a,⟨⟨⟨y,k⟩,q⟩,hq⟩⟩ hh
  obtain ⟨hx,ho⟩ := Prod.mk.inj hh
  have hv := apexCorner_injective n w d ell hell word c hc f P select (a₁ := ⟨b,z,x⟩) (a₂ := ⟨a,y,k⟩) hx
  have hb : b = a := congrArg Sigma.fst hv
  subst a
  have hz : z = y := congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj_iff.mp hv).2)
  subst y
  have hk : x = k := Subtype.ext hx
  subst k
  change o = q at ho
  subst q
  rfl

include hb in
lemma paymentRawDart_injective : Function.Injective
    (paymentRawDart n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q he
  apply payment_param_injective n w d ell hell word c hc f P select hs hm hred hrad
  have ho : paymentBool n w d ell hell word c hc f P select hs hm hred hrad p =
      paymentBool n w d ell hell word c hc f P select hs hm hred hrad q := by
    obtain ⟨a,ha⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad p
    obtain ⟨b,hb⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad q
    have hh := congrArg P.index he
    rw [ha,hb] at hh
    have hh' := congrArg (fun t : Top n w × MacroGraph.graph.Dart => t.2.fst) (Sum.inl.inj (Sum.inl.inj hh))
    cases hp : paymentBool n w d ell hell word c hc f P select hs hm hred hrad p <;>
      cases hq : paymentBool n w d ell hell word c hc f P select hs hm hred hrad q <;>
      simp only [hp,hq,Bool.false_eq_true,↓reduceIte] at hh' ⊢
    all_goals cases hh'
  refine Prod.ext ?_ ho
  unfold paymentRawDart at he
  rw [ho] at he
  split_ifs at he
  · exact P.pairing.face.injective he
  · exact (P.pairing.face⁻¹).injective ((P.pairing.face⁻¹).injective he)

lemma allPaymentIndex_card :
    Fintype.card (AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).payments := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natPaymentIndex_card
    (fun b => indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeTriangleTransport.lean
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

abbrev AllTriangleIndex := Σ b : Fan n w,
  (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).TriangleIndex
abbrev triangleCorner (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) := p.2.val.2.val

def triangleRawDart (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) : P.Dart :=
  P.pairing.face (triangleCorner n w d ell hell word c hc f P select hs hm hred hrad p)

lemma triangle_selected (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    select (P.faceClass (triangleCorner n w d ell hell word c hc f P select hs hm hred hrad p)) = true := by
  by_contra hh
  have hx := (mark_absent n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2).mpr hh
  have ht := p.2.property
  change fragmentMark n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2 = .triangle at ht
  rw [hx] at ht
  cases ht

lemma triangle_raw_index (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    ∃ g o, P.index (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad p) =
      .inl (.inr ⟨.inl g,o,(1 : Fin 3)⟩) := by
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2 p.2.property
  have he := hm.commute ⟨p.2.val.2.val,by rw [hx]; rfl⟩
  change P.index (P.pairing.face p.2.val.2.val) =
    (frozen n w d ell hell word c hc f).next (P.index p.2.val.2.val) at he
  refine ⟨g,o,?_⟩
  change P.index (P.pairing.face p.2.val.2.val) = _
  rw [he,hx]
  cases o <;> rfl

lemma triangleRawDart_injective : Function.Injective
    (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q h
  have hh := apexCorner_injective n w d ell hell word c hc f P select
    (a₁ := ⟨p.1,p.2.val⟩) (a₂ := ⟨q.1,q.2.val⟩) (P.pairing.face.injective h)
  rcases p with ⟨b,x⟩; rcases q with ⟨a,y⟩
  have hb : b = a := congrArg Sigma.fst hh
  subst a
  have hv : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))

lemma allTriangleIndex_card :
    Fintype.card (AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natTriangleIndex_card
    (fun b => indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad)

abbrev SelectedTriangleFace := {F : P.Face // select F = true ∧
  ∃ g : FanTriangle n w, P.faceKind F = .inl (.inr (.inl g))}
noncomputable instance : Fintype (SelectedTriangleFace n w d ell hell word c hc f P select) := Fintype.ofFinite _

def triangleFace (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    SelectedTriangleFace n w d ell hell word c hc f P select := by
  refine ⟨P.faceClass (triangleCorner n w d ell hell word c hc f P select hs hm hred hrad p),
    triangle_selected n w d ell hell word c hc f P select hs hm hred hrad p,?_⟩
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2 p.2.property
  refine ⟨g,?_⟩
  change (target n w d ell hell word c hc f).kind (P.index p.2.val.2.val) = _
  rw [hx]
  rfl

lemma triangleFace_surjective : Function.Surjective
    (triangleFace n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro F
  obtain ⟨g,hg⟩ := F.property.2
  have ho := P.faceClass_out F.val
  have hg' : (target n w d ell hell word c hc f).kind (P.index F.val.out) = .inl (.inr (.inl g)) := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [ho]
    exact hg
  obtain ⟨o,i,hi⟩ : ∃ (o : Bool) (i : Fin 3), P.index F.val.out = .inl (.inr ⟨.inl g,o,i⟩) := by
    cases h : P.index F.val.out with
    | inl s =>
      cases s with
      | inl x => rw [h] at hg'; cases hg'
      | inr s =>
        rcases s with ⟨k,o,i⟩
        rw [h] at hg'
        have hk : k = .inl g := Sum.inr.inj (Sum.inl.inj hg')
        subst k
        exact ⟨o,i,rfl⟩
    | inr s => rw [h] at hg'; cases hg'

  obtain ⟨y,hy,he⟩ := frozen_side_exists n w d ell hell word c hc f P hm hi (if o then (0 : Fin 3) else (2 : Fin 3))
  have hface : P.faceClass y = F.val := ((P.faceClass_eq).mpr hy).symm.trans ho
  have hsel : select (P.faceClass y) = true := by rw [hface]; exact F.property.1
  have hstart : start n w ((target n w d ell hell word c hc f).label (P.index y)) = .inr g.1 := by
    change P.index y = .inl (frozenCorner n w d g o) at he
    rw [he,corner_label]
    cases o <;> rfl
  let z := apexInstanceAt n w d ell hell word c hc f P select g.1 y hsel hstart
  let x : P.Link z.val := ⟨y,rfl⟩
  have hnot : ¬∃ a e, P.index y = .inl (.inl (a,e)) := by rw [he]; simp
  have hmark : fragmentMark n w d ell hell word c hc f P select g.1 z x = .triangle := by
    unfold fragmentMark
    rw [dite_eq_left hsel,dite_eq_right hnot]
  refine ⟨⟨g.1,⟨⟨z,x⟩,hmark⟩⟩,?_⟩
  exact Subtype.ext hface

lemma selectedTriangles_le :
    Fintype.card (SelectedTriangleFace n w d ell hell word c hc f P select) ≤
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles := by
  rw [← allTriangleIndex_card n w d ell hell word c hc f P select hs hm hred hrad]
  exact Fintype.card_le_of_surjective _ (triangleFace_surjective n w d ell hell word c hc f P select hs hm hred hrad)

lemma triangleFace_injective (hb : P.NoBigon) : Function.Injective
    (triangleFace n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q he
  apply triangleRawDart_injective n w d ell hell word c hc f P select hs hm hred hrad
  have hface := congrArg Subtype.val he
  change P.faceClass p.2.val.2.val = P.faceClass q.2.val.2.val at hface
  have hf : P.faceClass (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad p) =
      P.faceClass (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad q) := by
    simpa only [triangleRawDart,P.faceClass_apply] using hface
  obtain ⟨g,o,hp⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad p
  obtain ⟨g',o',hq⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad q
  have hk := congrArg P.faceKind hf
  change (target n w d ell hell word c hc f).kind (P.index (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad p)) =
    (target n w d ell hell word c hc f).kind (P.index (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad q)) at hk
  rw [hp,hq] at hk
  have hg : g = g' := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hk))
  apply raw_position_once_per_face n w d ell hell word c hc f P hs hb hm
    (p := .inr (.inl g)) (P.faceClass_eq.mp hf)
  · rw [hp]; cases o <;> rfl
  · rw [hq]; cases o' <;> rfl
  · rw [hp]; rfl
  · rw [hq,hg]; rfl

lemma selectedTriangles_eq (hb : P.NoBigon) :
    Fintype.card (SelectedTriangleFace n w d ell hell word c hc f P select) =
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles := by
  rw [← allTriangleIndex_card n w d ell hell word c hc f P select hs hm hred hrad]
  exact (Fintype.card_congr (Equiv.ofBijective _
    ⟨triangleFace_injective n w d ell hell word c hc f P select hs hm hred hrad hb,
     triangleFace_surjective n w d ell hell word c hc f P select hs hm hred hrad⟩)).symm

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeWeights.lean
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

lemma top_count_le_slot (a : Top n w) (i : Fin 7) :
    Fintype.card (KindFace n w d ell hell word c hc f P select (.inl a)) ≤
      (indexedFanData n w d ell hell word c hc f P select (slot n w a i) hs hm hred hrad).weight := by
  by_cases he : Nonempty (KindFace n w d ell hell word c hc f P select (.inl a))
  · let F := Classical.choice he
    let ao : SelectedOccurrence n w d ell hell word c hc f P select := ⟨a,F.val,F.property⟩
    let b := slot n w a i
    let D := indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad
    let g : KindFace n w d ell hell word c hc f P select (.inl a) →
        {H : SelectedTop n w d ell hell word c hc f P select b // D.occurrence H = ao} := fun H =>
      ⟨⟨H.val,H.property.1,a,H.property.2,i,rfl⟩,by
        apply Subtype.ext
        exact Sum.inl.inj (Sum.inl.inj ((selectedOccurrence_kind n w d ell hell word c hc f P select b _).symm.trans H.property.2))⟩
    have hcount : Fintype.card (KindFace n w d ell hell word c hc f P select (.inl a)) ≤ D.multiplicity ao := by
      apply Fintype.card_le_of_injective g
      intro H K h
      exact Subtype.ext (congrArg (fun z => z.val.val) h)
    exact hcount.trans ((Finset.le_sup (f := D.multiplicity) (Finset.mem_univ ao)).trans (le_max_right _ _))
  · have hi : IsEmpty (KindFace n w d ell hell word c hc f P select (.inl a)) := not_nonempty_iff.mp he
    have hzero : Fintype.card (KindFace n w d ell hell word c hc f P select (.inl a)) = 0 := Fintype.card_eq_zero_iff.mpr hi
    rw [hzero]
    exact Nat.zero_le _

lemma indexed_weight_congr {b b' : Fan n w} (h : b = b') :
    (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).weight =
    (indexedFanData n w d ell hell word c hc f P select b' hs hm hred hrad).weight := by
  cases h
  rfl

/-- Weights are the literal selected-face multiplicities and maximum of actual
apex count / same-top slot multiplicity. No contact capacity is a field. -/
def actualWeights : (occurrenceShape n w).Weights (v := Fintype.card (Six n d)) where
  top := fun a => Fintype.card (KindFace n w d ell hell word c hc f P select (.inl ((enumTop n w).symm a)))
  fan := fun b => (indexedFanData n w d ell hell word c hc f P select ((enumFan n w).symm b) hs hm hred hrad).weight
  square := fun q => Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inl ((enumSquare n w).symm q)))))
  six := fun q => Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inr ((enumSix n d).symm q)))))
  slot := by
    intro a i
    change _ ≤ (indexedFanData n w d ell hell word c hc f P select
      ((enumFan n w).symm ((enumFan n w) (slot n w ((enumTop n w).symm a) i))) hs hm hred hrad).weight
    rw [indexed_weight_congr n w d ell hell word c hc f P select hs hm hred hrad ((enumFan n w).symm_apply_apply _)]
    exact top_count_le_slot n w d ell hell word c hc f P select hs hm hred hrad _ i

lemma actual_position_capacity (hb : P.NoBigon) (p : RawPosition n w d) :
    Fintype.card (RawPositionSide n w d ell hell word c hc f P select p) ≤
      (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).position (rawToPosition n w d p) := by
  rcases p with a | (g | (⟨q,i⟩ | ⟨q,i⟩))
  · have hh := raw_multiplicity_le_faces n w d ell hell word c hc f P select hs hb hm (.inl a)
    simp only [← Nat.card_eq_fintype_card] at hh
    simpa only [actualWeights,Occurrences.Shape.Weights.position,rawToPosition,Equiv.symm_apply_apply,
      rawRepresentative,walkKind,FanLink.IndexedFanData.weight, ← Nat.card_eq_fintype_card] using hh
  · have hh := raw_fan_multiplicity_le n w d ell hell word c hc f P select hm hred hrad g
    change _ ≤ (indexedFanData n w d ell hell word c hc f P select
      ((enumFan n w).symm ((enumFan n w) g.1)) hs hm hred hrad).weight
    rw [indexed_weight_congr n w d ell hell word c hc f P select hs hm hred hrad ((enumFan n w).symm_apply_apply _)]
    exact hh.trans (le_max_left _ _)
  · have hh := raw_multiplicity_le_faces n w d ell hell word c hc f P select hs hb hm (.inr (.inr (.inl (q,i))))
    simp only [← Nat.card_eq_fintype_card] at hh
    simpa only [actualWeights,Occurrences.Shape.Weights.position,rawToPosition,Equiv.symm_apply_apply,
      rawRepresentative,walkKind,FanLink.IndexedFanData.weight, ← Nat.card_eq_fintype_card] using hh
  · have hh := raw_multiplicity_le_faces n w d ell hell word c hc f P select hs hb hm (.inr (.inr (.inr (q,i))))
    simp only [← Nat.card_eq_fintype_card] at hh
    simpa only [actualWeights,Occurrences.Shape.Weights.position,rawToPosition,Equiv.symm_apply_apply,
      rawRepresentative,walkKind,FanLink.IndexedFanData.weight, ← Nat.card_eq_fintype_card] using hh

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeContact.lean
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

def selectedDart (x : P.Dart) : Prop := select (P.faceClass x) = true
def rawDart (x : P.Dart) : Prop := isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true
lemma rawDart_pair (x : P.Dart) : rawDart n w d ell hell word c hc f P (P.pairing.edge x) ↔ rawDart n w d ell hell word c hc f P x := by
  unfold rawDart
  have h : (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) := P.paired x
  rw [h]
  rfl

abbrev ActualContact := P.pairing.Contact (selectedDart n w d ell hell word c hc f P select) (rawDart n w d ell hell word c hc f P)
abbrev ActualRawSide := PictureMap.SelectedSide (selectedDart n w d ell hell word c hc f P select) (rawDart n w d ell hell word c hc f P)
abbrev ActualRawBoundary := P.pairing.BoundarySide (selectedDart n w d ell hell word c hc f P select) (rawDart n w d ell hell word c hc f P)

/-- Only genuine disk-interior cells belong to a fragment. -/
def InteriorSelection : Prop := ∀ F : P.Face, select F = true → ∃ k, P.faceKind F = .inl k

variable (hsel : InteriorSelection n w d ell hell word c hc f P select)

include hsel in
lemma selected_interior {x : P.Dart} (hx : selectedDart n w d ell hell word c hc f P select x) :
    ∃ s, P.index x = .inl s := by
  obtain ⟨k,hk⟩ := hsel (P.faceClass x) hx
  change (target n w d ell hell word c hc f).kind (P.index x) = .inl k at hk
  cases hi : P.index x with
  | inl s => exact ⟨s,rfl⟩
  | inr s => rw [hi] at hk; cases hk

def selectedStep (x : P.Dart) (hx : selectedDart n w d ell hell word c hc f P select x) :
    WalkStep n w d := (selected_interior n w d ell hell word c hc f P select hsel hx).choose
lemma selectedStep_index (x : P.Dart) (hx : selectedDart n w d ell hell word c hc f P select x) :
    P.index x = .inl (selectedStep n w d ell hell word c hc f P select hsel x hx) :=
  (selected_interior n w d ell hell word c hc f P select hsel hx).choose_spec

def selectedPosition (x : P.Dart) (hx : selectedDart n w d ell hell word c hc f P select x) :
    RawPosition n w d := rawPosition n w d (selectedStep n w d ell hell word c hc f P select hsel x hx)
lemma selectedPosition_eq (x : P.Dart) (hx : selectedDart n w d ell hell word c hc f P select x) :
    stepPosition n w d ell hell word c hc f (P.index x) =
      some (selectedPosition n w d ell hell word c hc f P select hsel x hx) := by
  rw [selectedStep_index n w d ell hell word c hc f P select hsel x hx]
  rfl

lemma selectedPosition_value (x : P.Dart) (hx : selectedDart n w d ell hell word c hc f P select x)
    (hr : rawDart n w d ell hell word c hc f P x) :
    ((target n w d ell hell word c hc f).label (P.index x)).1 =
      .inl ((occurrenceValues n w d (rawToPosition n w d
        (selectedPosition n w d ell hell word c hc f P select hsel x hx))).1) := by
  have hi := selectedStep_index n w d ell hell word c hc f P select hsel x hx
  change isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true at hr
  rw [hi] at hr ⊢
  exact raw_label_value n w d _ hr

def contactLeft (e : ActualContact n w d ell hell word c hc f P select) :=
  rawToPosition n w d (selectedPosition n w d ell hell word c hc f P select hsel e.val e.property.2.1)
def contactRight (e : ActualContact n w d ell hell word c hc f P select) :=
  rawToPosition n w d (selectedPosition n w d ell hell word c hc f P select hsel
    (P.pairing.edge e.val) e.property.2.2.1)

lemma actual_contact_ne (hred : P.FullyReduced) (e : ActualContact n w d ell hell word c hc f P select) :
    contactLeft n w d ell hell word c hc f P select hsel e ≠
      contactRight n w d ell hell word c hc f P select hsel e := by
  intro h
  have hp := (rawToPosition_injective n w d) h
  have hl := selectedPosition_eq n w d ell hell word c hc f P select hsel e.val e.property.2.1
  have hr := selectedPosition_eq n w d ell hell word c hc f P select hsel
    (P.pairing.edge e.val) e.property.2.2.1
  rw [← hp] at hr
  exact contact_position_different n w d ell hell word c hc f P hred e.property.1 hl hr

lemma actual_contact_value (e : ActualContact n w d ell hell word c hc f P select) :
    (occurrenceValues n w d (contactLeft n w d ell hell word c hc f P select hsel e)).1 =
      (occurrenceValues n w d (contactRight n w d ell hell word c hc f P select hsel e)).1 := by
  have hl := selectedPosition_value n w d ell hell word c hc f P select hsel
    e.val e.property.2.1 e.property.1
  have hr := selectedPosition_value n w d ell hell word c hc f P select hsel
    (P.pairing.edge e.val) e.property.2.2.1
    ((rawDart_pair n w d ell hell word c hc f P e.val).mpr e.property.1)
  have he := congrArg Prod.fst (P.paired e.val)
  exact (Sum.inl.inj (hr.symm.trans (he.trans hl))).symm

variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma actual_contact_capacity (hb : P.NoBigon) (p : (occurrenceShape n w).Pos (Fintype.card (Six n d))) :
    (Finset.univ.filter (fun e : ActualContact n w d ell hell word c hc f P select =>
      contactLeft n w d ell hell word c hc f P select hsel e = p ∨
      contactRight n w d ell hell word c hc f P select hsel e = p)).card ≤
      (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).position p := by
  obtain ⟨r,rfl⟩ := rawToPosition_surjective n w d p
  have heq (e : ActualContact n w d ell hell word c hc f P select) :
      (contactLeft n w d ell hell word c hc f P select hsel e = rawToPosition n w d r ∨
      contactRight n w d ell hell word c hc f P select hsel e = rawToPosition n w d r) ↔
      (stepPosition n w d ell hell word c hc f (P.index e.val) = some r ∨
      stepPosition n w d ell hell word c hc f (P.index (P.pairing.edge e.val)) = some r) := by
    rw [selectedPosition_eq n w d ell hell word c hc f P select hsel e.val e.property.2.1,
      selectedPosition_eq n w d ell hell word c hc f P select hsel (P.pairing.edge e.val) e.property.2.2.1]
    simp only [contactLeft,contactRight,(rawToPosition_injective n w d).eq_iff,Option.some.injEq]
  simp_rw [heq]
  rw [← Fintype.card_subtype]
  have hh := P.pairing.contact_capacity (selectedDart n w d ell hell word c hc f P select)
    (rawDart n w d ell hell word c hc f P) (rawDart_pair n w d ell hell word c hc f P)
    (fun x => stepPosition n w d ell hell word c hc f (P.index x)) (some r)
  have hcard : Fintype.card (PictureMap.PositionSide (selectedDart n w d ell hell word c hc f P select)
      (rawDart n w d ell hell word c hc f P)
      (fun x => stepPosition n w d ell hell word c hc f (P.index x)) (some r)) =
      Fintype.card (RawPositionSide n w d ell hell word c hc f P select r) := by
    apply Fintype.card_congr
    exact { toFun := fun x => ⟨x.val.val,x.val.property.2,x.val.property.1,x.property⟩
            invFun := fun x => ⟨⟨x.val,x.property.2.1,x.property.1⟩,x.property.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  simp only [← Nat.card_eq_fintype_card] at hcard hh
  rw [hcard] at hh
  have hp := actual_position_capacity n w d ell hell word c hc f P select hs hm hred hrad hb r
  simp only [← Nat.card_eq_fintype_card] at hp
  simpa only [← Nat.card_eq_fintype_card] using hh.trans hp

include hsel in
/-- The contact-counting estimate for the literal normalized mixed picture.
Only the stochastic rank event and layer-size bounds remain here; no side
capacity, radial accounting, or label-incidence premise is assumed. -/
theorem actual_contact_bound {M : ℕ} {α β δ : ℝ}
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (ht : ∀ j, Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).TopAt j) ≤ M)
    (hf : ∀ j, Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).FanAt j) ≤ M)
    (hq : ∀ j, Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).SquareAt j) ≤ M)
    (hv : ∀ j, Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).SixAt j) ≤ M) :
    let W := actualWeights n w d ell hell word c hc f P select hs hm hred hrad
    (Fintype.card (ActualContact n w d ell hell word c hc f P select) : ℝ) ≤
      ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) + (2-α) * (∑ b, (W.fan b : ℝ)) +
      (2-δ) * (∑ q, (W.square q : ℝ)) + (3-δ) * (∑ q, (W.six q : ℝ)) := by
  let W := actualWeights n w d ell hell word c hc f P select hs hm hred hrad
  let K := Finset.univ.sup W.top + Finset.univ.sup W.fan + Finset.univ.sup W.square + Finset.univ.sup W.six
  have htK (a) : W.top a ≤ K := by
    have h := Finset.le_sup (f := W.top) (Finset.mem_univ a)
    dsimp [K]; omega
  have hfK (b) : W.fan b ≤ K := by
    have h := Finset.le_sup (f := W.fan) (Finset.mem_univ b)
    dsimp [K]; omega
  have hqK (q) : W.square q ≤ K := by
    have h := Finset.le_sup (f := W.square) (Finset.mem_univ q)
    dsimp [K]; omega
  have hvK (q) : W.six q ≤ K := by
    have h := Finset.le_sup (f := W.six) (Finset.mem_univ q)
    dsimp [K]; omega
  exact W.contact_bound_local hgood ht hf hq hv (occurrenceValues n w d)
    (occurrence_row_injective n w d) (occurrence_present n w d) htK hfK hqK hvK
    (contactLeft n w d ell hell word c hc f P select hsel) (contactRight n w d ell hell word c hc f P select hsel)
    (actual_contact_ne n w d ell hell word c hc f P select hsel hred) (actual_contact_value n w d ell hell word c hc f P select hsel)
    (by
      intro p
      convert actual_contact_capacity n w d ell hell word c hc f P select hsel hs hm hred hrad hb p using 1
      exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _))

lemma actual_boundary_contacts_eq :
    Fintype.card (ActualRawBoundary n w d ell hell word c hc f P select) +
      2 * Fintype.card (ActualContact n w d ell hell word c hc f P select) =
    Fintype.card (ActualRawSide n w d ell hell word c hc f P select) :=
  P.pairing.boundary_contacts_eq (selectedDart n w d ell hell word c hc f P select) (rawDart n w d ell hell word c hc f P)
    (rawDart_pair n w d ell hell word c hc f P)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeFaceCounts.lean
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

lemma count_faces_in {K : Type*} [Fintype K] (g : K → WalkKind n w d) (hg : Function.Injective g) :
    (∑ k, Fintype.card (KindFace n w d ell hell word c hc f P select (g k))) =
      Fintype.card {F : P.Face // select F = true ∧ ∃ k, P.faceKind F = .inl (g k)} := by
  rw [← Fintype.card_sigma]
  let v : (Σ k, KindFace n w d ell hell word c hc f P select (g k)) →
      {F : P.Face // select F = true ∧ ∃ k, P.faceKind F = .inl (g k)} :=
    fun p => ⟨p.2.val,p.2.property.1,p.1,p.2.property.2⟩
  apply Fintype.card_congr (Equiv.ofBijective v ?_)
  constructor
  · rintro ⟨k,F⟩ ⟨l,G⟩ h
    have hFG : F.val = G.val := congrArg Subtype.val h
    have hkl : k = l := hg (Sum.inl.inj (F.property.2.symm.trans ((congrArg P.faceKind hFG).trans G.property.2)))
    subst l
    have hh : F = G := Subtype.ext hFG
    subst G
    rfl
  · rintro ⟨F,hF,k,hk⟩
    exact ⟨⟨k,F,hF,hk⟩,rfl⟩

abbrev SelectedFace := {F : P.Face // select F = true}
noncomputable instance : Fintype (SelectedFace n w d ell hell word c hc f P select) := Fintype.ofFinite _

def actualTopCount : ℕ := Fintype.card (SelectedTopFace n w d ell hell word c hc f P select)
def actualTriangleCount : ℕ := Fintype.card (SelectedTriangleFace n w d ell hell word c hc f P select)
def actualSquareCount : ℕ := ∑ q : Square n w, Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inl q))))
def actualSixCount : ℕ := ∑ q : Six n d, Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inr q))))
def actualArea : ℕ := Fintype.card (SelectedFace n w d ell hell word c hc f P select)

lemma sum_top_count : (∑ a : Top n w, Fintype.card (KindFace n w d ell hell word c hc f P select (.inl a))) =
    actualTopCount n w d ell hell word c hc f P select := by
  simpa only [actualTopCount,← Nat.card_eq_fintype_card] using
    count_faces_in n w d ell hell word c hc f P select Sum.inl Sum.inl_injective
lemma sum_triangle_count : (∑ g : FanTriangle n w, Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inl g)))) =
    actualTriangleCount n w d ell hell word c hc f P select := by
  simpa only [actualTriangleCount,Function.comp_apply,← Nat.card_eq_fintype_card] using
    count_faces_in n w d ell hell word c hc f P select (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective)

lemma actual_area_eq (hsel : InteriorSelection n w d ell hell word c hc f P select) : actualArea n w d ell hell word c hc f P select = actualTopCount n w d ell hell word c hc f P select +
    actualTriangleCount n w d ell hell word c hc f P select + actualSquareCount n w d ell hell word c hc f P select +
    actualSixCount n w d ell hell word c hc f P select := by
  have hh := count_faces_in n w d ell hell word c hc f P select id Function.injective_id
  have he : Fintype.card {F : P.Face // select F = true ∧ ∃ k, P.faceKind F = .inl (id k)} =
      actualArea n w d ell hell word c hc f P select := by
    apply Fintype.card_congr
    exact { toFun := fun F => ⟨F.val,F.property.1⟩
            invFun := fun F => ⟨F.val,F.property,(hsel F.val F.property).choose,(hsel F.val F.property).choose_spec⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [he] at hh
  simp only [id_eq,Fintype.sum_sum_type] at hh
  rw [sum_top_count n w d ell hell word c hc f P select,sum_triangle_count n w d ell hell word c hc f P select] at hh
  unfold actualSquareCount actualSixCount
  omega

variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma actual_weights_top : (∑ a, (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).top a) =
    actualTopCount n w d ell hell word c hc f P select := by
  change (∑ a, Fintype.card (KindFace n w d ell hell word c hc f P select (.inl ((enumTop n w).symm a)))) = _
  exact (Equiv.sum_comp (enumTop n w).symm (fun a => Fintype.card (KindFace n w d ell hell word c hc f P select (.inl a)))).trans
    (sum_top_count n w d ell hell word c hc f P select)
lemma actual_weights_square : (∑ q, (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).square q) =
    actualSquareCount n w d ell hell word c hc f P select := by
  exact Equiv.sum_comp (enumSquare n w).symm (fun q => Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inl q)))))
lemma actual_weights_six : (∑ q, (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).six q) =
    actualSixCount n w d ell hell word c hc f P select := by
  exact Equiv.sum_comp (enumSix n d).symm (fun q => Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inr q)))))
lemma actual_weights_fan : (∑ b, (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).fan b) =
    ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).weight := by
  exact Equiv.sum_comp (enumFan n w).symm (fun b => (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).weight)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeLayers.lean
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

lemma actual_top_layer (j : ℕ) :
    Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).TopAt j) ≤
      actualTopCount n w d ell hell word c hc f P select := by
  rw [← actual_weights_top n w d ell hell word c hc f P select hs hm hred hrad]
  exact card_layer_le_support _ _ j (fun _ h => h)
lemma actual_square_layer (j : ℕ) :
    Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).SquareAt j) ≤
      actualSquareCount n w d ell hell word c hc f P select := by
  rw [← actual_weights_square n w d ell hell word c hc f P select hs hm hred hrad]
  exact card_layer_le_support _ _ j (fun _ h => h)
lemma actual_six_layer (j : ℕ) :
    Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).SixAt j) ≤
      actualSixCount n w d ell hell word c hc f P select := by
  rw [← actual_weights_six n w d ell hell word c hc f P select hs hm hred hrad]
  exact card_layer_le_support _ _ j (fun _ h => h)

lemma actual_fan_layer (hb : P.NoBigon) (j : ℕ) :
    Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).FanAt j) ≤
      7 * actualTopCount n w d ell hell word c hc f P select + actualTriangleCount n w d ell hell word c hc f P select := by
  let D := fun b => indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad
  have hh := card_layer_le_support (fun b => (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).fan b)
    (fun b => Fintype.card (SelectedTop n w d ell hell word c hc f P select ((enumFan n w).symm b)) +
      (D ((enumFan n w).symm b)).triangles) j
        (fun fan hactive => (D ((enumFan n w).symm fan)).activation_bound hactive)
  have he := Equiv.sum_comp (enumFan n w).symm (fun b =>
    Fintype.card (SelectedTop n w d ell hell word c hc f P select b) + (D b).triangles)
  rw [he,Finset.sum_add_distrib] at hh
  have hslot : (∑ b : Fan n w, Fintype.card (SelectedTop n w d ell hell word c hc f P select b)) =
      7 * actualTopCount n w d ell hell word c hc f P select := by
    have h0 := fragment_slots_eq n w d ell hell word c hc f P select
    simp only [actualTopCount,← Nat.card_eq_fintype_card] at h0 ⊢
    convert h0 using 1
  rw [hslot] at hh
  have ht : actualTriangleCount n w d ell hell word c hc f P select = ∑ b, (D b).triangles := by
    have h0 := selectedTriangles_eq n w d ell hell word c hc f P select hs hm hred hrad hb
    simp only [actualTriangleCount,← Nat.card_eq_fintype_card] at h0 ⊢
    convert h0 using 1
  rw [← ht] at hh
  exact hh

lemma actual_layer_bounds (hsel : InteriorSelection n w d ell hell word c hc f P select) {M : ℕ} (hb : P.NoBigon) (hM : 8 * actualArea n w d ell hell word c hc f P select ≤ M) (j : ℕ) :
    let W := actualWeights n w d ell hell word c hc f P select hs hm hred hrad
    Fintype.card (W.TopAt j) ≤ M ∧ Fintype.card (W.FanAt j) ≤ M ∧
      Fintype.card (W.SquareAt j) ≤ M ∧ Fintype.card (W.SixAt j) ≤ M := by
  have ht := actual_top_layer n w d ell hell word c hc f P select hs hm hred hrad j
  have hf := actual_fan_layer n w d ell hell word c hc f P select hs hm hred hrad hb j
  have hq := actual_square_layer n w d ell hell word c hc f P select hs hm hred hrad j
  have hv := actual_six_layer n w d ell hell word c hc f P select hs hm hred hrad j
  rw [actual_area_eq n w d ell hell word c hc f P select hsel] at hM
  dsimp only
  omega

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PathLocalToGlobal.lean
section

namespace OAI

/-! A finite-partition local-to-global principle for homotopy classes of actual
continuous paths. This will convert open-star control into edge generation. -/
noncomputable section

open Set
open scoped unitInterval
namespace HyperbolicObstruction.PathLocalToGlobal
variable {X : Type*} [TopologicalSpace X]
abbrev Q (x y : X) := Path.Homotopic.Quotient x y
variable (R : ∀ x y : X, Q x y → Prop)

lemma cast {x y x' y' : X} {p : Q x y} (hx : x' = x) (hy : y' = y)
    (h : R x y p) : R x' y' (p.cast hx hy) := by
  subst x'; subst y'; simpa using h

/-- No subdivision or simplicial approximation assumption is made: the
partition is obtained from compactness of the actual unit interval. -/
theorem of_open_cover {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (hrefl : ∀ x, R x x (.refl x))
    (htrans : ∀ {x y z} {p : Q x y} {q : Q y z}, R x y p → R y z q → R x z (p.trans q))
    (hlocal : ∀ i {x y} (p : Path x y), (∀ t, p t ∈ U i) → R x y (.mk p))
    {x y : X} (p : Path x y) : R x y (.mk p) := by
  obtain ⟨t,ht0,hmono,⟨N,hN⟩,ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (hU i).preimage p.continuous)
      (show univ ⊆ ⋃ i, p ⁻¹' U i from by
        intro s _
        obtain ⟨i,hi⟩ := cover (p s)
        exact mem_iUnion.mpr ⟨i,hi⟩)
  have hall (n : ℕ) : R (p (t 0)) (p (t n)) (.mk (p.subpath (t 0) (t n))) := by
    induction n with
    | zero => simpa using hrefl (p (t 0))
    | succ n ih =>
      obtain ⟨i,hi⟩ := ht n
      have hs : ∀ s, p.subpath (t n) (t (n+1)) s ∈ U i := by
        intro s
        have hr := mem_range_self (f := p.subpath (t n) (t (n+1))) s
        rw [p.range_subpath_of_le _ _ (hmono (Nat.le_succ n))] at hr
        obtain ⟨r,hr,he⟩ := hr
        exact he ▸ hi hr
      have hh := htrans ih (hlocal i _ hs)
      have he : Path.Homotopic.Quotient.mk ((p.subpath (t 0) (t n)).trans (p.subpath (t n) (t (n+1)))) =
          Path.Homotopic.Quotient.mk (p.subpath (t 0) (t (n+1))) :=
        Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath p _ _ _⟩
      exact he ▸ hh
  have hlast := hall N
  rw [ht0,hN N le_rfl,Path.subpath_zero_one] at hlast
  have hh := cast R p.source.symm p.target.symm hlast
  simpa using hh

end HyperbolicObstruction.PathLocalToGlobal
end

end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.PictureFillingAlgebra
import OAI.Geometry.HyperbolicGroups.PathHomotopyTopology
import OAI.Geometry.HyperbolicGroups.IndexedPictureBasic
import OAI.Geometry.HyperbolicGroups.BoundaryRotation
import OAI.Geometry.HyperbolicGroups.ExteriorTarget
import OAI.Geometry.HyperbolicGroups.BoundaryEnumeration
import OAI.Geometry.HyperbolicGroups.MacroFaceFilling
import OAI.Geometry.HyperbolicGroups.WalkTopTurns
import OAI.Geometry.HyperbolicGroups.GraphGroupWalk
import OAI.Geometry.HyperbolicGroups.Fragment
import OAI.Geometry.HyperbolicGroups.ActualRawCount

-- OAI/Geometry/HyperbolicGroups/WordPictureFilling.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)}

/-- Actual planar side pairings produce area-counted word homotopies. This
uses genus zero essentially (the one-face leaf), not an unproved diagram
realization axiom. Both finite incidence and face counts bound the cost. -/
theorem filling {w : Word A} (P : WordPicture R w) :
    ∃ n, Homotopy R w [] n ∧ n ≤ Fintype.card P.Dart / 2 ∧
      (n : ℤ) ≤ cycles P.pairing.face := by
  by_cases hc : ∀ x ∈ P.outside, P.pairing.edge x ∈ P.outside
  · refine ⟨0,P.isolated_outside_filling hc,Nat.zero_le _,?_⟩
    rw [cycles_eq_card_classes]
    exact_mod_cast Nat.zero_le _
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
  obtain ⟨n,hn,he,hf⟩ := filling (w := _) S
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
  · have hF := Q.pairing.eraseEdge_faces_le a hne
    change cycles S.pairing.face + 1 ≤ cycles P.pairing.face at hF
    omega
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

-- OAI/Geometry/HyperbolicGroups/CellularFilling.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch.CellPicture
open HyperbolicObstruction.WordPictures Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {S A V B : Type*} [DecidableEq S] [AddCommMonoid B]
variable {T : CellTarget S (A × Bool) V B}
variable (P : CellPicture.{0} T) (hinv : T.rev = invLetter)
variable {R : Set (Word A)} {w : Word A}

/-- Reverse bridge from a literal genus-zero target-cell diagram to an
area-counted word picture. Every local premise is an actual attaching
polygon membership, not a filling or diagram-existence assumption. -/
def wordPicture (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
    (hw : xs.map (T.edge ∘ P.index) = w)
    (hr : ∀ x, x ∉ xs → ∃ ys : List S, IsBoundary T.next ys ∧
      P.index x ∈ ys ∧ SymmetricRelator R (ys.map T.edge)) : WordPicture R w where
  Dart := P.Dart
  pairing := P.pairing
  genusZero := P.genusZero
  label := T.edge ∘ P.index
  paired := fun x => by rw [Function.comp_apply,Function.comp_apply,← hinv]; exact P.respects.2 x
  outside := xs
  boundary := hx
  word := hw
  interior := by
    intro x hxo
    obtain ⟨ys,ht,hy,hR⟩ := hr x hxo
    obtain ⟨zs,hz,hzm,hmap⟩ := P.mapped.pullback_boundary x ht hy
    refine ⟨zs,hz,hzm,?_⟩
    have he : zs.map (T.edge ∘ P.index) = ys.map T.edge := by rw [← hmap,List.map_map]
    rw [he]
    exact hR

include hinv in
/-- Quantitative extraction of a mapped genus-zero disk. Costs count real
relator moves, including inverse orientations, in the original word alphabet. -/
theorem word_filling (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
    (hw : xs.map (T.edge ∘ P.index) = w)
    (hr : ∀ x, x ∉ xs → ∃ ys : List S, IsBoundary T.next ys ∧
      P.index x ∈ ys ∧ SymmetricRelator R (ys.map T.edge)) :
    ∃ k, Homotopy R w [] k ∧ k ≤ Fintype.card P.Dart / 2 ∧
      (k : ℤ) ≤ cycles P.pairing.face :=
  (P.wordPicture hinv xs hx hw hr).filling

end HyperbolicObstruction.PictureSwitch.CellPicture
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PolygonFilling.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open HyperbolicObstruction.PictureSwitch HyperbolicObstruction.WordPictures Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C A V : Type*} [Fintype C] (B : PolygonTarget.Boundary C (A × Bool) V)
variable (hinv : B.rev = invLetter)

omit [Fintype C] in
include hinv in
/-- Both literal orientations of every included polygon are available as
one relator face; indexed positions are retained even for repeated labels. -/
lemma relator_boundary {R : Set (Word A)} (c : C) (hc : B.attachingWord c ∈ R)
    (b : Bool) (i : Fin (B.size c)) :
    ∃ ys : List B.Side, IsBoundary B.next ys ∧ (⟨c,b,i⟩ : B.Side) ∈ ys ∧
      SymmetricRelator R (ys.map B.sideLabel) := by
  cases b with
  | true =>
    refine ⟨B.positiveSides c,B.positiveSides_boundary c,?_,Or.inl ?_⟩
    · exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    · rwa [B.positiveSides_label]
  | false =>
    have hp := B.positiveSides_boundary c
    have hh : IsBoundary B.next ((B.positiveSides c).reverse.map B.opposite) := by
      apply hp.reverse.map B.opposite B.opposite.injective
      intro s
      simpa only [Perm.inv_def,Equiv.apply_symm_apply] using
        (congrArg B.next (B.reverse_next (B.next⁻¹ s))).symm
    refine ⟨(B.positiveSides c).reverse.map B.opposite,hh,?_,?_⟩
    · apply List.mem_map.mpr
      refine ⟨⟨c,true,i⟩,List.mem_reverse.mpr ?_,rfl⟩
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    · have he : ((B.positiveSides c).reverse.map B.opposite).map B.sideLabel =
          FreeGroup.invRev ((B.positiveSides c).map B.sideLabel) := by
        simp only [List.map_map,List.map_reverse,FreeGroup.invRev,Function.comp_def,
          B.edge_opposite,hinv,invLetter]
      rw [he,B.positiveSides_label]
      exact symmetricRelator_inv (Or.inl hc)

variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → A × Bool)
  (closed : ∀ i, B.start (word (finRotate ell i)) = B.start (B.rev (word i)))
variable {M : Type*} [AddCommGroup M] (weight : C → M) (apex : V → Bool)
  (radial : ∀ l, apex (B.start l) = true → apex (B.start (B.rev l)) = false)
variable (P : CellPicture.{0} (B.outsideTarget ell hell word closed weight apex radial))

omit [Fintype C] in
include hinv in
/-- A genuine mapped polygon disk gives a counted derivation over EXACTLY
its original attaching words. The distinguished outside is excluded from
the relator list, so this is not the tautological exterior-relator argument. -/
theorem picture_filling (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
    (hw : xs.map ((B.outsideTarget ell hell word closed weight apex radial).edge ∘ P.index) =
      List.ofFn word)
    (ht : ∀ x, B.outsideTag ell hell word closed (P.index x) =
      if x ∈ xs then some true else none) :
    ∃ k, Homotopy (Set.range B.attachingWord) (List.ofFn word) [] k ∧
      k ≤ Fintype.card P.Dart / 2 ∧ (k : ℤ) ≤ cycles P.pairing.face := by
  apply P.word_filling hinv xs hx hw
  intro x hxo
  have htag := ht x
  rw [ite_eq_right hxo] at htag
  rcases hi : P.index x with ⟨a,b,i⟩
  rw [hi] at htag
  cases a with
  | inl c =>
    have hr := (B.withOutside ell hell word closed).relator_boundary hinv
      (.inl c) (R := Set.range B.attachingWord) ⟨c,rfl⟩ b i
    convert hr using 1
    funext ys
    congr 2
  | inr a =>
    change some b = none at htag
    cases htag

end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/NormalFaceFilling.lean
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
variable (P : WalkPicture.{0} (exteriorWalkTarget n w d ell hell word closed c hc f))

lemma exterior_same_top {x y : P.Dart} {a : Top n w} {e : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (.inl (a,e))) (h : P.pairing.face.SameCycle x y) :
    ∃ e', P.index y = .inl (.inl (a,e')) := by
  have hk := sameCycle_one.mp (semiconj_perm_sameCycle
    (t := (1 : Perm (WalkKind n w d ⊕ Unit))) P.kind h)
  dsimp only [Function.comp_apply] at hk
  rw [hx] at hk
  cases hy : P.index y with
  | inl s =>
    cases s with
    | inl s =>
      rw [hy] at hk
      have hs : a = s.1 := Sum.inl.inj (Sum.inl.inj hk)
      exact ⟨s.2,by rw [hs]⟩
    | inr s => rw [hy] at hk; cases hk
  | inr s => rw [hy] at hk; cases hk

/-- Local source03 cost for an ACTUAL free face in a protected normal disk.
Simplicity is read in the template, never in the random bouquet labels. -/
theorem exterior_top_filling (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart)
    (hx : P.index x = .inl (.inl (a,e))) :
    ∃ ys : List P.Dart, IsBoundary P.pairing.face ys ∧ x ∈ ys ∧
      ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
        ((ys.map ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index)).flatMap
          (collapse n w)) [] k := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let j : I → MacroGraph.graph.Dart := fun y =>
    (exterior_same_top n w d ell hell word closed c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (.inl (a,j y)) :=
    (exterior_same_top n w d ell hell word closed c hc f P hx y.property).choose_spec
  let q : Perm I := P.pairing.face.subtypePerm (fun _ => sameCycle_apply_right)
  have hfree (y : I) : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind (P.index y.val)) = true := by
    rw [hj]; rfl
  have hclose (y : I) : (j (q y)).fst = (j y).snd := by
    have h := P.closed y.val
    change (exteriorWalkTarget n w d ell hell word closed c hc f).front
      (P.index (q y).val) = (exteriorWalkTarget n w d ell hell word closed c hc f).back
        (P.index y.val) at h
    rw [hj,hj] at h
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj h))
  have hinj : Function.Injective (fun y : I => (j y).fst) := by
    intro i k hik
    apply Subtype.ext
    apply P.simple_front hs (hfree i) (i.property.symm.trans k.property)
    rw [hj,hj]
    exact congrArg Sum.inl (congrArg Sum.inl (Prod.ext rfl hik))
  have hnobig : ∀ y, q (q y) ≠ y := by
    intro y he
    exact hb y.val (hfree y) (congrArg Subtype.val he)
  obtain ⟨zs,hzs,hm⟩ := exists_boundary q (⟨x,SameCycle.rfl⟩ : I)
  obtain ⟨k,hk,hfill⟩ := macro_boundary_filling n w d a q j hclose hinj hnobig zs hzs
    (by intro he; rw [he] at hm; cases hm)
  refine ⟨zs.map Subtype.val,hzs.map Subtype.val Subtype.val_injective (fun _ => rfl),
    List.mem_map_of_mem hm,k,hk,?_⟩
  convert hfill using 1
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro y hy
  dsimp only [Function.comp_apply]
  rw [hj]
  rfl

/-- Frozen triangles and decorations retain the complete indexed attaching
polygon. Pulling that literal boundary back preserves its true local cost. -/
theorem exterior_frozen_filling
    (hm : P.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f))
    (x : P.Dart) (s : (frozenBoundary n w d).Side)
    (hx : P.index x = .inl (.inr s)) :
    ∃ ys : List P.Dart, IsBoundary P.pairing.face ys ∧ x ∈ ys ∧
      ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
        ((ys.map ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index)).flatMap
          (collapse n w)) [] k := by
  obtain ⟨ys,hys,hmem,hrel⟩ := (frozenBoundary n w d).relator_boundary rfl s.1
    (R := Set.range (frozenBoundary n w d).attachingWord) ⟨s.1,rfl⟩ s.2.1 s.2.2
  have hlocal : ∀ r ∈ Set.range (frozenBoundary n w d).attachingWord,
      ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
        (r.flatMap (collapse n w)) [] k := by
    rintro r ⟨z,rfl⟩
    exact cell_collapse_filling n w d (frozenCell n w d z)
  obtain ⟨k,hk,hfill⟩ := hrel.filling.substitute (collapse n w)
    (fun e => collapse_rev n w e) hlocal
  have hxF : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind (P.index x)) = false := by
    rw [hx]; rfl
  let j : (frozenBoundary n w d).Side →
      WalkStep n w d ⊕ (walkTarget n w d c hc f).ExteriorSide ell hell word closed :=
    fun z => .inl (.inr z)
  have hj : Function.Injective j := Sum.inl_injective.comp Sum.inr_injective
  have hys' : IsBoundary (exteriorWalkFrozen n w d ell hell word closed c hc f).next
      (ys.map j) := hys.map j hj (fun _ => rfl)
  obtain ⟨zs,hzs,hzm,hmap⟩ := hm.pullback_boundary (⟨x,hxF⟩ : P.FrozenDart) hys'
    (by change P.index x ∈ ys.map j; rw [hx]; exact List.mem_map_of_mem hmem)
  have hlabel : (zs.map Subtype.val).map
        ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index) =
      ys.map (frozenBoundary n w d).sideLabel := by
    have hh := congrArg
      (List.map (exteriorWalkTarget n w d ell hell word closed c hc f).label) hmap
    simp only [List.map_map] at hh ⊢
    convert hh using 1
    congr 1
    apply List.map_congr_left
    intro z hz
    rfl
  refine ⟨zs.map Subtype.val,hzs.map Subtype.val Subtype.val_injective (fun _ => rfl),
    List.mem_map_of_mem hzm,k,by simpa using hk,?_⟩
  rw [hlabel]
  exact hfill

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeDegree.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
namespace PolygonTarget.Boundary
variable {C L V : Type*} (B : Boundary C L V)

/-- The two orientations have exactly the same indexed perimeter. -/
lemma oriented_boundary (s : B.Side) :
    ∃ ys : List B.Side, IsBoundary B.next ys ∧ s ∈ ys ∧ ys.length = B.size s.1 := by
  rcases s with ⟨c,b,i⟩
  cases b with
  | true =>
    refine ⟨B.positiveSides c,B.positiveSides_boundary c,?_,?_⟩
    · exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    · simp only [positiveSides,List.length_map,List.length_finRange]
  | false =>
    have hp := B.positiveSides_boundary c
    have hh : IsBoundary B.next ((B.positiveSides c).reverse.map B.opposite) := by
      apply hp.reverse.map B.opposite B.opposite.injective
      intro s
      simpa only [Perm.inv_def,Equiv.apply_symm_apply] using
        (congrArg B.next (B.reverse_next (B.next⁻¹ s))).symm
    refine ⟨(B.positiveSides c).reverse.map B.opposite,hh,?_,?_⟩
    · apply List.mem_map.mpr
      refine ⟨⟨c,true,i⟩,List.mem_reverse.mpr ?_,rfl⟩
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    · simp only [List.length_map,List.length_reverse,positiveSides,List.length_finRange]
end PolygonTarget.Boundary

namespace WalkPicture
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A] [DecidableEq S]
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T) {B : FrozenTarget T}

lemma FrozenMapped.face_card (hm : P.FrozenMapped B) (x : P.FrozenDart)
    (ys : List S) (hy : IsBoundary B.next ys) (hx : P.index x.val ∈ ys) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x.val y} = ys.length := by
  obtain ⟨zs,hzs,hzm,hmap⟩ := hm.pullback_boundary x hy hx
  have hb : IsBoundary P.pairing.face (zs.map Subtype.val) :=
    hzs.map Subtype.val Subtype.val_injective (fun _ => rfl)
  rw [← hb.length_eq_card (List.mem_map_of_mem hzm),List.length_map]
  simpa only [List.length_map] using congrArg List.length hmap
end WalkPicture
end HyperbolicObstruction.PictureSwitch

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
variable (P : WalkPicture.{0} (exteriorWalkTarget n w d ell hell word closed c hc f))

lemma exterior_top_degree (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart)
    (hx : P.index x = .inl (.inl (a,e))) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y} ≤ 15 := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let j : I → MacroGraph.graph.Dart := fun y =>
    (exterior_same_top n w d ell hell word closed c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (.inl (a,j y)) :=
    (exterior_same_top n w d ell hell word closed c hc f P hx y.property).choose_spec
  let q : Perm I := P.pairing.face.subtypePerm (fun _ => sameCycle_apply_right)
  have hfree (y : I) : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind (P.index y.val)) = true := by
    rw [hj]; rfl
  apply macro_parametrization_card q j
  · intro y
    have h := P.closed y.val
    change (exteriorWalkTarget n w d ell hell word closed c hc f).front
      (P.index (q y).val) = (exteriorWalkTarget n w d ell hell word closed c hc f).back
        (P.index y.val) at h
    rw [hj,hj] at h
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj h))
  · intro i k hik
    apply Subtype.ext
    apply P.simple_front hs (hfree i) (i.property.symm.trans k.property)
    rw [hj,hj]
    exact congrArg Sum.inl (congrArg Sum.inl (Prod.ext rfl hik))
  · intro y he
    exact hb y.val (hfree y) (congrArg Subtype.val he)

lemma exterior_frozen_degree
    (hm : P.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f))
    (x : P.Dart) (s : (frozenBoundary n w d).Side)
    (hx : P.index x = .inl (.inr s)) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y} ≤ 6 := by
  obtain ⟨ys,hys,hmem,hlen⟩ := (frozenBoundary n w d).oriented_boundary s
  have hxF : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind (P.index x)) = false := by
    rw [hx]; rfl
  let j : (frozenBoundary n w d).Side →
      WalkStep n w d ⊕ (walkTarget n w d c hc f).ExteriorSide ell hell word closed :=
    fun z => .inl (.inr z)
  have hj : Function.Injective j := Sum.inl_injective.comp Sum.inr_injective
  have hys' : IsBoundary (exteriorWalkFrozen n w d ell hell word closed c hc f).next
      (ys.map j) := hys.map j hj (fun _ => rfl)
  have hh := hm.face_card P (⟨x,hxF⟩ : P.FrozenDart) (ys.map j) hys'
    (by change P.index x ∈ ys.map j; rw [hx]; exact List.mem_map_of_mem hmem)
  rw [List.length_map,hlen] at hh
  rw [hh]
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a) <;> norm_num [frozenBoundary,frozenCell,size]

/-- The actual interior dual multigraph of a protected normal disk has the
source's uniform bound15. The arbitrary exterior degree is not bounded. -/
theorem exterior_interior_degree (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f))
    (x : P.Dart)
    (hx : ¬ (walkTarget n w d c hc f).isExterior ell hell word closed (P.index x)) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y} ≤ 15 := by
  cases hi : P.index x with
  | inl s =>
    cases s with
    | inl s => exact exterior_top_degree n w d ell hell word closed c hc f P hs hb x s.1 s.2 hi
    | inr s => exact (exterior_frozen_degree n w d ell hell word closed c hc f P hm x s hi).trans (by decide)
  | inr s => rw [hi] at hx; exact False.elim (hx trivial)

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeApexLocal.lean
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
abbrev target := exteriorWalkTarget n w d ell hell (letterDart n w ∘ word)
  (letterWordClosed n w ell word) c hc f
abbrev frozen := exteriorWalkFrozen n w d ell hell (letterDart n w ∘ word)
  (letterWordClosed n w ell word) c hc f
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

lemma start_link_constant {x y : P.Dart} (h : P.pairing.vertex.SameCycle x y) :
    start n w ((target n w d ell hell word c hc f).label (P.index x)) = start n w ((target n w d ell hell word c hc f).label (P.index y)) := by
  exact (sameCycle_le_of_apply
    (s := Setoid.ker (fun x => start n w ((target n w d ell hell word c hc f).label (P.index x))))
    (fun x => (P.respects.1 x).symm)) h

lemma apex_interior (x : P.Dart)
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) :
    ∃ s, P.index x = .inl s := by
  cases hx : P.index x with
  | inl s => exact ⟨s,rfl⟩
  | inr s =>
    rcases s with ⟨a,o,i⟩
    rw [hx] at ha
    cases o <;> change false = true at ha <;> cases ha

lemma index_edge_previous (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) (x : P.Dart)
    (hy : (target n w d ell hell word c hc f).free ((target n w d ell hell word c hc f).kind (P.index (P.pairing.vertex x))) = false) :
    P.index (P.pairing.edge x) = (frozen n w d ell hell word c hc f).next⁻¹ (P.index (P.pairing.vertex x)) := by
  have he : (target n w d ell hell word c hc f).free ((target n w d ell hell word c hc f).kind (P.index (P.pairing.edge x))) = false := by
    have hk := P.kind (P.pairing.edge x)
    change (target n w d ell hell word c hc f).kind (P.index (P.pairing.vertex x)) = (target n w d ell hell word c hc f).kind (P.index (P.pairing.edge x)) at hk
    rw [← hk]; exact hy
  apply (frozen n w d ell hell word c hc f).next.injective
  simp only [Perm.inv_def,apply_symm_apply]
  exact (hm.commute ⟨P.pairing.edge x,he⟩).symm

lemma corner_previous (g : FanTriangle n w) (o : Bool) :
    rev n w ((target n w d ell hell word c hc f).label ((frozen n w d ell hell word c hc f).next⁻¹ (.inl (frozenCorner n w d g o)))) = cornerIn n w g o := by
  cases o <;> rfl
lemma corner_reverse (g : FanTriangle n w) (o : Bool) :
    (frozen n w d ell hell word c hc f).next⁻¹ (.inl (frozenCorner n w d g (!o))) = (target n w d ell hell word c hc f).opposite (.inl (frozenCorner n w d g o)) := by
  cases o <;> rfl
lemma corner_label (g : FanTriangle n w) (o : Bool) :
    (target n w d ell hell word c hc f).label (.inl (frozenCorner n w d g o)) = cornerOut n w g o := by
  cases o <;> rfl

lemma corner_ports (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) {x : P.Dart}
    {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o))
    (hy : P.index (P.pairing.vertex x) = .inl (frozenCorner n w d h p)) :
    cornerOut n w g o = cornerIn n w h p := by
  have he : (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) := P.paired x
  rw [index_edge_previous n w d ell hell word c hc f P hm x (by rw [hy]; rfl),hy,hx,
    corner_label] at he
  have hh := congrArg (rev n w) he
  rw [corner_previous,rev_rev] at hh
  exact hh.symm

lemma corner_no_two_step (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) (hred : P.FullyReduced) {x : P.Dart}
    {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o))
    (hy : P.index (P.pairing.vertex x) = .inl (frozenCorner n w d h p)) :
    P.pairing.vertex (P.pairing.vertex x) ≠ x := by
  intro hh
  have hxy := corner_ports n w d ell hell word c hc f P hm hx hy
  have hyx := corner_ports n w d ell hell word c hc f P hm hy (by rw [hh]; exact hx)
  obtain ⟨rfl,rfl⟩ := reverse_corner_unique n w hxy hyx.symm
  apply hred x
  rw [index_edge_previous n w d ell hell word c hc f P hm x (by rw [hy]; rfl),hy,hx,corner_reverse]

lemma fan_corner {x : P.Dart} {g : FanTriangle n w} {o : Bool} {i : Fin 3}
    (hx : P.index x = .inl (.inr ⟨.inl g,o,i⟩))
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) :
    P.index x = .inl (frozenCorner n w d g o) := by
  rw [hx]
  have hh := apex_side_corner n w d g o i (by rw [hx] at ha; exact ha)
  cases o <;> fin_cases i <;> first | rfl | cases hh

lemma apex_cases (x : P.Dart)
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) :
    (∃ a e, P.index x = .inl (.inl (a,e))) ∨
      ∃ g o, P.index x = .inl (frozenCorner n w d g o) := by
  obtain ⟨s,hx⟩ := apex_interior n w d ell hell word c hc f P x ha
  cases s with
  | inl s => exact Or.inl ⟨s.1,s.2,hx⟩
  | inr s =>
    rcases s with ⟨g,o,i⟩
    rcases g with g | (s | z)
    · exact Or.inr ⟨g,o,fan_corner n w d ell hell word c hc f P hx ha⟩
    · exfalso
      change Fin 4 at i
      rw [hx] at ha
      cases o with
      | false =>
        change isApex n w (start n w (rev n w (squareSide n w s i))) = true at ha
        rw [squareSide_end] at ha
        cases ha
      | true =>
        change isApex n w (start n w (squareSide n w s i)) = true at ha
        rw [squareSide_start] at ha
        cases ha
    · exfalso
      change Fin 6 at i
      rw [hx] at ha
      cases o with
      | false =>
        change isApex n w (start n w (rev n w (letterDart n w (z.val i)))) = true at ha
        rw [rev_letter,start_letter] at ha
        cases ha
      | true =>
        change isApex n w (start n w (letterDart n w (z.val i))) = true at ha
        rw [start_letter] at ha
        cases ha

lemma top_adjacent_different (hred : P.FullyReduced) {x : P.Dart}
    {a b : Top n w} {e k : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (.inl (a,e)))
    (hy : P.index (P.pairing.vertex x) = .inl (.inl (b,k)))
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) : a ≠ b := by
  intro hab; subst b
  obtain ⟨j,hj⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) c hc f P hy
    ((SameCycle.rfl (f := P.pairing.face) (x := P.pairing.edge x)).apply_left)
  have hpair := P.paired x
  change (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) at hpair
  rw [hj,hx] at hpair
  change macroStep n w a j.adj = rev n w (macroStep n w a e.adj) at hpair
  have hj' : macroStep n w a j.symm.adj = macroStep n w a e.adj := by
    exact (macroStep_reverse n w a j.adj).trans
      ((congrArg (rev n w) hpair).trans (rev_rev n w _))
  have he : e = j.symm := macroStep_radial_injective n w a e j.symm
    (by rw [hx] at ha; exact ha) hj'.symm
  have hje : j = e.symm := by rw [he]; rfl
  apply hred x
  rw [hj,hx,hje]
  rfl

lemma top_unique_turn (hs : P.Simple) {x y : P.Dart} {a : Top n w}
    {e : MacroGraph.graph.Dart} (hx : P.index x = .inl (.inl (a,e)))
    (hxy : P.pairing.face.SameCycle x y) (b : Fan n w)
    (hax : start n w ((target n w d ell hell word c hc f).label (P.index x)) = .inr b)
    (hay : start n w ((target n w d ell hell word c hc f).label (P.index y)) = .inr b) : x = y := by
  obtain ⟨k,hk⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) c hc f P hx hxy
  rw [hx] at hax
  rw [hk] at hay
  change start n w (macroStep n w a e.adj) = .inr b at hax
  change start n w (macroStep n w a k.adj) = .inr b at hay
  have hax := (macroStep_start n w a e.adj).symm.trans hax
  have hay := (macroStep_start n w a k.adj).symm.trans hay
  have he : e.fst = k.fst := (macroVertex_at_apex n w a e.fst b hax).trans
    (macroVertex_at_apex n w a k.fst b hay).symm
  apply P.simple_front hs (by rw [hx]; rfl) hxy
  rw [hx,hk]
  exact congrArg Sum.inl (congrArg Sum.inl (Prod.ext rfl he))

lemma apex_no_fixed (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) (hred : P.FullyReduced) (x : P.Dart)
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) :
    P.pairing.vertex x ≠ x := by
  intro he
  rcases apex_cases n w d ell hell word c hc f P x ha with ⟨a,e,hx⟩ | ⟨g,o,hx⟩
  · exact top_adjacent_different n w d ell hell word c hc f P hred hx (by rw [he]; exact hx) ha rfl
  · have hports := corner_ports n w d ell hell word c hc f P hm hx (by rw [he]; exact hx)
    exact corner_bipartite n w g o (congrArg (dartPart n w) hports)

lemma link_card (hrad : P.RadialInjective (isApex n w)) (a : P.Dart) (b : Fan n w)
    (ha : start n w ((target n w d ell hell word c hc f).label (P.index a)) = .inr b) :
    Fintype.card {x : P.Dart // P.pairing.vertex.SameCycle a x} ≤ 5 := by
  let j : {x : P.Dart // P.pairing.vertex.SameCycle a x} → Outgoing n w b := fun x =>
    ⟨(target n w d ell hell word c hc f).label (P.index x.val),(start_link_constant n w d ell hell word c hc f P x.property).symm.trans ha⟩
  have hj : Function.Injective j := by
    intro x y hxy
    apply Subtype.ext
    apply hrad x.val y.val
    · change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x.val))) = true
      rw [← start_link_constant n w d ell hell word c hc f P x.property,ha]; rfl
    · exact x.property.symm.trans y.property
    · exact congrArg Subtype.val hxy
  exact (Fintype.card_le_of_injective j hj).trans (card_outgoing n w b)

lemma vertex_inverse (x : P.Dart) :
    P.pairing.vertex⁻¹ x = P.pairing.edge (P.pairing.face⁻¹ x) := by
  apply P.pairing.vertex.injective
  rw [Perm.inv_def,apply_symm_apply]
  change x = P.pairing.face (P.pairing.edge (P.pairing.edge (P.pairing.face⁻¹ x)))
  rw [P.pairing.edge_edge,Perm.inv_def,apply_symm_apply]

lemma corner_incoming (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o)) :
    (target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x)) = cornerIn n w g o := by
  rw [vertex_inverse]
  have hh := P.paired (P.pairing.face⁻¹ x)
  change (target n w d ell hell word c hc f).label (P.index (P.pairing.edge (P.pairing.face⁻¹ x))) =
    rev n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.face⁻¹ x))) at hh
  rw [hh,P.frozen_previous_index (frozen n w d ell hell word c hc f) hm (by rw [hx]; rfl),hx,corner_previous]

lemma triangle_bipartite (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o)) :
    dartPart n w ((target n w d ell hell word c hc f).label (P.index x)) ≠
      dartPart n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x))) := by
  rw [corner_incoming n w d ell hell word c hc f P hm hx,hx,corner_label]
  exact corner_bipartite n w g o

lemma triangle_inverse_no_two (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) {x : P.Dart} {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o))
    (hy : P.index (P.pairing.vertex⁻¹ x) = .inl (frozenCorner n w d h p)) :
    P.pairing.vertex⁻¹ (P.pairing.vertex⁻¹ x) ≠ x := by
  intro he
  have hn := corner_no_two_step n w d ell hell word c hc f P hm hred hy
    (by rw [Perm.inv_def,apply_symm_apply]; exact hx)
  rw [Perm.inv_def,apply_symm_apply] at hn
  have hh := congrArg P.pairing.vertex he
  simp only [Perm.inv_def,apply_symm_apply] at hh
  exact hn hh.symm

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeFrozenSide.lean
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

lemma frozen_side_exists (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x : P.Dart} {k : FrozenCell n w d} {o : Bool} {i : Fin ((frozenBoundary n w d).size k)}
    (hx : P.index x = .inl (.inr ⟨k,o,i⟩)) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ y, P.pairing.face.SameCycle x y ∧ P.index y = .inl (.inr ⟨k,o,j⟩) := by
  let x' : P.FrozenDart := ⟨x,by rw [hx]; rfl⟩
  have hh : (frozen n w d ell hell word c hc f).next.SameCycle (P.index x) (.inl (.inr ⟨k,o,j⟩)) := by
    rw [hx]
    apply semiconj_perm_sameCycle (f := (frozenBoundary n w d).next)
      (j := Sum.inl ∘ Sum.inr) (fun s => rfl) ((frozenBoundary n w d).side_sameCycle k o i j)
  obtain ⟨y,hy,he⟩ := hm.orbit_surjective x' hh
  exact ⟨y.val,sameCycle_subtypePerm.mp hy,he⟩

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeRawPosition.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)

/-- The outside has no occurrence position. Its letters are genuine boundary
penalties, and cannot be silently identified with a random row field. -/
def stepPosition : WalkStep n w d ⊕ (walkTarget n w d c hc f).ExteriorSide ell hell
    (letterDart n w ∘ word) (letterWordClosed n w ell word) → Option (RawPosition n w d)
  | .inl s => some (rawPosition n w d s)
  | .inr _ => none

variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

lemma stepPosition_some {x : P.Dart} {p : RawPosition n w d}
    (hp : stepPosition n w d ell hell word c hc f (P.index x) = some p) :
    ∃ s, P.index x = .inl s ∧ rawPosition n w d s = p := by
  cases hi : P.index x with
  | inl s => exact ⟨s,rfl,Option.some.inj (by rw [hi] at hp; exact hp)⟩
  | inr s => rw [hi] at hp; cases hp

lemma raw_position_once_per_face (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x y : P.Dart} {p : RawPosition n w d} (hxy : P.pairing.face.SameCycle x y)
    (hx : isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true)
    (hy : isLetter n w ((target n w d ell hell word c hc f).label (P.index y)) = true)
    (hpx : stepPosition n w d ell hell word c hc f (P.index x) = some p)
    (hpy : stepPosition n w d ell hell word c hc f (P.index y) = some p) : x = y := by
  obtain ⟨s,hxs,hps⟩ := stepPosition_some n w d ell hell word c hc f P hpx
  obtain ⟨t,hyt,hpt⟩ := stepPosition_some n w d ell hell word c hc f P hpy
  rw [hxs] at hx; rw [hyt] at hy
  have hcx := raw_step_cases n w d s hx
  have hcy := raw_step_cases n w d t hy
  rw [hps] at hcx; rw [hpt] at hcy
  rcases hcx with hcx | hcx <;> rcases hcy with hcy | hcy
  · exact P.normalized_index_inj hs _ hm hxy (by rw [hxs,hyt,hcx,hcy])
  · exact False.elim (P.normalized_sameface_not_opposite hs hb _ hm hxy (by
      rw [hxs,hyt,hcx,hcy]; rfl))
  · exact False.elim (P.normalized_sameface_not_opposite hs hb _ hm hxy.symm (by
      rw [hxs,hyt,hcx,hcy]; rfl))
  · exact P.normalized_index_inj hs _ hm hxy (by rw [hxs,hyt,hcx,hcy])

lemma contact_position_different (hred : P.FullyReduced) {x : P.Dart}
    {p : RawPosition n w d}
    (hx : isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true)
    (hpx : stepPosition n w d ell hell word c hc f (P.index x) = some p)
    (hpy : stepPosition n w d ell hell word c hc f (P.index (P.pairing.edge x)) = some p) : False := by
  obtain ⟨s,hxs,hps⟩ := stepPosition_some n w d ell hell word c hc f P hpx
  obtain ⟨t,hyt,hpt⟩ := stepPosition_some n w d ell hell word c hc f P hpy
  have he := P.paired x
  rw [hxs,hyt] at he
  change walkLabel n w d t = rev n w (walkLabel n w d s) at he
  rw [hxs] at hx
  have ht : isLetter n w (walkLabel n w d t) = true := by rw [he]; exact hx
  have hp := raw_position_reverse n w d hx ht (hps.trans hpt.symm) he
  apply hred x
  rw [hxs,hyt,hp]
  rfl

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeFanCapacity.lean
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

lemma frozenCorner_start (g : FanTriangle n w) (o : Bool) :
    start n w ((target n w d ell hell word c hc f).label (.inl (frozenCorner n w d g o))) = .inr g.1 := by
  rw [corner_label]
  cases o <;> rfl

/-- The same indexed fan field occurs at most once at one normalized apex
instance, INCLUDING opposite triangle orientations. Opposite orientations
would force a canceling two-step vertex link. -/
lemma fan_field_once (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))
    {x y : P.Dart} {g : FanTriangle n w} {o p : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o))
    (hy : P.index y = .inl (frozenCorner n w d g p))
    (hxy : P.pairing.vertex.SameCycle x y) : x = y := by
  have hax : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true := by
    rw [hx,frozenCorner_start]; rfl
  by_cases hop : o = p
  · apply hrad x y hax hxy
    rw [hx,hy,hop]
  · have hprev : ∀ z : P.Dart, P.pairing.vertex.SameCycle (P.pairing.vertex⁻¹ z) z :=
      fun z => sameCycle_inv.mp (SameCycle.rfl (x := z)).apply_left
    have hp : p = !o := by cases o <;> cases p <;> simp_all
    have h1 : P.pairing.vertex⁻¹ x = y := by
      refine hrad _ _ ?_ ((hprev x).trans hxy) ?_
      · change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x)))) = true
        rw [start_link_constant n w d ell hell word c hc f P (hprev x)]
        exact hax
      · rw [corner_incoming n w d ell hell word c hc f P hm hx,hy,corner_label,hp]
        cases o <;> rfl
    have h2 : P.pairing.vertex⁻¹ y = x := by
      refine hrad _ _ ?_ ((hprev y).trans hxy.symm) ?_
      · change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ y)))) = true
        rw [start_link_constant n w d ell hell word c hc f P ((hprev y).trans hxy.symm)]
        exact hax
      · rw [corner_incoming n w d ell hell word c hc f P hm hy,hx,corner_label,hp]
        cases o <;> rfl
    exact False.elim (triangle_inverse_no_two n w d ell hell word c hc f P hm hred hx
      (by rw [h1]; exact hy) (by rw [h1,h2]))

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeExceptional.lean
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

lemma exceptional_next (hs : P.Simple) (hb : P.NoBigon)
    {x : P.Dart} {a : Top n w} (hx : P.index x = .inl (.inl (a,exceptionalMacro))) :
    P.index (P.pairing.face x) = .inl (.inl (a,looseMacro)) := by
  obtain ⟨e,he⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx (SameCycle.rfl.apply_right)
  have hh := P.closed x
  change (target n w d ell hell word c hc f).front (P.index (P.pairing.face x)) = (target n w d ell hell word c hc f).back (P.index x) at hh
  rw [he,hx] at hh
  have hf : e.fst = MacroGraph.exceptional := congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj hh))
  have hn : e ≠ exceptionalMacro.symm := by
    intro hh
    apply P.free_sameface_not_opposite hs hb (x := x) (y := P.pairing.face x) (by rw [hx]; rfl)
      (SameCycle.rfl.apply_right)
    rw [he,hx,hh]; rfl
  rw [he,exceptional_successor e hf hn]

lemma exceptional_previous (hs : P.Simple) (hb : P.NoBigon)
    {x : P.Dart} {a : Top n w} (hx : P.index x = .inl (.inl (a,exceptionalMacro.symm))) :
    P.index (P.pairing.face⁻¹ x) = .inl (.inl (a,looseMacro.symm)) := by
  have hxy : P.pairing.face.SameCycle x (P.pairing.face⁻¹ x) :=
    sameCycle_inv.mp (SameCycle.rfl.apply_right)
  obtain ⟨e,he⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx hxy
  have hh := P.closed (P.pairing.face⁻¹ x)
  rw [Perm.inv_def,apply_symm_apply] at hh
  change (target n w d ell hell word c hc f).front (P.index x) = (target n w d ell hell word c hc f).back (P.index (P.pairing.face⁻¹ x)) at hh
  rw [he,hx] at hh
  have hf : e.snd = MacroGraph.exceptional := (congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj hh))).symm
  have hn : e ≠ exceptionalMacro := by
    intro hh
    apply P.free_sameface_not_opposite hs hb (x := x) (y := P.pairing.face⁻¹ x) (by rw [hx]; rfl) hxy
    rw [he,hx,hh]; rfl
  rw [he,exceptional_predecessor e hf hn]

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeFanLink.lean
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

variable (select : P.Face → Bool) (b : Fan n w)

/-- ALL selected top polygons incident to this fan occurrence, not only those
whose boundary actually visits it. This implements source03's nominal weight. -/
abbrev SelectedTop := {z : P.Face // select z = true ∧ ∃ a : Top n w,
  P.faceKind z = .inl (.inl a) ∧ ∃ i, slot n w a i = b}

/-- Actual source vertices over this fan, represented in the chosen fragment. -/
abbrev ApexInstance := {z : P.Vertex //
  start n w ((target n w d ell hell word c hc f).label (P.index z.out)) = .inr b ∧
    ∃ x, P.vertexClass x = z ∧ select (P.faceClass x) = true}

noncomputable instance : Fintype (SelectedTop n w d ell hell word c hc f P select b) := Fintype.ofFinite _
noncomputable instance : Fintype (ApexInstance n w d ell hell word c hc f P select b) := Fintype.ofFinite _

def selectedOccurrence (F : SelectedTop n w d ell hell word c hc f P select b) : Top n w :=
  F.property.2.choose

lemma selectedOccurrence_kind (F : SelectedTop n w d ell hell word c hc f P select b) :
    P.faceKind F.val = .inl (.inl (selectedOccurrence n w d ell hell word c hc f P select b F)) :=
  F.property.2.choose_spec.1

lemma instance_start (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    start n w ((target n w d ell hell word c hc f).label (P.index x.val)) = .inr b := by
  have hh : P.pairing.vertex.SameCycle z.val.out x.val :=
    P.vertexClass_eq.mp ((P.vertexClass_out _).trans x.property.symm)
  exact (start_link_constant n w d ell hell word c hc f P hh).symm.trans z.property.1

lemma instance_apex (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x.val))) = true := by
  rw [instance_start n w d ell hell word c hc f P select b z x]; rfl

def selectedTopAt (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (hs : select (P.faceClass x.val) = true)
    (ht : ∃ a e, P.index x.val = .inl (.inl (a,e))) : SelectedTop n w d ell hell word c hc f P select b := by
  refine ⟨P.faceClass x.val,hs,?_⟩
  obtain ⟨a,e,hx⟩ := ht
  refine ⟨a,?_,?_⟩
  · change (target n w d ell hell word c hc f).kind (P.index x.val) = .inl (.inl a)
    rw [hx]; rfl
  · apply macroVertex_fan_slot n w b a e.fst
    have hh := instance_start n w d ell hell word c hc f P select b z x
    rw [hx] at hh
    exact (macroStep_start n w a e.adj).symm.trans hh

def fragmentMark (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    FanLink.Mark (SelectedTop n w d ell hell word c hc f P select b) :=
  if hs : select (P.faceClass x.val) = true then
    if ht : ∃ a e, P.index x.val = .inl (.inl (a,e)) then
      .top (selectedTopAt n w d ell hell word c hc f P select b z x hs ht)
    else .triangle
  else .absent

lemma mark_absent (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    fragmentMark n w d ell hell word c hc f P select b z x = .absent ↔ select (P.faceClass x.val) ≠ true := by
  unfold fragmentMark
  split_ifs <;> simp_all

lemma mark_top_face (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (F : SelectedTop n w d ell hell word c hc f P select b)
    (h : fragmentMark n w d ell hell word c hc f P select b z x = .top F) :
    F.val = P.faceClass x.val := by
  unfold fragmentMark at h
  split_ifs at h with hs ht
  exact congrArg Subtype.val (FanLink.Mark.top.inj h).symm

lemma mark_top_index (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (F : SelectedTop n w d ell hell word c hc f P select b)
    (h : fragmentMark n w d ell hell word c hc f P select b z x = .top F) :
    ∃ e, P.index x.val = .inl (.inl (selectedOccurrence n w d ell hell word c hc f P select b F,e)) := by
  have hk := selectedOccurrence_kind n w d ell hell word c hc f P select b F
  rw [mark_top_face n w d ell hell word c hc f P select b z x F h] at hk
  change (target n w d ell hell word c hc f).kind (P.index x.val) = .inl (.inl _) at hk
  cases hx : P.index x.val with
  | inl s =>
    cases s with
    | inl s =>
      rw [hx] at hk
      have ha := Sum.inl.inj (Sum.inl.inj hk)
      exact ⟨s.2,congrArg Sum.inl (congrArg Sum.inl (Prod.ext ha rfl))⟩
    | inr s => rw [hx] at hk; cases hk
  | inr s => rw [hx] at hk; cases hk

lemma mark_triangle_corner (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (h : fragmentMark n w d ell hell word c hc f P select b z x = .triangle) :
    ∃ g o, P.index x.val = .inl (frozenCorner n w d g o) := by
  rcases apex_cases n w d ell hell word c hc f P x.val
    (instance_apex n w d ell hell word c hc f P select b z x) with ⟨a,e,hx⟩ | hh
  · have ht : ∃ a e, P.index x.val = .inl (.inl (a,e)) := ⟨a,e,hx⟩
    unfold fragmentMark at h
    split_ifs at h with hs
  · exact hh

lemma fragment_represented (z : ApexInstance n w d ell hell word c hc f P select b) :
    ∃ x, fragmentMark n w d ell hell word c hc f P select b z x ≠ .absent := by
  obtain ⟨x,hx,hs⟩ := z.property.2
  exact ⟨⟨x,hx⟩,fun h => (mark_absent n w d ell hell word c hc f P select b z ⟨x,hx⟩).mp h hs⟩

lemma fragment_card (hrad : P.RadialInjective (isApex n w))
    (z : ApexInstance n w d ell hell word c hc f P select b) : Fintype.card (P.Link z.val) ≤ 5 := by
  rw [P.link_card]
  exact link_card n w d ell hell word c hc f P hrad z.val.out b z.property.1

lemma fragment_no_fixed (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    P.linkNext z.val x ≠ x := by
  intro he
  have he' := congrArg Subtype.val he
  change P.pairing.vertex⁻¹ x.val = x.val at he'
  have hh := congrArg P.pairing.vertex he'
  simp only [Perm.inv_def,apply_symm_apply] at hh
  exact apex_no_fixed n w d ell hell word c hc f P hm hred x.val
    (instance_apex n w d ell hell word c hc f P select b z x) hh.symm

lemma fragment_bipartite (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (h : fragmentMark n w d ell hell word c hc f P select b z x = .triangle) :
    dartPart n w ((target n w d ell hell word c hc f).label (P.index x.val)) ≠
      dartPart n w ((target n w d ell hell word c hc f).label (P.index (P.linkNext z.val x).val)) := by
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d ell hell word c hc f P select b z x h
  exact triangle_bipartite n w d ell hell word c hc f P hm hx

lemma fragment_no_backtrack (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (hx : fragmentMark n w d ell hell word c hc f P select b z x = .triangle)
    (hy : fragmentMark n w d ell hell word c hc f P select b z (P.linkNext z.val x) = .triangle) :
    P.linkNext z.val (P.linkNext z.val x) ≠ x := by
  obtain ⟨g,o,hg⟩ := mark_triangle_corner n w d ell hell word c hc f P select b z x hx
  obtain ⟨h,p,hh⟩ := mark_triangle_corner n w d ell hell word c hc f P select b z (P.linkNext z.val x) hy
  intro he
  exact triangle_inverse_no_two n w d ell hell word c hc f P hm hred hg hh (congrArg Subtype.val he)

lemma fragment_no_same_side (hred : P.FullyReduced)
    (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (F G : SelectedTop n w d ell hell word c hc f P select b)
    (hx : fragmentMark n w d ell hell word c hc f P select b z x = .top F)
    (hy : fragmentMark n w d ell hell word c hc f P select b z (P.linkNext z.val x) = .top G) :
    selectedOccurrence n w d ell hell word c hc f P select b F ≠ selectedOccurrence n w d ell hell word c hc f P select b G := by
  obtain ⟨e,he⟩ := mark_top_index n w d ell hell word c hc f P select b z x F hx
  obtain ⟨k,hk⟩ := mark_top_index n w d ell hell word c hc f P select b z (P.linkNext z.val x) G hy
  exact Ne.symm (top_adjacent_different n w d ell hell word c hc f P hred hk
    (by simpa only [P.linkNext_val,Perm.inv_def,apply_symm_apply] using he)
    (instance_apex n w d ell hell word c hc f P select b z (P.linkNext z.val x)))

lemma fragment_unique_turn (hs : P.Simple)
    (p q : Σ z : ApexInstance n w d ell hell word c hc f P select b, P.Link z.val)
    (F : SelectedTop n w d ell hell word c hc f P select b)
    (hp : fragmentMark n w d ell hell word c hc f P select b p.1 p.2 = .top F)
    (hq : fragmentMark n w d ell hell word c hc f P select b q.1 q.2 = .top F) : p = q := by
  obtain ⟨e,he⟩ := mark_top_index n w d ell hell word c hc f P select b p.1 p.2 F hp
  have hface := (mark_top_face n w d ell hell word c hc f P select b p.1 p.2 F hp).symm.trans
    (mark_top_face n w d ell hell word c hc f P select b q.1 q.2 F hq)
  have hd := top_unique_turn n w d ell hell word c hc f P hs he (P.faceClass_eq.mp hface) b
    (instance_start n w d ell hell word c hc f P select b p.1 p.2)
    (instance_start n w d ell hell word c hc f P select b q.1 q.2)
  have hz : p.1 = q.1 := Subtype.ext (p.2.property.symm.trans
    ((congrArg P.vertexClass hd).trans q.2.property))
  rcases p with ⟨z,x⟩; rcases q with ⟨y,k⟩
  dsimp at hz hd
  subst y
  exact congrArg (Sigma.mk z) (Subtype.ext hd)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeInstanceAt.lean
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

def apexInstanceAt (b : Fan n w) (x : P.Dart)
    (hs : select (P.faceClass x) = true)
    (hx : start n w ((target n w d ell hell word c hc f).label (P.index x)) = .inr b) :
    ApexInstance n w d ell hell word c hc f P select b :=
  ⟨P.vertexClass x,by
    have hh : P.pairing.vertex.SameCycle (P.vertexClass x).out x :=
      P.vertexClass_eq.mp (P.vertexClass_out _)
    exact (start_link_constant n w d ell hell word c hc f P hh).trans hx,
    x,rfl,hs⟩

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeMultiplicity.lean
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

abbrev RawPositionSide (p : RawPosition n w d) := {x : P.Dart // select (P.faceClass x) = true ∧
  isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true ∧ stepPosition n w d ell hell word c hc f (P.index x) = some p}
noncomputable instance (p : RawPosition n w d) : Fintype (RawPositionSide n w d ell hell word c hc f P select p) :=
  Fintype.ofFinite _

abbrev KindFace (k : WalkKind n w d) := {F : P.Face // select F = true ∧ P.faceKind F = .inl k}
noncomputable instance (k : WalkKind n w d) : Fintype (KindFace n w d ell hell word c hc f P select k) :=
  Fintype.ofFinite _

/-- Top loose fields and every decoration field occur at most once in each
selected source face of that occurrence. -/
lemma raw_multiplicity_le_faces (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) (p : RawPosition n w d) :
    Fintype.card (RawPositionSide n w d ell hell word c hc f P select p) ≤
      Fintype.card (KindFace n w d ell hell word c hc f P select (walkKind n w d (rawRepresentative n w d p))) := by
  let g : RawPositionSide n w d ell hell word c hc f P select p →
      KindFace n w d ell hell word c hc f P select (walkKind n w d (rawRepresentative n w d p)) := fun x =>
    ⟨P.faceClass x.val,x.property.1,by
      obtain ⟨s,hi,hp⟩ := stepPosition_some n w d ell hell word c hc f P x.property.2.2
      change (target n w d ell hell word c hc f).kind (P.index x.val) = _
      rw [hi]
      change Sum.inl (walkKind n w d s) = _
      rw [ConeSkeleton.raw_kind n w d s,hp]⟩
  apply Fintype.card_le_of_injective g
  intro x y h
  apply Subtype.ext
  exact raw_position_once_per_face n w d ell hell word c hc f P hs hb hm
    (P.faceClass_eq.mp (congrArg Subtype.val h)) x.property.2.1 y.property.2.1
    x.property.2.2 y.property.2.2

lemma raw_fan_index {x : P.Dart} {g : FanTriangle n w}
    (hr : isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true)
    (hp : stepPosition n w d ell hell word c hc f (P.index x) = some (.inr (.inl g))) :
    ∃ o, P.index x = .inl (.inr ⟨.inl g,o,(1 : Fin 3)⟩) := by
  obtain ⟨s,he,hp⟩ := stepPosition_some n w d ell hell word c hc f P hp
  rw [he] at hr
  cases s with
  | inl s => cases hp
  | inr s =>
    rcases s with ⟨k,o,i⟩
    rcases k with h | (q | q)
    · have hg : h = g := Sum.inl.inj (Sum.inr.inj hp)
      have hi := fan_letter_index n w d h o i hr
      subst h; subst i
      exact ⟨o,he⟩
    · cases hp
    · cases hp

lemma raw_fan_previous (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = .inl (.inr ⟨.inl g,o,(1 : Fin 3)⟩)) :
    P.index (P.pairing.face⁻¹ x) = .inl (frozenCorner n w d g o) := by
  rw [P.frozen_previous_index (frozen n w d ell hell word c hc f) hm (by rw [hx]; rfl),hx]
  cases o <;> rfl

lemma raw_fan_previous_start (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (g : FanTriangle n w) (x : RawPositionSide n w d ell hell word c hc f P select (.inr (.inl g))) :
    start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.face⁻¹ x.val))) = .inr g.1 := by
  obtain ⟨o,ho⟩ := raw_fan_index n w d ell hell word c hc f P x.property.2.1 x.property.2.2
  rw [raw_fan_previous n w d ell hell word c hc f P hm ho,frozenCorner_start]

/-- A fan field's selected copies inject into the ACTUAL represented apex
instances, not into an assumed nominal collection of links. -/
lemma raw_fan_multiplicity_le (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (g : FanTriangle n w) :
    Fintype.card (RawPositionSide n w d ell hell word c hc f P select (.inr (.inl g))) ≤
      Fintype.card (ApexInstance n w d ell hell word c hc f P select g.1) := by
  let j : RawPositionSide n w d ell hell word c hc f P select (.inr (.inl g)) →
      ApexInstance n w d ell hell word c hc f P select g.1 := fun x =>
    apexInstanceAt n w d ell hell word c hc f P select g.1 (P.pairing.face⁻¹ x.val)
      (by rw [P.faceClass_previous]; exact x.property.1)
      (raw_fan_previous_start n w d ell hell word c hc f P select hm g x)
  apply Fintype.card_le_of_injective j
  intro x y h
  obtain ⟨o,ho⟩ := raw_fan_index n w d ell hell word c hc f P x.property.2.1 x.property.2.2
  obtain ⟨p,hp⟩ := raw_fan_index n w d ell hell word c hc f P y.property.2.1 y.property.2.2
  have hv : P.vertexClass (P.pairing.face⁻¹ x.val) = P.vertexClass (P.pairing.face⁻¹ y.val) :=
    congrArg Subtype.val h
  have hh := fan_field_once n w d ell hell word c hc f P hm hred hrad
    (raw_fan_previous n w d ell hell word c hc f P hm ho) (raw_fan_previous n w d ell hell word c hc f P hm hp)
    (P.vertexClass_eq.mp hv)
  exact Subtype.ext ((P.pairing.face⁻¹).injective hh)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RelativeFaceSide.lean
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
variable (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))

include hm in
lemma frozenFaceSide_exists (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ y, P.faceClass y = F.val ∧ ∃ o, P.index y = .inl (.inr ⟨k,o,j⟩) := by
  have ho := P.faceClass_out F.val
  have hk : (target n w d ell hell word c hc f).kind (P.index F.val.out) = .inl (.inr k) := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [ho]
    exact F.property.2
  obtain ⟨o,i,hi⟩ : ∃ (o : Bool) (i : Fin ((frozenBoundary n w d).size k)),
      P.index F.val.out = .inl (.inr ⟨k,o,i⟩) := by
    cases h : P.index F.val.out with
    | inl s =>
      cases s with
      | inl a => rw [h] at hk; cases hk
      | inr s =>
        rcases s with ⟨k',o,i⟩
        rw [h] at hk
        have hh : k' = k := Sum.inr.inj (Sum.inl.inj hk)
        subst k'
        exact ⟨o,i,rfl⟩
    | inr s => rw [h] at hk; cases hk

  obtain ⟨y,hy,he⟩ := frozen_side_exists n w d ell hell word c hc f P hm hi j
  exact ⟨y,((P.faceClass_eq).mpr hy).symm.trans ho,o,he⟩

def frozenFaceDart (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) : P.Dart :=
  (frozenFaceSide_exists n w d ell hell word c hc f P select hm k F j).choose
lemma frozenFaceDart_face (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    P.faceClass (frozenFaceDart n w d ell hell word c hc f P select hm k F j) = F.val :=
  (frozenFaceSide_exists n w d ell hell word c hc f P select hm k F j).choose_spec.1
lemma frozenFaceDart_index (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ o, P.index (frozenFaceDart n w d ell hell word c hc f P select hm k F j) = .inl (.inr ⟨k,o,j⟩) :=
  (frozenFaceSide_exists n w d ell hell word c hc f P select hm k F j).choose_spec.2
lemma frozenFaceDart_selected (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    select (P.faceClass (frozenFaceDart n w d ell hell word c hc f P select hm k F j)) = true := by
  rw [frozenFaceDart_face]
  exact F.property.1

lemma frozenFaceDart_injective (k : FrozenCell n w d) : Function.Injective
    (fun p : KindFace n w d ell hell word c hc f P select (.inr k) × Fin ((frozenBoundary n w d).size k) =>
      frozenFaceDart n w d ell hell word c hc f P select hm k p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    have hf := congrArg P.faceClass h
    simpa only [frozenFaceDart_face] using hf
  · obtain ⟨o,ho⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm k p.1 p.2
    obtain ⟨o',ho'⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm k q.1 q.2
    have hh := congrArg P.index h
    rw [ho,ho'] at hh
    have he : (o, p.2) = (o', q.2) := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inl.inj hh))).2
    exact congrArg (fun t : Bool × Fin ((frozenBoundary n w d).size k) => t.2) he

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end

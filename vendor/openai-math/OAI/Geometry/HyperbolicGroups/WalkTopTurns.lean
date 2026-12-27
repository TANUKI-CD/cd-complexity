-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.Fragment
import OAI.Geometry.HyperbolicGroups.ConeMappedWalk
import OAI.Geometry.HyperbolicGroups.ExteriorTarget
import OAI.Geometry.HyperbolicGroups.GraphGroupWalk
import OAI.Geometry.HyperbolicGroups.IndexedPayment
import OAI.Geometry.HyperbolicGroups.WalkClasses

-- OAI/Geometry/HyperbolicGroups/ConeFullNormal.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

/-- Full actual mixed-cell normal form, with literal complete frozen face
maps as the only raw indexing condition. Every finite genus-zero input is
normalized by the checked surgeries, without assuming any fan link data,
contact bound, or filling estimate. -/
theorem normalizedPicture (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f)) :
    ∃ Q : WalkPicture.{u} (walkTarget n w d c hc f),
      Nonempty (P.Survives Q) ∧ Q.FrozenMapped (walkFrozenTarget n w d c hc f) ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective (isApex n w) ∧
      Q.chain = P.chain ∧
      ∀ (hs : Q.Simple) (hb : Q.NoBigon) (x : Q.Dart) (a : Top n w)
        (e : MacroGraph.graph.Dart) (hx : Q.index x = .inl (a,e)),
        Fintype.card {y : Q.Dart // Q.pairing.face.SameCycle x y} ≤ 15 ∧
          3 ≤ (mappedMacroPolygon n w d c hc f Q hs hb x a e hx).points.card := by
  obtain ⟨Q,hr,hm,hs,hb,hred,hrad,hchain⟩ := P.normalize_full
    (walkFrozenTarget n w d c hc f) hm (isApex n w)
    (fun s => radial n w (walkLabel n w d s))
  refine ⟨Q,hr,hm,hs,hb,hred,hrad,hchain,?_⟩
  intro hs hb x a e hx
  let B := mappedMacroPolygon n w d c hc f Q hs hb x a e hx
  constructor
  · exact B.perimeter_le
  · apply B.points_ge
    change 0 < Fintype.card {y : Q.Dart // Q.pairing.face.SameCycle x y}
    exact Fintype.card_pos_iff.mpr ⟨⟨x,SameCycle.rfl⟩⟩
end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WalkRawPosition.lean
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

def isLetter (l : Dart n w) : Bool := match l.1 with | .inl _ => true | .inr _ => false

/-- Indexed positions, NOT generator labels. Two fields carrying an equal
numerical letter remain distinct positions. -/
abbrev RawPosition := Top n w ⊕ (FanTriangle n w ⊕ ((Square n w × Fin 4) ⊕ (Six n d × Fin 6)))

def rawPosition : WalkStep n w d → RawPosition n w d
  | .inl s => .inl s.1
  | .inr ⟨.inl g,_,_⟩ => .inr (.inl g)
  | .inr ⟨.inr (.inl s),_,i⟩ => .inr (.inr (.inl (s,i)))
  | .inr ⟨.inr (.inr s),_,i⟩ => .inr (.inr (.inr (s,i)))

def looseMacro : MacroGraph.graph.Dart :=
  ⟨(MacroGraph.exceptional,MacroGraph.line 4),rfl⟩

def rawRepresentative : RawPosition n w d → WalkStep n w d
  | .inl a => .inl (a,looseMacro)
  | .inr (.inl g) => .inr ⟨.inl g,true,(1 : Fin 3)⟩
  | .inr (.inr (.inl p)) => .inr ⟨.inr (.inl p.1),true,p.2⟩
  | .inr (.inr (.inr p)) => .inr ⟨.inr (.inr p.1),true,p.2⟩

lemma macro_letter_cases (a : Top n w) (e : MacroGraph.graph.Dart)
    (hr : isLetter n w (macroStep n w a e.adj) = true) :
    e = looseMacro ∨ e = looseMacro.symm := by
  rcases e with ⟨⟨u,v⟩,h⟩
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · cases h
  · cases hr
  · have hi : i = 3 := h
    subst i
    cases hr
  · cases hr
  · cases h
  · have hl : l = 4 := h
    subst l
    exact Or.inr rfl
  · have hj : j = 3 := h
    subst j
    cases hr
  · have hm : m = 4 := h
    subst m
    exact Or.inl rfl
  · cases h

lemma fan_letter_index (g : FanTriangle n w) (o : Bool) (i : Fin 3)
    (hr : isLetter n w (walkLabel n w d (.inr ⟨.inl g,o,i⟩)) = true) : i = 1 := by
  cases o <;> fin_cases i
  · cases hr
  · rfl
  · cases hr
  · cases hr
  · rfl
  · cases hr

lemma walkOpposite_twice (s : WalkStep n w d) :
    walkOpposite n w d (walkOpposite n w d s) = s := by
  rcases s with s | ⟨c,o,i⟩
  · rfl
  · cases o <;> rfl

lemma raw_step_cases (s : WalkStep n w d) (hr : isLetter n w (walkLabel n w d s) = true) :
    s = rawRepresentative n w d (rawPosition n w d s) ∨
      s = walkOpposite n w d (rawRepresentative n w d (rawPosition n w d s)) := by
  rcases s with ⟨a,e⟩ | ⟨g,o,i⟩
  · rcases macro_letter_cases n w a e hr with he | he
    · subst e; exact Or.inl rfl
    · subst e; exact Or.inr rfl
  · rcases g with g | (q | q)
    · have hi := fan_letter_index n w d g o i hr
      subst i
      cases o
      · exact Or.inr rfl
      · exact Or.inl rfl
    · cases o
      · exact Or.inr rfl
      · exact Or.inl rfl
    · cases o
      · exact Or.inr rfl
      · exact Or.inl rfl

lemma rev_ne (l : Dart n w) : rev n w l ≠ l := by
  intro h
  have hh := congrArg Prod.snd h
  cases hc : l.2 <;> simp [rev,hc] at hh

/-- Reversed label sides at the SAME indexed position are literally opposite
indexed steps. This excludes indexed loops in the coincidence-contact graph. -/
lemma raw_position_reverse {s t : WalkStep n w d}
    (hs : isLetter n w (walkLabel n w d s) = true)
    (ht : isLetter n w (walkLabel n w d t) = true)
    (hp : rawPosition n w d s = rawPosition n w d t)
    (he : walkLabel n w d t = rev n w (walkLabel n w d s)) :
    t = walkOpposite n w d s := by
  have hc := raw_step_cases n w d s hs
  have hd := raw_step_cases n w d t ht
  rw [← hp] at hd
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · rw [hc,hd] at he
    exact False.elim (rev_ne n w _ he.symm)
  · rw [hc,hd]
  · rw [hc,hd,walkOpposite_twice]
  · rw [hc,hd] at he
    exact False.elim (rev_ne n w _ he.symm)

universe u
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma contact_different (hred : P.FullyReduced) (x : P.Dart)
    (hx : isLetter n w (walkLabel n w d (P.index x)) = true) :
    rawPosition n w d (P.index x) ≠ rawPosition n w d (P.index (P.pairing.edge x)) := by
  intro hp
  have he : walkLabel n w d (P.index (P.pairing.edge x)) = rev n w (walkLabel n w d (P.index x)) := P.paired x
  apply hred x
  apply raw_position_reverse n w d hx _ hp he
  rw [he]
  exact hx

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WalkFacePosition.lean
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

lemma free_sameface_not_opposite (hs : P.Simple) (hb : P.NoBigon)
    {x y : P.Dart} (hx : T.free (T.kind (P.index x)) = true)
    (hxy : P.pairing.face.SameCycle x y) : P.index y ≠ T.opposite (P.index x) := by
  intro hop
  have hy : T.free (T.kind (P.index y)) = true := by rw [hop,T.opposite_kind]; exact hx
  have h1 : P.pairing.face x = y := by
    apply P.simple_front hs (P.free_face hx) hxy.apply_left
    rw [hop,T.opposite_front]
    exact P.closed x
  have h2 : P.pairing.face y = x := by
    apply P.simple_front hs (P.free_face hy) hxy.symm.apply_left
    calc
      _ = T.back (P.index y) := P.closed y
      _ = _ := by rw [hop,T.opposite_back]
  exact hb x hx (by rw [h1,h2])

lemma frozen_sameface_not_opposite (B : FrozenTarget T) (hm : P.FrozenMapped B)
    {x y : P.Dart} (hx : T.free (T.kind (P.index x)) = false)
    (hxy : P.pairing.face.SameCycle x y) : P.index y ≠ T.opposite (P.index x) := by
  intro hop
  let x' : P.FrozenDart := ⟨x,hx⟩
  let y' : P.FrozenDart := ⟨y,P.opposite_frozen hx hop⟩
  have hh : P.frozenFace.SameCycle x' y' := hxy.subtypePerm
  have ht := semiconj_perm_sameCycle hm.commute hh
  change B.next.SameCycle (P.index x) (P.index y) at ht
  rw [hop,← B.reverse_eq] at ht
  exact B.opposite_cycle _ ht

lemma normalized_index_inj (hs : P.Simple) (B : FrozenTarget T) (hm : P.FrozenMapped B)
    {x y : P.Dart} (hxy : P.pairing.face.SameCycle x y)
    (he : P.index x = P.index y) : x = y := by
  cases hf : T.free (T.kind (P.index x)) with
  | true => exact P.simple_front hs hf hxy (congrArg T.front he)
  | false =>
    let x' : P.FrozenDart := ⟨x,hf⟩
    let y' : P.FrozenDart := ⟨y,by rw [← he]; exact hf⟩
    have hh : P.frozenFace.SameCycle x' y' := hxy.subtypePerm
    have h := hm.injective hh (show P.index x = P.index y from he)
    exact congrArg Subtype.val h

lemma normalized_sameface_not_opposite (hs : P.Simple) (hb : P.NoBigon)
    (B : FrozenTarget T) (hm : P.FrozenMapped B)
    {x y : P.Dart} (hxy : P.pairing.face.SameCycle x y) :
    P.index y ≠ T.opposite (P.index x) := by
  cases hf : T.free (T.kind (P.index x)) with
  | true => exact P.free_sameface_not_opposite hs hb hf hxy
  | false => exact P.frozen_sameface_not_opposite B hm hf hxy
end HyperbolicObstruction.PictureSwitch.WalkPicture

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

/-- Every individual source face uses each indexed letter position at most
once. For a top this uses simplicity AND absence of two-step polygons. -/
lemma raw_position_once_per_face (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x y : P.Dart} (hxy : P.pairing.face.SameCycle x y)
    (hx : isLetter n w (walkLabel n w d (P.index x)) = true)
    (hy : isLetter n w (walkLabel n w d (P.index y)) = true)
    (hp : rawPosition n w d (P.index x) = rawPosition n w d (P.index y)) : x = y := by
  have hcx := raw_step_cases n w d (P.index x) hx
  have hcy := raw_step_cases n w d (P.index y) hy
  rw [← hp] at hcy
  rcases hcx with hcx | hcx <;> rcases hcy with hcy | hcy
  · exact P.normalized_index_inj hs _ hm hxy (hcx.trans hcy.symm)
  · exact False.elim (P.normalized_sameface_not_opposite hs hb _ hm hxy (by
      change P.index y = walkOpposite n w d (P.index x)
      rw [hcx,hcy]))
  · exact False.elim (P.normalized_sameface_not_opposite hs hb _ hm hxy.symm (by
      change P.index x = walkOpposite n w d (P.index y)
      rw [hcx,hcy]))
  · exact P.normalized_index_inj hs _ hm hxy (hcx.trans hcy.symm)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/MacroExceptional.lean
section

namespace OAI

noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)

def exceptionalMacro : MacroGraph.graph.Dart :=
  ⟨(MacroGraph.point 3,MacroGraph.exceptional),rfl⟩

lemma macro_exceptional_port (a : Top n w) (e : MacroGraph.graph.Dart)
    (ha : isApex n w (start n w (macroStep n w a e.adj)) = true)
    (hp : dartPart n w (macroStep n w a e.adj) = false) : e = exceptionalMacro := by
  have ha := (congrArg (isApex n w) (macroStep_start n w a e.adj)).symm.trans ha
  rcases e with ⟨⟨u,v⟩,h⟩
  rcases u with ((i|l)|⟨⟩)
  · rcases v with ((j|m)|⟨⟩)
    · cases h
    · cases hp
    · have hi : i = 3 := h
      subst i
      rfl
  · cases ha
  · cases ha

lemma exceptional_successor (e : MacroGraph.graph.Dart) (hf : e.fst = MacroGraph.exceptional)
    (hn : e ≠ exceptionalMacro.symm) : e = looseMacro := by
  rcases e with ⟨⟨u,v⟩,h⟩
  change u = MacroGraph.exceptional at hf
  subst u
  rcases v with ((i|l)|⟨⟩)
  · have hi : i = 3 := h
    subst i
    exact False.elim (hn rfl)
  · have hl : l = 4 := h
    subst l
    rfl
  · cases h

lemma exceptional_predecessor (e : MacroGraph.graph.Dart) (hf : e.snd = MacroGraph.exceptional)
    (hn : e ≠ exceptionalMacro) : e = looseMacro.symm := by
  have hh := exceptional_successor e.symm hf (fun he => hn (by
    have ht := congrArg SimpleGraph.Dart.symm he
    exact ht))
  exact congrArg SimpleGraph.Dart.symm hh

universe u
variable (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma exceptional_next (hs : P.Simple) (hb : P.NoBigon)
    {x : P.Dart} {a : Top n w} (hx : P.index x = .inl (a,exceptionalMacro)) :
    P.index (P.pairing.face x) = .inl (a,looseMacro) := by
  obtain ⟨e,he⟩ := same_top_face n w d c hc f P hx (SameCycle.rfl.apply_right)
  have hh := P.closed x
  change walkFront n w d (P.index (P.pairing.face x)) = walkBack n w d (P.index x) at hh
  rw [he,hx] at hh
  have hf : e.fst = MacroGraph.exceptional := congrArg Prod.snd (Sum.inl.inj hh)
  have hn : e ≠ exceptionalMacro.symm := by
    intro hh
    apply P.free_sameface_not_opposite hs hb (x := x) (y := P.pairing.face x) (by rw [hx]; rfl)
      (SameCycle.rfl.apply_right)
    change P.index (P.pairing.face x) = walkOpposite n w d (P.index x)
    rw [he,hx,hh]; rfl
  rw [he,exceptional_successor e hf hn]

lemma exceptional_previous (hs : P.Simple) (hb : P.NoBigon)
    {x : P.Dart} {a : Top n w} (hx : P.index x = .inl (a,exceptionalMacro.symm)) :
    P.index (P.pairing.face⁻¹ x) = .inl (a,looseMacro.symm) := by
  have hxy : P.pairing.face.SameCycle x (P.pairing.face⁻¹ x) :=
    sameCycle_inv.mp (SameCycle.rfl.apply_right)
  obtain ⟨e,he⟩ := same_top_face n w d c hc f P hx hxy
  have hh := P.closed (P.pairing.face⁻¹ x)
  rw [Perm.inv_def,apply_symm_apply] at hh
  change walkFront n w d (P.index x) = walkBack n w d (P.index (P.pairing.face⁻¹ x)) at hh
  rw [he,hx] at hh
  have hf : e.snd = MacroGraph.exceptional := (congrArg Prod.snd (Sum.inl.inj hh)).symm
  have hn : e ≠ exceptionalMacro := by
    intro hh
    apply P.free_sameface_not_opposite hs hb (x := x) (y := P.pairing.face⁻¹ x) (by rw [hx]; rfl) hxy
    change P.index (P.pairing.face⁻¹ x) = walkOpposite n w d (P.index x)
    rw [he,hx,hh]; rfl
  rw [he,exceptional_predecessor e hf hn]

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ActualPosition.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

def squareField (τ : TwoPath) (i : Fin 4) : rowSupport (.inr (.inr τ)) :=
  ⟨![Sum.inl τ.val.1,Sum.inl τ.val.2,Sum.inr (τ,0),Sum.inr (τ,1)] i,by
    fin_cases i <;> simp [rowSupport,squareSupport]⟩

lemma squareField_injective (τ : TwoPath) : Function.Injective (squareField τ) := by
  intro i j h
  have hh := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> simp [squareField,twoPath_ne τ,Ne.symm (twoPath_ne τ)] at hh ⊢

lemma squareField_surjective (τ : TwoPath) : Function.Surjective (squareField τ) := by
  rintro ⟨v,hv⟩
  have hh : v = Sum.inl τ.val.1 ∨ v = Sum.inl τ.val.2 ∨
      v = Sum.inr (τ,0) ∨ v = Sum.inr (τ,1) := by simpa [rowSupport,squareSupport] using hv
  rcases hh with hh | hh | hh | hh
  · exact ⟨0,Subtype.ext hh.symm⟩
  · exact ⟨1,Subtype.ext hh.symm⟩
  · exact ⟨2,Subtype.ext hh.symm⟩
  · exact ⟨3,Subtype.ext hh.symm⟩

/-- Reindexing uses the original edge/decoration field, never its label value. -/
def rawToPosition : RawPosition n w d → (occurrenceShape n w).Pos (Fintype.card (Six n d))
  | .inl a => .inl (enumTop n w a)
  | .inr (.inl ⟨b,e⟩) => .inr (.inl ⟨enumFan n w b,⟨.inl e.val,by
      simpa only [occurrenceShape,Equiv.symm_apply_apply,rowSupport,Finset.mem_map,
        Function.Embedding.inl_apply,Sum.inl.injEq,exists_eq_right] using e.property⟩⟩)
  | .inr (.inr (.inl (s,i))) => .inr (.inr (.inl ⟨enumSquare n w s,⟨(squareField s.1 i).val,by
      simpa only [occurrenceShape,Equiv.symm_apply_apply,rowSupport] using (squareField s.1 i).property⟩⟩))
  | .inr (.inr (.inr (s,i))) => .inr (.inr (.inr (enumSix n d s,i)))

lemma rawToPosition_injective : Function.Injective (rawToPosition n w d) := by
  intro x y h
  rcases x with a | (⟨b,e⟩ | (⟨q,i⟩ | ⟨v,i⟩)) <;>
    rcases y with a' | (⟨b',e'⟩ | (⟨q',i'⟩ | ⟨v',i'⟩)) <;>
    simp only [rawToPosition,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at h ⊢
  · exact (enumTop n w).injective h
  · have hb : b = b' := (enumFan n w).injective (congrArg Sigma.fst h)
    subst b'
    have hf := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have he : e = e' := Subtype.ext (Sum.inl.inj (congrArg Subtype.val hf))
    subst e'
    rfl
  · have hq : q = q' := (enumSquare n w).injective (congrArg Sigma.fst h)
    subst q'
    have hf := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hv := congrArg Subtype.val hf
    have hi : i = i' := squareField_injective q.1 (Subtype.ext hv)
    exact Prod.ext rfl hi
  · obtain ⟨hv,hi⟩ := Prod.mk.inj h
    exact Prod.ext ((enumSix n d).injective hv) hi

lemma rawToPosition_surjective : Function.Surjective (rawToPosition n w d) := by
  intro p
  rcases p with a | (⟨b,⟨f,hf⟩⟩ | (⟨q,f⟩ | ⟨v,i⟩))
  · exact ⟨.inl ((enumTop n w).symm a),by simp only [rawToPosition,Equiv.apply_symm_apply]⟩
  · rcases f with e | r
    · have he : e ∈ fan (((enumFan n w).symm b).val.1) := by
        simpa only [occurrenceShape,rowSupport,Finset.mem_map,Function.Embedding.inl_apply,
          Sum.inl.injEq,exists_eq_right] using hf
      refine ⟨.inr (.inl ⟨(enumFan n w).symm b,⟨e,he⟩⟩),?_⟩
      simp only [rawToPosition,Sum.inr.injEq,Sum.inl.injEq]
      refine Sigma.ext ((enumFan n w).apply_symm_apply b) ?_
      exact (Subtype.heq_iff_coe_eq (by intro v; simp only [Equiv.apply_symm_apply])).mpr rfl
    · simp [rowSupport] at hf
  · have hf : f.val ∈ rowSupport (.inr (.inr (((enumSquare n w).symm q).1))) := f.property
    obtain ⟨i,hi⟩ := squareField_surjective (((enumSquare n w).symm q).1) ⟨f.val,hf⟩
    refine ⟨.inr (.inr (.inl ((enumSquare n w).symm q,i))),?_⟩
    simp only [rawToPosition,Sum.inr.injEq,Sum.inl.injEq]
    refine Sigma.ext ((enumSquare n w).apply_symm_apply q) ?_
    exact (Subtype.heq_iff_coe_eq (by intro v; simp only [Equiv.apply_symm_apply])).mpr
      (congrArg Subtype.val hi)
  · exact ⟨.inr (.inr (.inr ((enumSix n d).symm v,i))),by simp only [rawToPosition,Equiv.apply_symm_apply]⟩

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ActualLabel.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

lemma squareSide_field (q : Square n w) (i : Fin 4) :
    (squareSide n w q i).1 = .inl ((q.2.val (squareField q.1 i)).1) := by
  fin_cases i <;>
    simp only [squareSide,letterDart,stepLetter,apply_ite,inverseLetter]
  all_goals simp [extendRow,squareField,rowSupport,squareSupport,MasterGraph.first,MasterGraph.second]
  all_goals split_ifs <;> rfl

lemma square_value_congr {q q' : Square n w} (h : q = q') (v : Field)
    (h1 : v ∈ rowSupport (.inr (.inr q.1))) (h2 : v ∈ rowSupport (.inr (.inr q'.1))) :
    q.2.val ⟨v,h1⟩ = q'.2.val ⟨v,h2⟩ := by
  cases h
  rfl

lemma representative_value (p : RawPosition n w d) :
    (walkLabel n w d (rawRepresentative n w d p)).1 =
      .inl ((occurrenceValues n w d (rawToPosition n w d p)).1) := by
  rcases p with a | (⟨b,e⟩ | (⟨q,i⟩ | ⟨q,i⟩))
  · change Sum.inl (a.val loose).1 = _
    simp only [rawToPosition,occurrenceValues,Equiv.symm_apply_apply]
  · change Sum.inl ((fanLetter n w ⟨b,e⟩).1) = _
    simp only [rawToPosition,occurrenceValues]
    apply congrArg Sum.inl
    apply congrArg Prod.fst
    exact fan_value_congr n w (Equiv.symm_apply_apply (enumFan n w) b).symm e.val _ _
  · change (squareSide n w q i).1 = _
    rw [squareSide_field]
    simp only [rawToPosition,occurrenceValues]
    apply congrArg Sum.inl
    apply congrArg Prod.fst
    exact square_value_congr n w ((enumSquare n w).symm_apply_apply q).symm _ _ _
  · change Sum.inl (q.val i).1 = _
    simp only [rawToPosition,occurrenceValues,Equiv.symm_apply_apply]

/-- Contact labels are compared only after forgetting orientation. Equal
unsigned labels are not used to identify distinct indexed positions. -/
lemma raw_label_value (s : WalkStep n w d) (hr : isLetter n w (walkLabel n w d s) = true) :
    (walkLabel n w d s).1 =
      .inl ((occurrenceValues n w d (rawToPosition n w d (rawPosition n w d s))).1) := by
  rcases raw_step_cases n w d s hr with h | h
  · conv_lhs => rw [h]
    exact representative_value n w d _
  · conv_lhs => rw [h,walkOpposite_label]
    exact representative_value n w d _

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WalkFanCorner.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma walk_start_link_constant {x y : P.Dart} (h : P.pairing.vertex.SameCycle x y) :
    start n w (walkLabel n w d (P.index x)) = start n w (walkLabel n w d (P.index y)) := by
  exact (sameCycle_le_of_apply
    (s := Setoid.ker (fun x => start n w (walkLabel n w d (P.index x))))
    (fun x => (P.respects.1 x).symm)) h

lemma walk_index_edge_previous (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (x : P.Dart) (hy : walkFree n w d (walkKind n w d (P.index (P.pairing.vertex x))) = false) :
    P.index (P.pairing.edge x) =
      (walkFrozenTarget n w d c hc f).next⁻¹ (P.index (P.pairing.vertex x)) := by
  have he : walkFree n w d (walkKind n w d (P.index (P.pairing.edge x))) = false := by
    have hk := P.kind (P.pairing.edge x)
    change walkKind n w d (P.index (P.pairing.vertex x)) =
      walkKind n w d (P.index (P.pairing.edge x)) at hk
    rw [← hk]; exact hy
  apply (walkFrozenTarget n w d c hc f).next.injective
  simp only [Perm.inv_def,apply_symm_apply]
  exact (hm.commute ⟨P.pairing.edge x,he⟩).symm

variable {c hc f}
def frozenCorner (g : FanTriangle n w) (o : Bool) : WalkStep n w d :=
  .inr ⟨.inl g,o,if o then (0 : Fin 3) else (2 : Fin 3)⟩

lemma frozenCorner_label (g : FanTriangle n w) (o : Bool) :
    walkLabel n w d (frozenCorner n w d g o) = cornerOut n w g o := by
  cases o <;> rfl

lemma frozenCorner_previous (g : FanTriangle n w) (o : Bool) :
    rev n w (walkLabel n w d ((walkFrozenTarget n w d c hc f).next⁻¹
      (frozenCorner n w d g o))) = cornerIn n w g o := by
  cases o <;> rfl

lemma frozenCorner_reverse (g : FanTriangle n w) (o : Bool) :
    (walkFrozenTarget n w d c hc f).next⁻¹ (frozenCorner n w d g (!o)) =
      walkOpposite n w d (frozenCorner n w d g o) := by
  cases o <;> rfl

variable (c hc f)
lemma walk_corner_ports (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = frozenCorner n w d g o)
    (hy : P.index (P.pairing.vertex x) = frozenCorner n w d h p) :
    cornerOut n w g o = cornerIn n w h p := by
  have he : walkLabel n w d (P.index (P.pairing.edge x)) =
      rev n w (walkLabel n w d (P.index x)) := P.respects.2 x
  rw [walk_index_edge_previous n w d c hc f P hm x (by rw [hy]; rfl),hy,hx,
    frozenCorner_label] at he
  have hh := congrArg (rev n w) he
  rw [frozenCorner_previous,rev_rev] at hh
  exact hh.symm

lemma walk_corner_no_two_step (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) {x : P.Dart}
    {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = frozenCorner n w d g o)
    (hy : P.index (P.pairing.vertex x) = frozenCorner n w d h p) :
    P.pairing.vertex (P.pairing.vertex x) ≠ x := by
  intro hh
  have hxy := walk_corner_ports n w d c hc f P hm hx hy
  have hyx := walk_corner_ports n w d c hc f P hm hy (by rw [hh]; exact hx)
  obtain ⟨rfl,rfl⟩ := reverse_corner_unique n w hxy hyx.symm
  apply hred x
  change P.index (P.pairing.edge x) = walkOpposite n w d (P.index x)
  rw [walk_index_edge_previous n w d c hc f P hm x (by rw [hy]; rfl),hy,hx,
    frozenCorner_reverse]

lemma walk_fan_corner {x : P.Dart} {g : FanTriangle n w} {o : Bool} {i : Fin 3}
    (hx : P.index x = .inr ⟨.inl g,o,i⟩)
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true) :
    P.index x = frozenCorner n w d g o := by
  rw [hx]
  have hh := apex_side_corner n w d g o i (by rw [hx] at ha; exact ha)
  cases o <;> fin_cases i <;> first | rfl | cases hh

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WalkFanIncoming.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma walk_vertex_inverse (x : P.Dart) :
    P.pairing.vertex⁻¹ x = P.pairing.edge (P.pairing.face⁻¹ x) := by
  apply P.pairing.vertex.injective
  rw [Perm.inv_def,apply_symm_apply]
  change x = P.pairing.face (P.pairing.edge (P.pairing.edge (P.pairing.face⁻¹ x)))
  rw [P.pairing.edge_edge,Perm.inv_def,apply_symm_apply]

lemma walk_index_previous (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (x : P.Dart) (hx : walkFree n w d (walkKind n w d (P.index x)) = false) :
    P.index (P.pairing.face⁻¹ x) = (walkFrozenTarget n w d c hc f).next⁻¹ (P.index x) := by
  have he : walkFree n w d (walkKind n w d (P.index (P.pairing.face⁻¹ x))) = false := by
    have hk := P.kind (P.pairing.face⁻¹ x)
    rw [Perm.inv_def,apply_symm_apply] at hk
    change walkKind n w d (P.index x) = walkKind n w d (P.index (P.pairing.face⁻¹ x)) at hk
    rw [← hk]; exact hx
  apply (walkFrozenTarget n w d c hc f).next.injective
  have hh := (hm.commute ⟨P.pairing.face⁻¹ x,he⟩).symm
  change (walkFrozenTarget n w d c hc f).next (P.index (P.pairing.face⁻¹ x)) =
    P.index (P.pairing.face (P.pairing.face⁻¹ x)) at hh
  simpa only [Perm.inv_def,apply_symm_apply] using hh

lemma walk_corner_incoming (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = frozenCorner n w d g o) :
    walkLabel n w d (P.index (P.pairing.vertex⁻¹ x)) = cornerIn n w g o := by
  rw [walk_vertex_inverse]
  have hh := P.paired (P.pairing.face⁻¹ x)
  change walkLabel n w d (P.index (P.pairing.edge (P.pairing.face⁻¹ x))) =
    rev n w (walkLabel n w d (P.index (P.pairing.face⁻¹ x))) at hh
  rw [hh,walk_index_previous n w d c hc f P hm x (by rw [hx]; rfl),hx,
    frozenCorner_previous]

lemma walk_triangle_bipartite (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = frozenCorner n w d g o) :
    dartPart n w (walkLabel n w d (P.index x)) ≠
      dartPart n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ x))) := by
  rw [walk_corner_incoming n w d c hc f P hm hx,hx,frozenCorner_label]
  exact corner_bipartite n w g o

lemma walk_triangle_inverse_no_two (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) {x : P.Dart} {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = frozenCorner n w d g o)
    (hy : P.index (P.pairing.vertex⁻¹ x) = frozenCorner n w d h p) :
    P.pairing.vertex⁻¹ (P.pairing.vertex⁻¹ x) ≠ x := by
  intro he
  have hn := walk_corner_no_two_step n w d c hc f P hm hred hy
    (by rw [Perm.inv_def,apply_symm_apply]; exact hx)
  rw [Perm.inv_def,apply_symm_apply] at hn
  have hh := congrArg P.pairing.vertex he
  simp only [Perm.inv_def,apply_symm_apply] at hh
  exact hn hh.symm

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WalkFanCapacity.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma frozenCorner_start (g : FanTriangle n w) (o : Bool) :
    start n w (walkLabel n w d (frozenCorner n w d g o)) = .inr g.1 := by
  rw [frozenCorner_label]
  cases o <;> rfl

/-- The same indexed fan field occurs at most once at one normalized apex
instance, INCLUDING opposite triangle orientations. Opposite orientations
would force a canceling two-step vertex link. -/
lemma fan_field_once (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))
    {x y : P.Dart} {g : FanTriangle n w} {o p : Bool}
    (hx : P.index x = frozenCorner n w d g o)
    (hy : P.index y = frozenCorner n w d g p)
    (hxy : P.pairing.vertex.SameCycle x y) : x = y := by
  have hax : isApex n w (start n w (walkLabel n w d (P.index x))) = true := by
    rw [hx,frozenCorner_start]; rfl
  by_cases hop : o = p
  · apply hrad x y hax hxy
    change walkLabel n w d (P.index x) = walkLabel n w d (P.index y)
    rw [hx,hy,hop]
  · have hprev : ∀ z : P.Dart, P.pairing.vertex.SameCycle (P.pairing.vertex⁻¹ z) z :=
      fun z => sameCycle_inv.mp (SameCycle.rfl (x := z)).apply_left
    have hp : p = !o := by cases o <;> cases p <;> simp_all
    have h1 : P.pairing.vertex⁻¹ x = y := by
      refine hrad _ _ ?_ ((hprev x).trans hxy) ?_
      · change isApex n w (start n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ x)))) = true
        rw [walk_start_link_constant n w d c hc f P (hprev x)]
        exact hax
      · change walkLabel n w d (P.index (P.pairing.vertex⁻¹ x)) = walkLabel n w d (P.index y)
        rw [walk_corner_incoming n w d c hc f P hm hx,hy,frozenCorner_label,hp]
        cases o <;> rfl
    have h2 : P.pairing.vertex⁻¹ y = x := by
      refine hrad _ _ ?_ ((hprev y).trans hxy.symm) ?_
      · change isApex n w (start n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ y)))) = true
        rw [walk_start_link_constant n w d c hc f P ((hprev y).trans hxy.symm)]
        exact hax
      · change walkLabel n w d (P.index (P.pairing.vertex⁻¹ y)) = walkLabel n w d (P.index x)
        rw [walk_corner_incoming n w d c hc f P hm hy,hx,frozenCorner_label,hp]
        cases o <;> rfl
    exact False.elim (walk_triangle_inverse_no_two n w d c hc f P hm hred hx
      (by rw [h1]; exact hy) (by rw [h1,h2]))

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WalkConeLink.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma walk_apex_cases (x : P.Dart)
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true) :
    (∃ a e, P.index x = .inl (a,e)) ∨ ∃ g o, P.index x = frozenCorner n w d g o := by
  cases hx : P.index x with
  | inl s => exact Or.inl ⟨s.1,s.2,rfl⟩
  | inr s =>
    rcases s with ⟨g,o,i⟩
    rcases g with g | (s | z)
    · exact Or.inr ⟨g,o,by
        have h := walk_fan_corner n w d c hc f P hx ha
        rw [hx] at h
        exact h⟩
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

/-- Consecutive top turns in one normalized apex link cannot belong to the
same top occurrence, even when their simple macro polygons are different. -/
lemma walk_top_adjacent_different (hred : P.FullyReduced) {x : P.Dart}
    {a b : Top n w} {e k : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (a,e)) (hy : P.index (P.pairing.vertex x) = .inl (b,k))
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true) : a ≠ b := by
  intro hab; subst b
  obtain ⟨j,hj⟩ := same_top_face n w d c hc f P hy
    ((SameCycle.rfl (f := P.pairing.face) (x := P.pairing.edge x)).apply_left)
  have hpair := P.paired x
  change walkLabel n w d (P.index (P.pairing.edge x)) = rev n w (walkLabel n w d (P.index x)) at hpair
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

/-- Two turns of one simple source top face over the same ACTUAL fan are
identical. The argument retains the indexed fan type even if numerical
letters and row fields repeat. -/
lemma walk_top_unique_turn (hs : P.Simple) {x y : P.Dart} {a : Top n w}
    {e : MacroGraph.graph.Dart} (hx : P.index x = .inl (a,e))
    (hxy : P.pairing.face.SameCycle x y) (b : Fan n w)
    (hax : start n w (walkLabel n w d (P.index x)) = .inr b)
    (hay : start n w (walkLabel n w d (P.index y)) = .inr b) : x = y := by
  obtain ⟨k,hk⟩ := same_top_face n w d c hc f P hx hxy
  rw [hx] at hax
  rw [hk] at hay
  change start n w (macroStep n w a e.adj) = .inr b at hax
  change start n w (macroStep n w a k.adj) = .inr b at hay
  have hax := (macroStep_start n w a e.adj).symm.trans hax
  have hay := (macroStep_start n w a k.adj).symm.trans hay
  have he : e.fst = k.fst := (macroVertex_at_apex n w a e.fst b hax).trans
    (macroVertex_at_apex n w a k.fst b hay).symm
  apply P.simple_front hs (by rw [hx]; rfl) hxy
  change walkFront n w d (P.index x) = walkFront n w d (P.index y)
  rw [hx,hk]
  exact congrArg Sum.inl (Prod.ext rfl he)

lemma walk_apex_no_fixed (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (x : P.Dart)
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true) :
    P.pairing.vertex x ≠ x := by
  intro he
  rcases walk_apex_cases n w d c hc f P x ha with ⟨a,e,hx⟩ | ⟨g,o,hx⟩
  · exact walk_top_adjacent_different n w d c hc f P hred hx (by rw [he]; exact hx) ha rfl
  · have hports := walk_corner_ports n w d c hc f P hm hx (by rw [he]; exact hx)
    exact corner_bipartite n w g o (congrArg (dartPart n w) hports)

lemma walk_link_card (hrad : P.RadialInjective (isApex n w)) (a : P.Dart) (b : Fan n w)
    (ha : start n w (walkLabel n w d (P.index a)) = .inr b) :
    Fintype.card {x : P.Dart // P.pairing.vertex.SameCycle a x} ≤ 5 := by
  let j : {x : P.Dart // P.pairing.vertex.SameCycle a x} → Outgoing n w b := fun x =>
    ⟨walkLabel n w d (P.index x.val),
      (walk_start_link_constant n w d c hc f P x.property).symm.trans ha⟩
  have hj : Function.Injective j := by
    intro x y hxy
    apply Subtype.ext
    apply hrad x.val y.val
    · change isApex n w (start n w (walkLabel n w d (P.index x.val))) = true
      rw [← walk_start_link_constant n w d c hc f P x.property,ha]; rfl
    · exact x.property.symm.trans y.property
    · exact congrArg Subtype.val hxy
  exact (Fintype.card_le_of_injective j hj).trans (card_outgoing n w b)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WalkFragment.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))
variable (select : P.Face → Bool) (b : Fan n w)

lemma macroVertex_fan_slot (a : Top n w) (v : MacroGraph.Vertex)
    (h : macroVertex n w a v = .inr b) : ∃ i, slot n w a i = b := by
  rcases v with ((i|l)|⟨⟩)
  · exact ⟨i,Sum.inr.inj h⟩
  · cases h
  · cases h

/-- ALL selected top polygons incident to this fan occurrence, not only those
whose boundary actually visits it. -/
abbrev SelectedTop := {z : P.Face // select z = true ∧ ∃ a : Top n w,
  P.faceKind z = .inl a ∧ ∃ i, slot n w a i = b}

/-- Actual source vertices over this fan, represented in the chosen fragment. -/
abbrev ApexInstance := {z : P.Vertex //
  start n w (walkLabel n w d (P.index z.out)) = .inr b ∧
    ∃ x, P.vertexClass x = z ∧ select (P.faceClass x) = true}

noncomputable instance : Fintype (SelectedTop n w d c hc f P select b) := Fintype.ofFinite _
noncomputable instance : Fintype (ApexInstance n w d c hc f P select b) := Fintype.ofFinite _

def selectedOccurrence (F : SelectedTop n w d c hc f P select b) : Top n w :=
  F.property.2.choose

lemma selectedOccurrence_kind (F : SelectedTop n w d c hc f P select b) :
    P.faceKind F.val = .inl (selectedOccurrence n w d c hc f P select b F) :=
  F.property.2.choose_spec.1

lemma instance_start (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    start n w (walkLabel n w d (P.index x.val)) = .inr b := by
  have hh : P.pairing.vertex.SameCycle z.val.out x.val :=
    P.vertexClass_eq.mp ((P.vertexClass_out _).trans x.property.symm)
  exact (walk_start_link_constant n w d c hc f P hh).symm.trans z.property.1

lemma instance_apex (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    isApex n w (start n w (walkLabel n w d (P.index x.val))) = true := by
  rw [instance_start n w d c hc f P select b z x]; rfl

def selectedTopAt (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (hs : select (P.faceClass x.val) = true)
    (ht : ∃ a e, P.index x.val = .inl (a,e)) : SelectedTop n w d c hc f P select b := by
  refine ⟨P.faceClass x.val,hs,?_⟩
  obtain ⟨a,e,hx⟩ := ht
  refine ⟨a,?_,?_⟩
  · change walkKind n w d (P.index x.val) = .inl a
    rw [hx]; rfl
  · apply macroVertex_fan_slot n w b a e.fst
    have hh := instance_start n w d c hc f P select b z x
    rw [hx] at hh
    exact (macroStep_start n w a e.adj).symm.trans hh

def fragmentMark (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    FanLink.Mark (SelectedTop n w d c hc f P select b) :=
  if hs : select (P.faceClass x.val) = true then
    if ht : ∃ a e, P.index x.val = .inl (a,e) then
      .top (selectedTopAt n w d c hc f P select b z x hs ht)
    else .triangle
  else .absent

lemma mark_absent (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    fragmentMark n w d c hc f P select b z x = .absent ↔ select (P.faceClass x.val) ≠ true := by
  unfold fragmentMark
  split_ifs <;> simp_all

lemma mark_top_face (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (F : SelectedTop n w d c hc f P select b)
    (h : fragmentMark n w d c hc f P select b z x = .top F) :
    F.val = P.faceClass x.val := by
  unfold fragmentMark at h
  split_ifs at h with hs ht
  exact congrArg Subtype.val (FanLink.Mark.top.inj h).symm

lemma mark_top_index (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (F : SelectedTop n w d c hc f P select b)
    (h : fragmentMark n w d c hc f P select b z x = .top F) :
    ∃ e, P.index x.val = .inl (selectedOccurrence n w d c hc f P select b F,e) := by
  have hk := selectedOccurrence_kind n w d c hc f P select b F
  rw [mark_top_face n w d c hc f P select b z x F h] at hk
  change walkKind n w d (P.index x.val) = .inl _ at hk
  cases hx : P.index x.val with
  | inl s =>
    rw [hx] at hk
    change Sum.inl s.1 = Sum.inl _ at hk
    exact ⟨s.2,congrArg Sum.inl (Prod.ext (Sum.inl.inj hk) rfl)⟩
  | inr s => rw [hx] at hk; cases hk

lemma mark_triangle_corner (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (h : fragmentMark n w d c hc f P select b z x = .triangle) :
    ∃ g o, P.index x.val = frozenCorner n w d g o := by
  rcases walk_apex_cases n w d c hc f P x.val
    (instance_apex n w d c hc f P select b z x) with ⟨a,e,hx⟩ | hh
  · have ht : ∃ a e, P.index x.val = .inl (a,e) := ⟨a,e,hx⟩
    unfold fragmentMark at h
    split_ifs at h with hs
  · exact hh

lemma fragment_represented (z : ApexInstance n w d c hc f P select b) :
    ∃ x, fragmentMark n w d c hc f P select b z x ≠ .absent := by
  obtain ⟨x,hx,hs⟩ := z.property.2
  exact ⟨⟨x,hx⟩,fun h => (mark_absent n w d c hc f P select b z ⟨x,hx⟩).mp h hs⟩

lemma fragment_card (hrad : P.RadialInjective (isApex n w))
    (z : ApexInstance n w d c hc f P select b) : Fintype.card (P.Link z.val) ≤ 5 := by
  rw [P.link_card]
  exact walk_link_card n w d c hc f P hrad z.val.out b z.property.1

lemma fragment_no_fixed (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    P.linkNext z.val x ≠ x := by
  intro he
  have he' := congrArg Subtype.val he
  change P.pairing.vertex⁻¹ x.val = x.val at he'
  have hh := congrArg P.pairing.vertex he'
  simp only [Perm.inv_def,apply_symm_apply] at hh
  exact walk_apex_no_fixed n w d c hc f P hm hred x.val
    (instance_apex n w d c hc f P select b z x) hh.symm

lemma fragment_bipartite (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (h : fragmentMark n w d c hc f P select b z x = .triangle) :
    dartPart n w (walkLabel n w d (P.index x.val)) ≠
      dartPart n w (walkLabel n w d (P.index (P.linkNext z.val x).val)) := by
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d c hc f P select b z x h
  exact walk_triangle_bipartite n w d c hc f P hm hx

lemma fragment_no_backtrack (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (hx : fragmentMark n w d c hc f P select b z x = .triangle)
    (hy : fragmentMark n w d c hc f P select b z (P.linkNext z.val x) = .triangle) :
    P.linkNext z.val (P.linkNext z.val x) ≠ x := by
  obtain ⟨g,o,hg⟩ := mark_triangle_corner n w d c hc f P select b z x hx
  obtain ⟨h,p,hh⟩ := mark_triangle_corner n w d c hc f P select b z (P.linkNext z.val x) hy
  intro he
  exact walk_triangle_inverse_no_two n w d c hc f P hm hred hg hh (congrArg Subtype.val he)

lemma fragment_no_same_side (hred : P.FullyReduced)
    (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (F G : SelectedTop n w d c hc f P select b)
    (hx : fragmentMark n w d c hc f P select b z x = .top F)
    (hy : fragmentMark n w d c hc f P select b z (P.linkNext z.val x) = .top G) :
    selectedOccurrence n w d c hc f P select b F ≠ selectedOccurrence n w d c hc f P select b G := by
  obtain ⟨e,he⟩ := mark_top_index n w d c hc f P select b z x F hx
  obtain ⟨k,hk⟩ := mark_top_index n w d c hc f P select b z (P.linkNext z.val x) G hy
  exact Ne.symm (walk_top_adjacent_different n w d c hc f P hred hk
    (by simpa only [P.linkNext_val,Perm.inv_def,apply_symm_apply] using he)
    (instance_apex n w d c hc f P select b z (P.linkNext z.val x)))

lemma fragment_unique_turn (hs : P.Simple)
    (p q : Σ z : ApexInstance n w d c hc f P select b, P.Link z.val)
    (F : SelectedTop n w d c hc f P select b)
    (hp : fragmentMark n w d c hc f P select b p.1 p.2 = .top F)
    (hq : fragmentMark n w d c hc f P select b q.1 q.2 = .top F) : p = q := by
  obtain ⟨e,he⟩ := mark_top_index n w d c hc f P select b p.1 p.2 F hp
  have hface := (mark_top_face n w d c hc f P select b p.1 p.2 F hp).symm.trans
    (mark_top_face n w d c hc f P select b q.1 q.2 F hq)
  have hd := walk_top_unique_turn n w d c hc f P hs he (P.faceClass_eq.mp hface) b
    (instance_start n w d c hc f P select b p.1 p.2)
    (instance_start n w d c hc f P select b q.1 q.2)
  have hz : p.1 = q.1 := Subtype.ext (p.2.property.symm.trans
    ((congrArg P.vertexClass hd).trans q.2.property))
  rcases p with ⟨z,x⟩; rcases q with ⟨y,k⟩
  dsimp at hz hd
  subst y
  exact congrArg (Sigma.mk z) (Subtype.ext hd)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WalkInstanceAt.lean
section

namespace OAI

section
section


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
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))
variable (select : P.Face → Bool)

def apexInstanceAt (b : Fan n w) (x : P.Dart)
    (hs : select (P.faceClass x) = true)
    (hx : start n w (walkLabel n w d (P.index x)) = .inr b) :
    ApexInstance n w d c hc f P select b :=
  ⟨P.vertexClass x,by
    have hh : P.pairing.vertex.SameCycle (P.vertexClass x).out x :=
      P.vertexClass_eq.mp (P.vertexClass_out _)
    exact (walk_start_link_constant n w d c hc f P hh).trans hx,
    x,rfl,hs⟩


end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/FragmentSlots.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)

abbrev SelectedTopFace := {F : P.Face // select F = true ∧ ∃ a : Top n w, P.faceKind F = .inl a}
noncomputable instance : Fintype (SelectedTopFace n w d c hc f P select) := Fintype.ofFinite _

def faceOccurrence (F : SelectedTopFace n w d c hc f P select) : Top n w := F.property.2.choose
lemma faceOccurrence_kind (F : SelectedTopFace n w d c hc f P select) :
    P.faceKind F.val = .inl (faceOccurrence n w d c hc f P select F) := F.property.2.choose_spec

def topSlot (F : SelectedTopFace n w d c hc f P select) (i : Fin 7) :
    Σ b : Fan n w, SelectedTop n w d c hc f P select b :=
  ⟨slot n w (faceOccurrence n w d c hc f P select F) i,
    F.val,F.property.1,faceOccurrence n w d c hc f P select F,
    faceOccurrence_kind n w d c hc f P select F,i,rfl⟩

lemma topSlot_injective : Function.Injective
    (fun p : SelectedTopFace n w d c hc f P select × Fin 7 => topSlot n w d c hc f P select p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun z : Σ b : Fan n w, SelectedTop n w d c hc f P select b => z.2.val) h
  · exact congrArg (fun z : Σ b : Fan n w, SelectedTop n w d c hc f P select b => z.1.val.1) h

lemma topSlot_surjective : Function.Surjective
    (fun p : SelectedTopFace n w d c hc f P select × Fin 7 => topSlot n w d c hc f P select p.1 p.2) := by
  rintro ⟨b,F⟩
  obtain ⟨a,ha,i,hi⟩ := F.property.2
  let H : SelectedTopFace n w d c hc f P select := ⟨F.val,F.property.1,a,ha⟩
  have hocc : faceOccurrence n w d c hc f P select H = a :=
    Sum.inl.inj ((faceOccurrence_kind n w d c hc f P select H).symm.trans ha)
  have hslot : slot n w (faceOccurrence n w d c hc f P select H) i = b := by rw [hocc,hi]
  refine ⟨(H,i),?_⟩
  apply Sigma.ext hslot
  apply (Subtype.heq_iff_coe_eq (fun z => by change (select z = true ∧ ∃ a, P.faceKind z = .inl a ∧ ∃ j, slot n w a j = slot n w (faceOccurrence n w d c hc f P select H) i) ↔ _; rw [hslot])).mpr
  rfl

/-- Each selected top polygon contributes all seven indexed fan slots,
including the fan slots its simple boundary omits. -/
theorem fragment_slots_eq :
    (∑ b : Fan n w, Fintype.card (SelectedTop n w d c hc f P select b)) =
      7 * Fintype.card (SelectedTopFace n w d c hc f P select) := by
  rw [← Fintype.card_sigma]
  have h := Fintype.card_congr (Equiv.ofBijective _
    ⟨topSlot_injective n w d c hc f P select,topSlot_surjective n w d c hc f P select⟩)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using h.symm

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WalkTopTurns.lean
section

namespace OAI

section
section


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
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

/-- Actual source-face cardinal bound, not an assumed macro polygon. -/
lemma top_face_apex_card_ge (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart) (hx : P.index x = .inl (a,e)) :
    3 ≤ Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y ∧
      isApex n w (start n w (walkLabel n w d (P.index y))) = true} := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let R := mappedMacroPolygon n w d c hc f P hs hb x a e hx
  let b : Fin R.n ≃ I := (Fintype.equivFin I).symm
  let j (y : I) : MacroGraph.graph.Dart := (same_top_face n w d c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (a,j y) :=
    (same_top_face n w d c hc f P hx y.property).choose_spec
  have hv (i : Fin R.n) : R.vertex i = (j (b i)).fst := rfl
  let : Nonempty I := ⟨⟨x,SameCycle.rfl⟩⟩
  have hn : 0 < R.n := Fintype.card_pos
  have hp := R.points_ge hn
  have hex (p : {p : Fin 7 // p ∈ R.points}) : ∃ i : Fin R.n, R.vertex i = MacroGraph.point p.val := by
    have hmem : MacroGraph.point p.val ∈ R.vertices := (Finset.mem_filter.mp p.property).2
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i,hi⟩
  let choose (p : {p : Fin 7 // p ∈ R.points}) : Fin R.n := (hex p).choose
  have hchoose (p : {p : Fin 7 // p ∈ R.points}) : (j (b (choose p))).fst = MacroGraph.point p.val := by
    exact (hv _).symm.trans (hex p).choose_spec
  let g : {p : Fin 7 // p ∈ R.points} → {y : P.Dart // P.pairing.face.SameCycle x y ∧
      isApex n w (start n w (walkLabel n w d (P.index y))) = true} := fun p =>
    ⟨(b (choose p)).val,(b (choose p)).property,by
      rw [hj]
      change isApex n w (start n w (macroStep n w a (show MacroGraph.Adjacent _ _ from (j (b (choose p))).adj))) = true
      rw [macroStep_start,hchoose]
      rfl⟩
  have hg : Function.Injective g := by
    intro p q he
    have hh := congrArg Subtype.val he
    change (b (choose p)).val = (b (choose q)).val at hh
    have hb : b (choose p) = b (choose q) := Subtype.ext hh
    have hpp : MacroGraph.point p.val = MacroGraph.point q.val :=
      (hchoose p).symm.trans ((congrArg (fun y => (j y).fst) hb).trans (hchoose q))
    exact Subtype.ext (Sum.inl.inj (Sum.inl.inj hpp))
  have hcard := Fintype.card_le_of_injective g hg
  exact hp.trans (by simpa only [Fintype.card_coe] using hcard)

variable (select : P.Face → Bool)
abbrev TopTurnDart := {x : P.Dart // select (P.faceClass x) = true ∧
  isApex n w (start n w (walkLabel n w d (P.index x))) = true ∧
  walkFree n w d (walkKind n w d (P.index x)) = true}
noncomputable instance : Fintype (TopTurnDart n w d c hc f P select) := Fintype.ofFinite _

abbrev FaceApexDart (F : SelectedTopFace n w d c hc f P select) :=
  {x : P.Dart // P.faceClass x = F.val ∧ isApex n w (start n w (walkLabel n w d (P.index x))) = true}
noncomputable instance (F : SelectedTopFace n w d c hc f P select) :
    Fintype (FaceApexDart n w d c hc f P select F) := Fintype.ofFinite _

lemma face_apex_card_ge (hs : P.Simple) (hb : P.NoBigon)
    (F : SelectedTopFace n w d c hc f P select) :
    3 ≤ Fintype.card (FaceApexDart n w d c hc f P select F) := by
  obtain ⟨a,ha⟩ := F.property.2
  have hk : walkKind n w d (P.index F.val.out) = .inl a := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [P.faceClass_out]; exact ha
  obtain ⟨e,he⟩ : ∃ e, P.index F.val.out = .inl (a,e) := by
    cases ht : P.index F.val.out with
    | inl s =>
      rw [ht] at hk
      exact ⟨s.2,congrArg Sum.inl (Prod.ext (Sum.inl.inj hk) rfl)⟩
    | inr s => rw [ht] at hk; cases hk
  have h := top_face_apex_card_ge n w d c hc f P hs hb F.val.out a e he
  convert h using 1
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  rw [← P.faceClass_eq,P.faceClass_out]
  exact and_congr eq_comm Iff.rfl

/-- The bound `sum d_z >= 3 T` at the actual selected top faces. The following
apex transport identifies these darts with the indexed fan-turn counts. -/
lemma selected_top_turns_ge (hs : P.Simple) (hb : P.NoBigon) :
    3 * Fintype.card (SelectedTopFace n w d c hc f P select) ≤
      Fintype.card (TopTurnDart n w d c hc f P select) := by
  let I := Σ F : SelectedTopFace n w d c hc f P select, FaceApexDart n w d c hc f P select F
  let g : I → TopTurnDart n w d c hc f P select := fun p => ⟨p.2.val,by
    refine ⟨?_,p.2.property.2,?_⟩
    · rw [p.2.property.1]; exact p.1.property.1
    · have hk : walkKind n w d (P.index p.2.val) = .inl (faceOccurrence n w d c hc f P select p.1) := by
        change P.faceKind (P.faceClass p.2.val) = _
        rw [p.2.property.1]; exact faceOccurrence_kind n w d c hc f P select p.1
      rw [hk]; rfl⟩
  have hg : Function.Injective g := by
    rintro ⟨F,x⟩ ⟨G,y⟩ h
    have hv : x.val = y.val := congrArg Subtype.val h
    have hf : F = G := Subtype.ext (x.property.1.symm.trans ((congrArg P.faceClass hv).trans y.property.1))
    subst G
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun F _ => face_apex_card_ge n w d c hc f P select hs hb F)
  have hh' : 3 * Fintype.card (SelectedTopFace n w d c hc f P select) ≤ Fintype.card I := by
    rw [Fintype.card_sigma]
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm] using hh
  exact hh'.trans (Fintype.card_le_of_injective g hg)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.Budget
import OAI.Geometry.HyperbolicGroups.ConeGraph
import OAI.Geometry.HyperbolicGroups.IndexedPictureBasic
import OAI.Geometry.HyperbolicGroups.FiniteFlatFacets
import OAI.Geometry.HyperbolicGroups.WalkClasses
import OAI.Geometry.HyperbolicGroups.CouplingError
import OAI.Geometry.HyperbolicGroups.ExtensionMargin

-- OAI/Geometry/HyperbolicGroups/ConeCellTarget.lean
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

abbrev TopPolygon := Top n w × ConeWalks.Circuit MacroGraph.graph
abbrev Square := Σ τ : TwoPath,
  {r : rowSupport (.inr (.inr τ)) → Alphabet n // w ⟨.inr (.inr τ),r⟩ = true}
abbrev Six := {r : Fin 6 → Alphabet n // d r = true}

/-- Only actual positions index rows; this extension is a device for reading
an oriented word and cannot introduce duplicate row occurrences. -/
def extendRow (r : Row) (l : rowSupport r → Alphabet n) : Field → Alphabet n :=
  fun f => if h : f ∈ rowSupport r then l ⟨f,h⟩ else (0,true)

lemma row_extend (r : Row) (l : rowSupport r → Alphabet n) :
    TableModel.row rowSupport (extendRow n r l) r = ⟨r,l⟩ := by
  change (⟨r, fun f => extendRow n r l f.val⟩ : TableModel.Entry (A := Alphabet n) rowSupport) = ⟨r,l⟩
  congr 1
  funext f
  simp [extendRow,f.property]

def squareSide (s : Square n w) : Fin 4 → Dart n w :=
  let l := extendRow n (.inr (.inr s.1)) s.2.val
  ![letterDart n w (stepLetter n l (MasterGraph.first s.1)),
    letterDart n w (stepLetter n l (MasterGraph.second s.1)),
    letterDart n w (l (.inr (s.1,0))),letterDart n w (l (.inr (s.1,1)))]

lemma squareSide_start (s : Square n w) (i : Fin 4) :
    start n w (squareSide n w s i) = .inl () := by
  fin_cases i <;> exact start_letter n w _

lemma squareSide_end (s : Square n w) (i : Fin 4) :
    start n w (rev n w (squareSide n w s i)) = .inl () := by
  fin_cases i <;> exact start_letter n w (inverseLetter n _)

def topSide (a : TopPolygon n w) (i : Fin a.2.2.val.length) : Dart n w :=
  macroStep n w a.1 ((MacroGraph.ofCycle a.2.2.val a.2.2.property).adjacent i)

lemma topSide_closed (a : TopPolygon n w) (i : Fin a.2.2.val.length) :
    start n w (topSide n w a (finRotate _ i)) = start n w (rev n w (topSide n w a i)) := by
  rw [topSide,macroStep_start,topSide,macroStep_end]
  rfl

/-- The three actual kinds of faces AFTER radial top triangles have been
assembled and the closed macro walks split into simple cycles. Such assembly
and its genus preservation are separate obligations, not fields here. -/
abbrev Cell := FanTriangle n w ⊕ (TopPolygon n w ⊕ (Square n w ⊕ Six n d))

def size : Cell n w d → ℕ
  | .inl _ => 3
  | .inr (.inl a) => a.2.2.val.length
  | .inr (.inr (.inl _)) => 4
  | .inr (.inr (.inr _)) => 6

def side : (c : Cell n w d) → Fin (size n w d c) → Dart n w
  | .inl f => fanSide n w f
  | .inr (.inl a) => topSide n w a
  | .inr (.inr (.inl s)) => squareSide n w s
  | .inr (.inr (.inr s)) => fun i => letterDart n w (s.val i)

lemma size_positive (c : Cell n w d) : 0 < size n w d c := by
  rcases c with f | (a | (s | s))
  · change 0 < 3; decide
  · exact lt_of_lt_of_le (by decide : 0 < 3) a.2.2.property.three_le_length
  · change 0 < 4; decide
  · change 0 < 6; decide

lemma size_le (c : Cell n w d) : size n w d c ≤ 15 := by
  rcases c with f | (a | (s | s))
  · change 3 ≤ 15; decide
  · exact MacroGraph.cycle_perimeter a.2.2.val a.2.2.property
  · change 4 ≤ 15; decide
  · change 6 ≤ 15; decide

lemma side_closed (c : Cell n w d) (i : Fin (size n w d c)) :
    start n w (side n w d c (finRotate _ i)) = start n w (rev n w (side n w d c i)) := by
  rcases c with f | (a | (s | s))
  · exact fanSide_closed n w f i
  · exact topSide_closed n w a i
  · exact (squareSide_start n w s _).trans (squareSide_end n w s i).symm
  · exact (start_letter n w _).trans (start_letter n w (inverseLetter n _)).symm

def boundary : PictureSwitch.PolygonTarget.Boundary (Cell n w d) (Dart n w) (Vertex n w) where
  size := size n w d
  positive := size_positive n w d
  label := side n w d
  start := start n w
  rev := rev n w
  inv := rev_rev n w
  closed := side_closed n w d

/-- Fully specified indexed oriented boundaries for actual included rows.
This is a concrete instantiation of normal-picture cancellation, not an
abstract diagram carrying the desired fan bound or isoperimetry. -/
def target {A : Type*} [AddCommGroup A] (weight : Cell n w d → A) :=
  (boundary n w d).target weight (isApex n w) (radial n w)

lemma slot_injective (a : Top n w) : Function.Injective (slot n w a) := by
  intro i j h
  exact congrArg (fun b : Fan n w => b.val.1) h

/-- A simple top polygon visits each actual fan occurrence at most once.
Different point types remain different occurrences even if every letter in
their rows has the same value. -/
lemma top_apex_injective (a : TopPolygon n w) (i j : Fin a.2.2.val.length)
    (b : Fan n w) (hi : start n w (topSide n w a i) = .inr b)
    (hj : start n w (topSide n w a j) = .inr b) : i = j := by
  rw [topSide,macroStep_start] at hi hj
  let P := MacroGraph.ofCycle a.2.2.val a.2.2.property
  apply P.injective
  change macroVertex n w a.1 (P.vertex i) = .inr b at hi
  change macroVertex n w a.1 (P.vertex j) = .inr b at hj
  generalize hx : P.vertex i = x at hi ⊢
  generalize hy : P.vertex j = y at hj ⊢
  rcases x with ((p|l)|⟨⟩) <;> rcases y with ((q|m)|⟨⟩) <;>
    simp only [macroVertex,Sum.inl_ne_inr] at hi hj
  exact congrArg MacroGraph.point (slot_injective n w a.1 (Sum.inr.inj (hi.trans hj.symm)))

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ConeDecorationGroup.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {H : Type*} [_root_.Group H] (c : Dart n w → H)
  (hc : ∀ e, c (rev n w e) = (c e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => c (side n w d a i))).prod = 1)

include hc in
lemma stepLetter_value {a b : MasterGraph.Vertex} (s : MasterGraph.Step a b)
    (l : Field → Alphabet n) :
    c (letterDart n w (stepLetter n l s)) = s.value l (c ∘ letterDart n w) := by
  have hr : ∀ a, c (letterDart n w (inverseLetter n a)) = (c (letterDart n w a))⁻¹ :=
    fun a => hc (letterDart n w a)
  cases h : s.forward <;> simp only [stepLetter,MasterGraph.Step.value,h,
    Bool.false_eq_true,ite_false,ite_true,hr,Function.comp_apply]

include hc hcell in
lemma square_relator_value (l : Field → Alphabet n) (τ : TwoPath)
    (present : w (TableModel.row rowSupport l (.inr (.inr τ))) = true) :
    MasterGraph.squareWord l (c ∘ letterDart n w) τ = 1 := by
  let s : Square n w := ⟨τ,⟨fun f => l f.val,present⟩⟩
  let l' := extendRow n (.inr (.inr τ)) s.2.val
  have hf := hcell (.inr (.inr (.inl s)))
  change c (letterDart n w (stepLetter n l' (MasterGraph.first τ))) *
    (c (letterDart n w (stepLetter n l' (MasterGraph.second τ))) *
      (c (letterDart n w (l' (.inr (τ,0)))) *
        (c (letterDart n w (l' (.inr (τ,1)))) * 1))) = 1 at hf
  rw [stepLetter_value n w c hc,stepLetter_value n w c hc,mul_one] at hf
  have hl : ∀ f ∈ squareSupport τ, l' f = l f := by
    intro f hf
    simp only [l',extendRow,show f ∈ rowSupport (.inr (.inr τ)) from hf,dite_eq_left,s]
  have h1 := hl (MasterGraph.first τ).field (by simp [MasterGraph.first_field,squareSupport])
  have h2 := hl (MasterGraph.second τ).field (by simp [MasterGraph.second_field,squareSupport])
  have h3 := hl (.inr (τ,0)) (by simp [squareSupport])
  have h4 := hl (.inr (τ,1)) (by simp [squareSupport])
  simp only [MasterGraph.Step.value,Function.comp_apply,h1,h2,h3,h4] at hf
  simpa only [MasterGraph.squareWord,MasterGraph.Step.value,Function.comp_apply,mul_assoc] using hf

include hcell in
lemma six_relator_value (x : Fin 6 → Alphabet n) (present : d x = true) :
    (List.ofFn ((c ∘ letterDart n w) ∘ x)).prod = 1 := by
  exact hcell (.inr (.inr (.inr ⟨x,present⟩)))

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ConeFanCorner.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch PictureSwitch.PolygonTarget
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

def leftDart (f : FanTriangle n w) : Dart n w := (.inr ⟨f.1,fanLeft n w f⟩,true)
def rightDart (f : FanTriangle n w) : Dart n w := (.inr ⟨f.1,fanRight n w f⟩,true)

def dartPart (l : Dart n w) : Bool :=
  match l.1 with
  | .inl _ => false
  | .inr v => linePart v.2.val

lemma left_part (f : FanTriangle n w) : dartPart n w (leftDart n w f) = false := rfl
lemma right_part (f : FanTriangle n w) : dartPart n w (rightDart n w f) = true := rfl

lemma endpoints_injective {f g : FanTriangle n w}
    (hl : leftDart n w f = leftDart n w g) (hr : rightDart n w f = rightDart n w g) : f = g := by
  rcases f with ⟨b,e⟩; rcases g with ⟨c,k⟩
  have hb : b = c := Sum.inr.inj (congrArg (start n w) hl)
  subst c
  have hleft : fanLeft n w ⟨b,e⟩ = fanLeft n w ⟨b,k⟩ :=
    (radialLabel_bijective n w b).1 (Subtype.ext hl)
  have hright : fanRight n w ⟨b,e⟩ = fanRight n w ⟨b,k⟩ :=
    (radialLabel_bijective n w b).1 (Subtype.ext hr)
  have he : e = k := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Sum.inl.inj (congrArg Subtype.val hleft)
    · exact Sum.inr.inj (congrArg Subtype.val hright)
  cases he
  rfl

def corner (f : FanTriangle n w) (o : Bool) : (boundary n w d).Side :=
  ⟨.inl f,o,if o then (0 : Fin 3) else (2 : Fin 3)⟩

def cornerOut (f : FanTriangle n w) (o : Bool) : Dart n w :=
  if o then leftDart n w f else rightDart n w f

def cornerIn (f : FanTriangle n w) (o : Bool) : Dart n w :=
  if o then rightDart n w f else leftDart n w f

lemma corner_label (f : FanTriangle n w) (o : Bool) :
    (boundary n w d).sideLabel (corner n w d f o) = cornerOut n w f o := by
  cases o <;> rfl

lemma corner_previous_label (f : FanTriangle n w) (o : Bool) :
    rev n w ((boundary n w d).sideLabel ((boundary n w d).next⁻¹ (corner n w d f o))) =
      cornerIn n w f o := by
  cases o <;> rfl

lemma corner_start (f : FanTriangle n w) (o : Bool) :
    start n w ((boundary n w d).sideLabel (corner n w d f o)) = .inr f.1 := by
  cases o <;> rfl

/-- These are precisely the two orientations of the apex corner of an
actual indexed fan triangle. No quotient by generator labels is made. -/
lemma apex_side_corner (f : FanTriangle n w) (o : Bool) (i : Fin 3)
    (ha : isApex n w (start n w ((boundary n w d).sideLabel ⟨.inl f,o,i⟩)) = true) :
    (⟨.inl f,o,i⟩ : (boundary n w d).Side) = corner n w d f o := by
  cases o <;> fin_cases i
  · cases ha
  · simp [Boundary.sideLabel,boundary,side,fanSide,rev_letter,start_letter,isApex] at ha
  · rfl
  · rfl
  · simp [Boundary.sideLabel,boundary,side,fanSide,start_letter,isApex] at ha
  · cases ha

lemma corner_bipartite (f : FanTriangle n w) (o : Bool) :
    dartPart n w (cornerOut n w f o) ≠ dartPart n w (cornerIn n w f o) := by
  cases o
  · change true ≠ false
    decide
  · change false ≠ true
    decide

/-- A reversed pair of apex corner ports determines the SAME fan triangle
with opposite orientation. This is the actual simple bipartite fan graph
fact that rules out a triangle-only two-step link in a reduced picture. -/
lemma reverse_corner_unique {f g : FanTriangle n w} {o p : Bool}
    (hout : cornerOut n w f o = cornerIn n w g p)
    (hin : cornerIn n w f o = cornerOut n w g p) : g = f ∧ p = !o := by
  cases o <;> cases p
  · have he := congrArg (dartPart n w) hout
    cases he
  · exact ⟨(endpoints_injective n w hin hout).symm,rfl⟩
  · exact ⟨(endpoints_injective n w hout hin).symm,rfl⟩
  · have he := congrArg (dartPart n w) hout
    cases he

lemma reverse_corner_index (f : FanTriangle n w) (o : Bool) :
    (boundary n w d).next⁻¹ (corner n w d f (!o)) =
      (boundary n w d).opposite (corner n w d f o) := by
  cases o <;> rfl

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ConeFanGroup.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate
variable {H : Type*} [_root_.Group H]

lemma Path.eval_potential (U : Vertex → H) (l : Field → H)
    {a b : Vertex} (p : Path a b)
    (h : ∀ f ∈ p.fields, U (source f) * l f = U (target f)) :
    U a * p.eval l id = U b := by
  induction p with
  | nil => simp [Path.eval]
  | @cons a b c s p ih =>
    have hs := h s.field List.mem_cons_self
    have ht : U a * s.value l id = U b := by
      cases hh : s.forward
      · obtain ⟨ha,hb⟩ := s.endpoints_neg hh
        rw [ha,hb] at hs
        simpa only [Step.value,hh,Bool.false_eq_true,ite_false,id_eq] using
          (eq_mul_inv_iff_mul_eq.mpr hs).symm
      · obtain ⟨ha,hb⟩ := s.endpoints_pos hh
        rw [ha,hb] at hs
        simpa only [Step.value,hh,ite_true,id_eq] using hs
    rw [Path.eval,← mul_assoc,ht]
    exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf))

lemma Path.eval_comp {n : ℕ} (l : Field → LetterPresentation.Alphabet n)
    (r : LetterPresentation.Alphabet n → H) {a b : Vertex} (p : Path a b) :
    p.eval (r ∘ l) id = p.eval l r := by
  induction p with
  | nil => rfl
  | cons s p ih => simp only [Path.eval,Step.value,Function.comp_apply,id_eq,ih]

end MasterGraph
namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {H : Type*} [_root_.Group H] (c : Dart n w → H)
  (hc : ∀ e, c (rev n w e) = (c e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => c (side n w d a i))).prod = 1)

def radialValue (b : Fan n w) (v : FanVertex b.val.1) : H := c (.inr ⟨b,v⟩,true)

include hc hcell in
lemma fanTriangle_relation (f : FanTriangle n w) :
    radialValue n w c f.1 (fanLeft n w f) * c (letterDart n w (fanLetter n w f)) =
      radialValue n w c f.1 (fanRight n w f) := by
  have he := hcell (.inl f)
  change c (.inr ⟨f.1,fanLeft n w f⟩,true) *
    (c (letterDart n w (fanLetter n w f)) *
      (c (.inr ⟨f.1,fanRight n w f⟩,false) * 1)) = 1 at he
  have hr := hc (.inr ⟨f.1,fanRight n w f⟩,true)
  change c (.inr ⟨f.1,fanRight n w f⟩,false) = _ at hr
  rw [hr,mul_one,← mul_assoc] at he
  exact mul_inv_eq_one.mp he

def fanPotential (b : Fan n w) : MasterGraph.Vertex → H
  | .inl v => if hv : IsFanVertex b.val.1 v then radialValue n w c b ⟨v,hv⟩ else 1
  | .inr _ => 1

include hc hcell in
lemma fanPotential_edge (b : Fan n w) (e : IncidenceTemplate.Edge) (he : e ∈ fan b.val.1) :
    fanPotential n w c b (MasterGraph.source (.inl e)) *
      c (letterDart n w (b.val.2 ⟨.inl e,by simpa [rowSupport] using he⟩)) =
    fanPotential n w c b (MasterGraph.target (.inl e)) := by
  have hf := fanTriangle_relation n w d c hc hcell ⟨b,⟨e,he⟩⟩
  simpa only [fanPotential,MasterGraph.source,MasterGraph.target,
    dite_eq_left (edge_fan_vertices e b.val.1 he).1,
    dite_eq_left (edge_fan_vertices e b.val.1 he).2,
    fanLetter,fanLeft,fanRight] using hf

include hc hcell in
lemma fan_relator_value (l : Field → Alphabet n) (i : Fin 7)
    (present : w (TableModel.row rowSupport l (.inl i)) = true)
    (v : MasterGraph.Vertex) (p : MasterGraph.Path v v)
    (fields : p.fields.toFinset ⊆ rowSupport (.inl i)) :
    p.eval l (c ∘ letterDart n w) = 1 := by
  let b : Fan n w := ⟨⟨i,fun f => l f.val⟩,present⟩
  have hp : fanPotential n w c b v * p.eval ((c ∘ letterDart n w) ∘ l) id =
      fanPotential n w c b v := by
    apply p.eval_potential
    intro f hf
    have hh : f ∈ (fan i).map Function.Embedding.inl := fields (List.mem_toFinset.mpr hf)
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hh
    exact fanPotential_edge n w d c hc hcell b e he
  rw [MasterGraph.Path.eval_comp] at hp
  exact mul_left_cancel (hp.trans (mul_one _).symm)

end ConeSkeleton
end HyperbolicObstruction
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ConeWalkTarget.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Actual non-top cells; these faces must not be split during macro surgery. -/
abbrev FrozenCell := FanTriangle n w ⊕ (Square n w ⊕ Six n d)

def frozenCell : FrozenCell n w d → Cell n w d
  | .inl f => .inl f
  | .inr e => .inr (.inr e)

def frozenBoundary : PolygonTarget.Boundary (FrozenCell n w d) (Dart n w) (Vertex n w) where
  size c := size n w d (frozenCell n w d c)
  positive cell := size_positive n w d (frozenCell n w d cell)
  label c := side n w d (frozenCell n w d c)
  start := start n w
  rev := rev n w
  inv := rev_rev n w
  closed cell := side_closed n w d (frozenCell n w d cell)

abbrev WalkStep := (Top n w × MacroGraph.graph.Dart) ⊕ (frozenBoundary n w d).Side
abbrev WalkKind := Top n w ⊕ FrozenCell n w d
abbrev WalkVertex := (Top n w × MacroGraph.Vertex) ⊕ Vertex n w

def walkKind : WalkStep n w d → WalkKind n w d
  | .inl s => .inl s.1
  | .inr s => .inr s.1

def walkFree : WalkKind n w d → Bool
  | .inl _ => true
  | .inr _ => false

def walkFront : WalkStep n w d → WalkVertex n w
  | .inl s => .inl (s.1,s.2.fst)
  | .inr s => .inr (start n w ((frozenBoundary n w d).sideLabel s))

def walkBack : WalkStep n w d → WalkVertex n w
  | .inl s => .inl (s.1,s.2.snd)
  | .inr s => .inr (start n w (rev n w ((frozenBoundary n w d).sideLabel s)))

def walkVertex : WalkVertex n w → Vertex n w
  | .inl s => macroVertex n w s.1 s.2
  | .inr v => v

def walkLabel : WalkStep n w d → Dart n w
  | .inl s => macroStep n w s.1 s.2.adj
  | .inr s => (frozenBoundary n w d).sideLabel s

def walkOpposite : WalkStep n w d → WalkStep n w d
  | .inl s => .inl (s.1,s.2.symm)
  | .inr s => .inr ((frozenBoundary n w d).opposite s)

lemma walkOpposite_kind (s : WalkStep n w d) :
    walkKind n w d (walkOpposite n w d s) = walkKind n w d s := by
  cases s <;> rfl

lemma walkOpposite_label (s : WalkStep n w d) :
    walkLabel n w d (walkOpposite n w d s) = rev n w (walkLabel n w d s) := by
  rcases s with s | s
  · exact macroStep_reverse n w s.1 s.2.adj
  · exact (frozenBoundary n w d).edge_opposite s

lemma walkOpposite_front (s : WalkStep n w d) :
    walkFront n w d (walkOpposite n w d s) = walkBack n w d s := by
  rcases s with s | s
  · rfl
  · change Sum.inr (start n w ((frozenBoundary n w d).sideLabel
        ((frozenBoundary n w d).opposite s))) = _
    rw [(frozenBoundary n w d).edge_opposite]; rfl

lemma walkOpposite_back (s : WalkStep n w d) :
    walkBack n w d (walkOpposite n w d s) = walkFront n w d s := by
  rcases s with s | s
  · rfl
  · change Sum.inr (start n w (rev n w ((frozenBoundary n w d).sideLabel
        ((frozenBoundary n w d).opposite s)))) = _
    rw [(frozenBoundary n w d).edge_opposite]
    change Sum.inr (start n w (rev n w (rev n w _))) = _
    rw [rev_rev]; rfl

lemma walk_loopless (s : WalkStep n w d) (hs : walkFree n w d (walkKind n w d s) = true) :
    walkFront n w d s ≠ walkBack n w d s := by
  rcases s with s | s
  · intro he
    exact s.2.fst_ne_snd (congrArg Prod.snd (Sum.inl.inj he))
  · cases hs

lemma walk_simple (s t : WalkStep n w d) (hs : walkFree n w d (walkKind n w d s) = true)
    (hk : walkKind n w d s = walkKind n w d t)
    (hf : walkFront n w d s = walkFront n w d t)
    (hb : walkBack n w d s = walkBack n w d t) : s = t := by
  rcases s with s | s
  · rcases t with t | t
    · have hf' : s.2.fst = t.2.fst :=
        congrArg (fun q : Top n w × MacroGraph.Vertex => q.2) (Sum.inl.inj hf)
      have hb' : s.2.snd = t.2.snd :=
        congrArg (fun q : Top n w × MacroGraph.Vertex => q.2) (Sum.inl.inj hb)
      exact congrArg Sum.inl (Prod.ext (Sum.inl.inj hk)
        (SimpleGraph.Dart.ext s.2 t.2 (Prod.ext hf' hb')))
    · cases hk
  · cases hs

variable {A : Type*} [AddCommGroup A]

/-- A frozen oriented face contributes its cellular coefficient once, at its
zero-th POSITION, not once per side. Top steps contribute their individually
indexed oriented elementary cone triangles. -/
def walkWeight (c : Top n w → MacroGraph.graph.Dart → A) (f : FrozenCell n w d → A) :
    WalkStep n w d → A
  | .inl s => c s.1 s.2
  | .inr s => if s.2.2.val = 0 then (frozenBoundary n w d).weight f s else 0

lemma walkWeight_opposite (c : Top n w → MacroGraph.graph.Dart → A)
    (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A) (s : WalkStep n w d) :
    walkWeight n w d c f s + walkWeight n w d c f (walkOpposite n w d s) = 0 := by
  rcases s with s | ⟨s,b,i⟩
  · change c s.1 s.2 + c s.1 s.2.symm = 0
    rw [hc,add_neg_cancel]
  · by_cases hi : i.val = 0 <;> cases b <;> simp [walkWeight,walkOpposite,PolygonTarget.Boundary.opposite,
      PolygonTarget.Boundary.weight,hi]

/-- Literal target for the actual top occurrences and their subdivided macro
edges. No simple-cycle or normal-picture assertion is included in this data.
In particular two DISTINCT top polygons using a common indexed cone side are
recognized as cancellable. -/
def walkTarget (c : Top n w → MacroGraph.graph.Dart → A)
    (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A) :
    WalkCellTarget (WalkStep n w d) (WalkKind n w d) (WalkVertex n w)
      (Dart n w) (Vertex n w) A where
  kind := walkKind n w d
  free := walkFree n w d
  front := walkFront n w d
  back := walkBack n w d
  vertex := walkVertex n w
  label := walkLabel n w d
  start := start n w
  rev := rev n w
  rev_rev := rev_rev n w
  front_label := by
    rintro (s | s)
    · exact macroStep_start n w s.1 s.2.adj
    · rfl
  back_label := by
    rintro (s | s)
    · exact macroStep_end n w s.1 s.2.adj
    · rfl
  opposite := walkOpposite n w d
  opposite_kind := walkOpposite_kind n w d
  opposite_front := walkOpposite_front n w d
  opposite_back := walkOpposite_back n w d
  opposite_label := walkOpposite_label n w d
  loopless := walk_loopless n w d
  simple := walk_simple n w d
  weight := walkWeight n w d c f
  opposite_weight := fun s _ => walkWeight_opposite n w d c hc f s

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/MacroRadialIndex.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)

/-- Read only the indexed radial port, not its numerical letter assignment,
back into the subdivided macro template. -/
def radialTemplate : Dart n w → Option (MacroGraph.Vertex × MacroGraph.Vertex)
  | (.inl _,_) => none
  | (.inr ⟨b,v⟩,true) => some (MacroGraph.point b.val.1,
      match v.val with | .inl _ => .inr () | .inr l => .inl (.inr l))
  | (.inr _,false) => none

lemma macroStep_radialTemplate (a : Top n w) (e : MacroGraph.graph.Dart)
    (ha : isApex n w (start n w (macroStep n w a e.adj)) = true) :
    radialTemplate n w (macroStep n w a e.adj) = some e.toProd := by
  rcases e with ⟨⟨u,v⟩,h⟩
  change MacroGraph.Adjacent u v at h
  change isApex n w (start n w (macroStep n w a h)) = true at ha
  change radialTemplate n w (macroStep n w a h) = some (u,v)
  rw [macroStep_start] at ha
  rcases u with ((i|l)|⟨⟩)
  · rcases v with ((j|m)|⟨⟩)
    · exact h.elim
    · rfl
    · have hi : i = 3 := h; subst i; rfl
  · cases ha
  · cases ha

lemma macroStep_radial_injective (a : Top n w) (e k : MacroGraph.graph.Dart)
    (ha : isApex n w (start n w (macroStep n w a e.adj)) = true)
    (h : macroStep n w a e.adj = macroStep n w a k.adj) : e = k := by
  have hb : isApex n w (start n w (macroStep n w a k.adj)) = true := by rw [← h]; exact ha
  have hh := congrArg (radialTemplate n w) h
  rw [macroStep_radialTemplate n w a e ha,macroStep_radialTemplate n w a k hb] at hh
  exact SimpleGraph.Dart.ext e k (Option.some.inj hh)

lemma macroVertex_at_apex (a : Top n w) (u : MacroGraph.Vertex) (b : Fan n w)
    (h : macroVertex n w a u = .inr b) : u = MacroGraph.point b.val.1 := by
  rcases u with ((i|l)|⟨⟩)
  · have hb : slot n w a i = b := Sum.inr.inj h
    have hi := congrArg (fun b : Fan n w => b.val.1) hb
    exact congrArg MacroGraph.point hi
  · cases h
  · cases h

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Occurrence.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate
namespace Occurrences

/-- Table types and the incidence of all seven fan slots of every top. Fans
are indexed once, including those used by more than one top. -/
abbrev Shape (s u q : ℕ) := Σ t : Fin u → Fin 7,
  (Fin s → (i : Fin 7) → {b : Fin u // t b = i}) × (Fin q → TwoPath)

abbrev Entry (A : Type*) := TableModel.Entry (A := A) rowSupport ⊕ (Fin 6 → A)

def probability (α β δ : ℝ) (A : Type*) [Fintype A] : Entry A → ℝ
  | .inl e => actualProbability α β δ A e.1
  | .inr _ => SixTable.probability (A := A) δ

lemma probability_mem {α β δ : ℝ} {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) (e : Entry A) :
    probability α β δ A e ∈ Set.Icc (0:ℝ) 1 := by
  cases e with
  | inl e => exact actualProbability_mem ha hb hd e.1
  | inr _ => exact SixTable.probability_mem hd


end Occurrences
end IncidenceTemplate
end HyperbolicObstruction
end
end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Shape.lean
section

namespace OAI

noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate
namespace Occurrences

namespace Shape
variable {s u q v : ℕ} (T : Shape s u q)

/-- Literal field positions in source diagram:rank. -/
abbrev Pos (v : ℕ) := Fin s ⊕ ((Σ b : Fin u, rowSupport (.inl (T.1 b))) ⊕
  ((Σ e : Fin q, squareSupport (T.2.2 e)) ⊕ (Fin v × Fin 6)))

abbrev Trial (s u q v : ℕ) := Fin s ⊕ (Fin u ⊕ (Fin q ⊕ Fin v))

def coreCoord (a : Fin s) (e : Edge) : T.Pos v :=
  if he : isLoose e then .inl a else
    .inr (.inl ⟨(T.2.1 a (pointOfRepresentative e.val.1)).val,
      ⟨.inl e, by
        simp only [rowSupport,Finset.mem_map,Function.Embedding.inl_apply,
          Sum.inl.injEq]
        refine ⟨e,?_,rfl⟩
        simp only [fan,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨(T.2.1 a (pointOfRepresentative e.val.1)).property.symm,he⟩⟩⟩)

def topCoord (a : Fin s) (f : rowSupport (.inr (.inl ()))) : T.Pos v :=
  match f with
  | ⟨.inl e,_⟩ => T.coreCoord a e
  | ⟨.inr _,h⟩ => False.elim (by simp [rowSupport] at h)

/-- Every position refers to the original arrays. A top is its independent
mark, not a new independent copy of its correlated fan entries. -/
def row {A : Type*} (σ : T.Pos v → A) : Trial s u q v → Entry A
  | .inl a => .inl ⟨.inr (.inl ()),fun f => σ (T.topCoord a f)⟩
  | .inr (.inl b) => .inl ⟨.inl (T.1 b),fun f => σ (.inr (.inl ⟨b,f⟩))⟩
  | .inr (.inr (.inl e)) => .inl ⟨.inr (.inr (T.2.2 e)),fun f => σ (.inr (.inr (.inl ⟨e,f⟩)))⟩
  | .inr (.inr (.inr e)) => .inr (fun i => σ (.inr (.inr (.inr (e,i)))))

def cost (α β δ : ℝ) : Trial s u q v → ℝ
  | .inl _ => -actualRowCost α β δ (.inr (.inl ()))
  | .inr (.inl b) => -actualRowCost α β δ (.inl (T.1 b))
  | .inr (.inr (.inl e)) => -actualRowCost α β δ (.inr (.inr (T.2.2 e)))
  | .inr (.inr (.inr _)) => -3-δ

lemma probability_row {A : Type*} [Fintype A] (α β δ : ℝ) (σ : T.Pos v → A)
    (r : Trial s u q v) : probability α β δ A (T.row σ r) =
      (Fintype.card A:ℝ)^(T.cost α β δ r) := by
  rcases r with a | (b | (e | e)) <;> rfl

lemma square_card (τ : TwoPath) : (squareSupport τ).card = 4 := by
  simp [squareSupport,twoPath_ne τ]

lemma cardinal_positions : Fintype.card (T.Pos v) = s + (∑ b, (fan (T.1 b)).card) + 4*q + 6*v := by
  rw [← Nat.card_eq_fintype_card]
  simp only [Pos, Nat.card_sum, Nat.card_sigma, Nat.card_prod, Nat.card_fin]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, rowSupport, Finset.card_map,
    square_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Cancellation of the field count with the exact negative Bernoulli costs.
This is the source rank budget, with p=3-beta and f=2-alpha. -/
lemma rank_budget (α β δ : ℝ) : (Fintype.card (T.Pos v):ℝ) + ∑ r : Trial s u q v, T.cost α β δ r =
    ((3-β)-7*(2-α))*s + (2-α)*u + (2-δ)*q + (3-δ)*v := by
  rw [cardinal_positions]
  simp only [cost,Fintype.sum_sum_type,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,actualRowCost,rowCost,rowSurcharge]
  push_cast
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- The source good-rank condition for this literal collection shape. -/
def Good {n : ℕ} (α β δ : ℝ) (w : Entry (SymmetricAlphabet n) → Bool) : Prop :=
  ∀ σ : T.Pos v → SymmetricAlphabet n,
    Function.Injective (T.row σ) → BernoulliCandidates.Present T.row w σ →
      (Coincidence.unsignedRank σ : ℝ) ≤
        ((3-β)-7*(2-α))*s + (2-α)*u + (2-δ)*q + (3-δ)*v

instance {n : ℕ} (α β δ : ℝ) : DecidablePred (T.Good (v := v) (n := n) α β δ) :=
  fun _ => Classical.propDecidable _

lemma not_good_iff {n : ℕ} (α β δ : ℝ) (w : Entry (SymmetricAlphabet n) → Bool) :
    ¬T.Good (v := v) α β δ w ↔ Coincidence.RankBad (T.row (v := v)) (∑ r : Trial s u q v, T.cost α β δ r) w := by
  classical
  simp only [Good,Coincidence.RankBad,T.rank_budget,not_forall,not_le]
  aesop

/-- Source diagram:rank for a fixed shape, uniformly over all literal signed
assignments and all distinct actual trials. -/
theorem bad_bound {n : ℕ} {α β δ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) :
    (FiniteLaw.bernoulliProduct (probability α β δ (SymmetricAlphabet n))
      (probability_mem ha hb hd)).prob (fun w => ¬T.Good (v := v) α β δ w) ≤
      Coincidence.rankRate (Fintype.card (T.Pos v)) (∑ r : Trial s u q v, T.cost α β δ r)
        (Fintype.card (SymmetricAlphabet n)) := by
  classical
  simp_rw [T.not_good_iff]
  exact Coincidence.rank_bad_bound T.row _ _ (T.cost α β δ) (T.probability_row α β δ)

end Shape
end Occurrences
end IncidenceTemplate
end HyperbolicObstruction
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ActualOccurrenceShape.lean
section

namespace OAI

noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

noncomputable instance : Fintype (Top n w) := Fintype.ofFinite _
noncomputable instance : Fintype (Fan n w) := Fintype.ofFinite _
noncomputable instance : Fintype (Square n w) := Fintype.ofFinite _
noncomputable instance : Fintype (Six n d) := Fintype.ofFinite _

abbrev enumTop := Fintype.equivFin (Top n w)
abbrev enumFan := Fintype.equivFin (Fan n w)
abbrev enumSquare := Fintype.equivFin (Square n w)
abbrev enumSix := Fintype.equivFin (Six n d)

/-- One index for every actual included trial, with all seven fan slots and
no duplication of a top by its boundary cycle or by decoration coordinates. -/
def occurrenceShape : Occurrences.Shape (Fintype.card (Top n w))
    (Fintype.card (Fan n w)) (Fintype.card (Square n w)) :=
  ⟨fun b => ((enumFan n w).symm b).val.1,
    (fun a i => ⟨enumFan n w (slot n w ((enumTop n w).symm a) i), by
      simp only [Equiv.symm_apply_apply]; rfl⟩),
    fun e => ((enumSquare n w).symm e).1⟩

/-- The literal signed values at original field positions. -/
def occurrenceValues : (occurrenceShape n w).Pos (Fintype.card (Six n d)) → Alphabet n
  | .inl a => ((enumTop n w).symm a).val loose
  | .inr (.inl ⟨b,f⟩) => ((enumFan n w).symm b).val.2 f
  | .inr (.inr (.inl ⟨e,f⟩)) => ((enumSquare n w).symm e).2.val f
  | .inr (.inr (.inr (e,i))) => ((enumSix n d).symm e).val i

lemma loose_unique (e : IncidenceTemplate.Edge) (he : isLoose e) : e = loose := by
  exact Subtype.ext he

lemma fan_value_congr {b b' : Fan n w} (hb : b = b') (e : IncidenceTemplate.Edge)
    (he : Sum.inl e ∈ rowSupport (.inl b.val.1))
    (he' : Sum.inl e ∈ rowSupport (.inl b'.val.1)) :
    b.val.2 ⟨.inl e,he⟩ = b'.val.2 ⟨.inl e,he'⟩ := by
  cases hb
  rfl

lemma occurrence_core_value (a : Fin (Fintype.card (Top n w))) (e : IncidenceTemplate.Edge) :
    occurrenceValues n w d ((occurrenceShape n w).coreCoord a e) = ((enumTop n w).symm a).val e := by
  unfold Occurrences.Shape.coreCoord
  split_ifs with he
  · change ((enumTop n w).symm a).val loose = _
    rw [loose_unique e he]
  · apply fan_value_congr n w ((enumFan n w).symm_apply_apply
      (slot n w ((enumTop n w).symm a) (pointOfRepresentative e.val.1))) e
    simp [rowSupport, slot, fan]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl, he⟩

abbrev OccurrenceTrial := Occurrences.Shape.Trial (Fintype.card (Top n w))
  (Fintype.card (Fan n w)) (Fintype.card (Square n w)) (Fintype.card (Six n d))

def occurrenceTrial : OccurrenceTrial n w d → Occurrences.Entry (Alphabet n)
  | .inl a => .inl (TableModel.row rowSupport (extendCore n ((enumTop n w).symm a).val) (.inr (.inl ())))
  | .inr (.inl b) => .inl ⟨.inl ((enumFan n w).symm b).val.1, ((enumFan n w).symm b).val.2⟩
  | .inr (.inr (.inl e)) => .inl ⟨.inr (.inr ((enumSquare n w).symm e).1), ((enumSquare n w).symm e).2.val⟩
  | .inr (.inr (.inr e)) => .inr ((enumSix n d).symm e).val

lemma occurrence_row (r : OccurrenceTrial n w d) :
    (occurrenceShape n w).row (occurrenceValues n w d) r = occurrenceTrial n w d r := by
  rcases r with a | (b | (e | e))
  · apply congrArg Sum.inl
    change (⟨.inr (.inl ()),_⟩ : TableModel.Entry rowSupport) = ⟨.inr (.inl ()),_⟩
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    funext f
    rcases f with ⟨f,hf⟩
    rcases f with e | g
    · exact occurrence_core_value n w d a e
    · simp [rowSupport] at hf
  · rfl
  · rfl
  · rfl

lemma occurrenceTrial_injective : Function.Injective (occurrenceTrial n w d) := by
  intro x y h
  rcases x with a | (b | (e | f)) <;> rcases y with a' | (b' | (e' | f'))
  · apply congrArg Sum.inl
    apply (enumTop n w).symm.injective
    apply Subtype.ext
    exact top_row_injective n (Sum.inl.inj h)
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · cases h
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · apply congrArg (Sum.inr ∘ Sum.inl)
    apply (enumFan n w).symm.injective
    apply Subtype.ext
    have hh := Sum.inl.inj h
    change (⟨.inl _,_⟩ : TableModel.Entry rowSupport) = ⟨.inl _,_⟩ at hh
    have hb := Sum.inl.inj (congrArg Sigma.fst hh)
    apply Sigma.ext hb
    exact (Sigma.mk.inj_iff.mp hh).2
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · cases h
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · apply congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl)
    apply (enumSquare n w).symm.injective
    have hinj : Function.Injective (fun x : Square n w =>
        (⟨.inr (.inr x.1),x.2.val⟩ : TableModel.Entry rowSupport)) := by
      rintro ⟨e,⟨v,hv⟩⟩ ⟨e',⟨v',hv'⟩⟩ hh
      have he : e = e' := Sum.inr.inj (Sum.inr.inj (congrArg Sigma.fst hh))
      subst e'
      have hvv : v = v' := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
      subst v'
      rfl
    exact hinj (Sum.inl.inj h)
  · cases h
  · cases h
  · cases h
  · cases h
  · apply congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr)
    apply (enumSix n d).symm.injective
    exact Subtype.ext (Sum.inr.inj h)

lemma occurrence_row_injective : Function.Injective ((occurrenceShape n w).row (occurrenceValues n w d)) := by
  intro x y h
  rw [occurrence_row,occurrence_row] at h
  exact occurrenceTrial_injective n w d h

lemma occurrence_present : BernoulliCandidates.Present (occurrenceShape n w).row
    (Sum.elim w d) (occurrenceValues n w d) := by
  intro r
  rw [occurrence_row]
  rcases r with a | (b | (e | e))
  · exact ((enumTop n w).symm a).property.1
  · exact ((enumFan n w).symm b).property
  · exact ((enumSquare n w).symm e).2.property
  · exact ((enumSix n d).symm e).property

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RankCollection.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate.Occurrences

instance shapeFintype (s u q : ℕ) : Fintype (Shape s u q) := by
  classical
  unfold Shape
  letI (t : Fin u → Fin 7) : Fintype ((Fin s → (i : Fin 7) → {b : Fin u // t b = i}) ×
      (Fin q → TwoPath)) := inferInstance
  infer_instance

/-- Each count is bounded separately. Thus every collection of at most M
occurrences is included, with all its retained fan slots. This harmless stronger
finite family needs no union over diagram copies or equality guesses. -/
abbrev BoundedShape (M : ℕ) := Σ s : Fin (M+1), Σ u : Fin (M+1),
  Σ q : Fin (M+1), Σ _ : Fin (M+1), Shape s u q

instance (M : ℕ) : Fintype (BoundedShape M) := by
  classical
  unfold BoundedShape
  infer_instance

namespace BoundedShape
variable {M : ℕ} (b : BoundedShape M)
abbrev tops := b.1.val
abbrev fans := b.2.1.val
abbrev squares := b.2.2.1.val
abbrev sixes := b.2.2.2.1.val
abbrev shape : Shape b.tops b.fans b.squares := b.2.2.2.2

def Good {n : ℕ} (α β δ : ℝ) (w : Entry (SymmetricAlphabet n) → Bool) :=
  b.shape.Good (v := b.sixes) α β δ w
instance {n : ℕ} (α β δ : ℝ) : DecidablePred (b.Good (n := n) α β δ) :=
  fun _ => Classical.propDecidable _

def rate (α β δ N : ℝ) : ℝ :=
  Coincidence.rankRate (Fintype.card (b.shape.Pos b.sixes))
    (∑ r : Shape.Trial b.tops b.fans b.squares b.sixes, b.shape.cost α β δ r) N

lemma rate_nonneg (α β δ : ℝ) {N : ℝ} (hN : 0 ≤ N) : 0 ≤ b.rate α β δ N :=
  Coincidence.rankRate_nonneg _ _ hN

lemma rate_tendsto (α β δ : ℝ) : Tendsto (b.rate α β δ) atTop (𝓝 0) :=
  Coincidence.rankRate_tendsto _ _

lemma bad_bound {n : ℕ} {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) :
    (FiniteLaw.bernoulliProduct (probability α β δ (SymmetricAlphabet n))
      (probability_mem ha hb hd)).prob (fun w => ¬b.Good α β δ w) ≤
      b.rate α β δ (Fintype.card (SymmetricAlphabet n)) :=
  b.shape.bad_bound ha hb hd
end BoundedShape

/-- The exact source diagram:rank conclusion at any fixed finite size. -/
def GoodUpTo (M : ℕ) {n : ℕ} (α β δ : ℝ) (w : Entry (SymmetricAlphabet n) → Bool) :=
  ∀ b : BoundedShape M, b.Good α β δ w
instance (M : ℕ) {n : ℕ} (α β δ : ℝ) : DecidablePred (GoodUpTo M (n := n) α β δ) :=
  fun _ => Classical.propDecidable _

def rankRate (M : ℕ) (α β δ N : ℝ) : ℝ := ∑ b : BoundedShape M, b.rate α β δ N

lemma rankRate_nonneg (M : ℕ) (α β δ : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ rankRate M α β δ N := Finset.sum_nonneg fun b _ => b.rate_nonneg α β δ hN

lemma rankRate_tendsto (M : ℕ) (α β δ : ℝ) : Tendsto (rankRate M α β δ) atTop (𝓝 0) := by
  unfold rankRate
  simpa only [rankRate,Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ : Finset (BoundedShape M)) (fun b _ => b.rate_tendsto α β δ)

/-- The bounded-rank bad-event probability tends to zero, with literal costs
and original full probability space. -/
theorem rank_bad_bound (M : ℕ) {n : ℕ} {α β δ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) :
    (FiniteLaw.bernoulliProduct (probability α β δ (SymmetricAlphabet n))
      (probability_mem ha hb hd)).prob (fun w => ¬GoodUpTo M α β δ w) ≤
      rankRate M α β δ (Fintype.card (SymmetricAlphabet n)) := by
  classical
  simp only [GoodUpTo,not_forall]
  exact (FiniteLaw.prob_exists_le _ _).trans (Finset.sum_le_sum fun b _ => b.bad_bound ha hb hd)

lemma GoodUpTo.rank_bound {M n s u q v : ℕ} {α β δ : ℝ}
    {w : Entry (SymmetricAlphabet n) → Bool} (h : GoodUpTo M α β δ w)
    (T : Shape s u q) (hs : s ≤ M) (hu : u ≤ M) (hq : q ≤ M) (hv : v ≤ M) :
    T.Good (v := v) α β δ w :=
  h ⟨⟨s,Nat.lt_succ_of_le hs⟩,⟨u,Nat.lt_succ_of_le hu⟩,
    ⟨q,Nat.lt_succ_of_le hq⟩,⟨v,Nat.lt_succ_of_le hv⟩,T⟩

lemma GoodUpTo.mono {M L n : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w) (hLM : L ≤ M) : GoodUpTo L α β δ w := by
  intro b
  exact h.rank_bound b.shape ((Nat.le_of_lt_succ b.1.isLt).trans hLM)
    ((Nat.le_of_lt_succ b.2.1.isLt).trans hLM)
    ((Nat.le_of_lt_succ b.2.2.1.isLt).trans hLM)
    ((Nat.le_of_lt_succ b.2.2.2.1.isLt).trans hLM)

end IncidenceTemplate.Occurrences
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RankSelection.lean
section

namespace OAI

noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace FiniteLaw

lemma bernoulliProduct_sum_expect {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (f : (I ⊕ J → Bool) → ℝ) :
    (bernoulliProduct (Sum.elim p q) (fun i => by cases i <;> simp_all)).expect f =
      ((bernoulliProduct p hp).prod (bernoulliProduct q hq)).expect
        (fun z => f (Sum.elim z.1 z.2)) := by
  unfold expect
  rw [← (Equiv.sumArrowEquivProdArrow I J Bool).symm.sum_comp
    (fun w => (bernoulliProduct (Sum.elim p q) _).mass w * f w)]
  apply Finset.sum_congr rfl
  intro z _
  simp only [bernoulliProduct,prod,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

end FiniteLaw
namespace IncidenceTemplate
namespace Occurrences

lemma expect_join {n : ℕ} {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (f : (Entry (SymmetricAlphabet n) → Bool) → ℝ) :
    (FiniteLaw.bernoulliProduct (probability α β δ (SymmetricAlphabet n))
      (probability_mem ha hb hd)).expect f =
    ((TableModel.law rowSupport (actualProbability α β δ (SymmetricAlphabet n))
      (actualProbability_mem ha hb hd)).prod (SixTable.law (A := SymmetricAlphabet n) δ hd)).expect
        (fun z => f (Sum.elim z.1 z.2)) := by
  convert FiniteLaw.bernoulliProduct_sum_expect
    (fun e : TableModel.Entry (A := SymmetricAlphabet n) rowSupport => actualProbability α β δ (SymmetricAlphabet n) e.1)
    (fun _ : Fin 6 → SymmetricAlphabet n => SixTable.probability (A := SymmetricAlphabet n) δ)
    (fun e => actualProbability_mem ha hb hd e.1) (fun _ => SixTable.probability_mem hd) f using 1
  · congr 2
    funext e
    cases e <;> rfl
  · rfl

lemma rank_bad_join_bound (M : ℕ) {n : ℕ} {α β δ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) :
    ((TableModel.law rowSupport (actualProbability α β δ (SymmetricAlphabet n))
      (actualProbability_mem ha hb hd)).prod (SixTable.law (A := SymmetricAlphabet n) δ hd)).prob
        (fun z => ¬GoodUpTo M α β δ (Sum.elim z.1 z.2)) ≤
      rankRate M α β δ (Fintype.card (SymmetricAlphabet n)) := by
  have hh := rank_bad_bound M (n := n) ha hb hd
  unfold FiniteLaw.prob at *
  rw [expect_join ha hb hd] at hh
  exact hh

/-- Simultaneous selection with the genuine bounded-rank event, not independent
new copies of the arrays used for sampling. -/
theorem exists_tables_of_estimate {J : Type*} [Fintype J]
    (T : J → ConditionalTest) (M n : ℕ) {α β δ ε τ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hsmall : ∀ j, ((T j).k+1:ℝ)*(β+90*δ) ≤ 1/2)
    (hN : ∀ j, (T j).threshold ≤ Fintype.card (SymmetricAlphabet n))
    (hε0 : 0 < ε) (hε1 : ε < 1) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2)
    (hest : (∑ j, (T j).rate (Fintype.card (SymmetricAlphabet n))) +
      ε*(60*(Fintype.card (SymmetricAlphabet n):ℝ)^2*
        Real.exp (-τ^2*(Fintype.card (SymmetricAlphabet n):ℝ)^(1-δ)/4) +
        rankRate M α β δ (Fintype.card (SymmetricAlphabet n))) < ε) :
    ∃ (w : TableModel.Entry (A := SymmetricAlphabet n) rowSupport → Bool)
      (d : (Fin 6 → SymmetricAlphabet n) → Bool),
      ¬SixTable.BadPairs δ τ d ∧ GoodUpTo M α β δ (Sum.elim w d) ∧
      ∀ j, (T j).Satisfies w
        (ε/(1-ε) + (1-((Fintype.card (SymmetricAlphabet n)).descFactorial ((T j).k+1):ℝ)/
          (Fintype.card (SymmetricAlphabet n):ℝ)^((T j).k+1))) := by
  classical
  let A := SymmetricAlphabet n
  let μ : FiniteLaw (TableModel.Entry (A := A) rowSupport → Bool) :=
    TableModel.law rowSupport (actualProbability α β δ A) (actualProbability_mem ha hb hd)
  let ν := SixTable.law (A := A) δ hd
  let E (j : J) (w : TableModel.Entry (A := A) rowSupport → Bool) :=
    (T j).error α β δ ha hb hd (hN j) w
  have hx (j : J) : (μ.prod ν).expect (fun z => E j z.1) ≤ (T j).rate (Fintype.card A) := by
    rw [FiniteLaw.expect_prod_fst]
    exact ConditionalTest.expectedError _ ha hb hd (hsmall j) (hN j)
  let B (z : (TableModel.Entry (A := A) rowSupport → Bool) × ((Fin 6 → A) → Bool)) :=
    SixTable.BadPairs δ τ z.2 ∨ ¬GoodUpTo M α β δ (Sum.elim z.1 z.2)
  have hb' : (μ.prod ν).prob B ≤
      60*(Fintype.card A:ℝ)^2*Real.exp (-τ^2*(Fintype.card A:ℝ)^(1-δ)/4) +
        rankRate M α β δ (Fintype.card A) := by
    apply (FiniteLaw.prob_or_le (μ.prod ν) _ _).trans
    apply add_le_add _ (rank_bad_join_bound M ha hb hd)
    unfold FiniteLaw.prob
    rw [FiniteLaw.expect_prod_snd μ ν (fun d => if SixTable.BadPairs δ τ d then 1 else 0)]
    exact SixTable.badPairs_bound hd hτ0 hτ2
  have hh : (∑ j, (μ.prod ν).expect (fun z => E j z.1)) + ε*(μ.prod ν).prob B < ε :=
    lt_of_le_of_lt (add_le_add (Finset.sum_le_sum fun j _ => hx j)
      (mul_le_mul_of_nonneg_left hb' hε0.le)) hest
  obtain ⟨⟨w,d⟩,hw,hE⟩ := FiniteLaw.exists_good_simultaneously (μ.prod ν) (fun j z => E j z.1)
    (fun j z => ConditionalTest.error_nonneg _ _ _ _ _ _ _ _ _) B hε0 hh
  refine ⟨w,d,fun h => hw (Or.inl h),not_not.mp (fun h => hw (Or.inr h)),?_⟩
  exact fun j => (T j).satisfies_of_error ha hb hd (hN j) w hε1 (hE j).le

end Occurrences
end IncidenceTemplate
end HyperbolicObstruction
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/RankSampling.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate
namespace Occurrences

theorem eventually_exists_tables {J : Type*} [Fintype J]
    (T : J → ConditionalTest) (M : ℕ) {α β δ ε τ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) (hd1 : δ < 1)
    (hsmall : ∀ j, ((T j).k+1:ℝ)*(β+90*δ) ≤ 1/2)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2) :
    ∀ᶠ n in atTop, ∃ (w : TableModel.Entry (A := SymmetricAlphabet n) rowSupport → Bool)
      (d : (Fin 6 → SymmetricAlphabet n) → Bool),
      ¬SixTable.BadPairs δ τ d ∧ GoodUpTo M α β δ (Sum.elim w d) ∧
      ∀ j, (T j).Satisfies w
        (ε/(1-ε) + (1-((Fintype.card (SymmetricAlphabet n)).descFactorial ((T j).k+1):ℝ)/
          (Fintype.card (SymmetricAlphabet n):ℝ)^((T j).k+1))) := by
  have hs : Tendsto (fun N => ∑ j, (T j).rate N) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => (T j).rate_tendsto)
  have hr := (rankRate_tendsto M α β δ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd' := ((SixTable.badPairs_rate_tendsto hd1 hτ0).add hr).const_mul ε
  have hh : Tendsto (fun N : ℕ => (∑ j, (T j).rate N) +
      ε*(60*(N:ℝ)^2*Real.exp (-τ^2*(N:ℝ)^(1-δ)/4) + rankRate M α β δ N)) atTop (𝓝 0) := by
    simpa only [zero_add,mul_zero,Function.comp_def] using hs.add hd'
  have he := (hh.comp alphabet_size_tendsto).eventually (gt_mem_nhds hε0)
  let K : ℕ := Finset.univ.sup (fun j => (T j).threshold)
  have hK := alphabet_size_tendsto.eventually (eventually_ge_atTop K)
  filter_upwards [he,hK] with n hn hN
  exact exists_tables_of_estimate T M n ha hb hd hsmall
    (fun j => (Finset.le_sup (f := fun j => (T j).threshold) (Finset.mem_univ j)).trans hN)
    hε0 hε1 hτ0 hτ2 hn

/-- Arbitrary finite conditional sampling data and the literal bounded-rank
producer are simultaneous on arbitrarily large original signed alphabets. -/
theorem eventually_exists_tables_precision {J : Type*} [Fintype J]
    (T : J → ConditionalTest) (M : ℕ) {α β δ ξ τ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) (hd1 : δ < 1)
    (hsmall : ∀ j, ((T j).k+1:ℝ)*(β+90*δ) ≤ 1/2)
    (hξ : 0 < ξ) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2) :
    ∀ᶠ n in atTop, ∃ (w : TableModel.Entry (A := SymmetricAlphabet n) rowSupport → Bool)
      (d : (Fin 6 → SymmetricAlphabet n) → Bool),
      ¬SixTable.BadPairs δ τ d ∧ GoodUpTo M α β δ (Sum.elim w d) ∧
      ∀ j, (T j).Satisfies w ξ := by
  let ε : ℝ := min (ξ/4) (1/4)
  have he0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have he4 : ε ≤ 1/4 := min_le_right _ _
  have he1 : ε < 1 := lt_of_le_of_lt he4 (by norm_num)
  have hq : ε/(1-ε) ≤ ξ/2 := by
    have hε : ε ≤ ξ/4 := min_le_left _ _
    have hh : ε/(1-ε) ≤ 2*ε := by
      rw [div_le_iff₀ (by linarith : 0 < 1-ε)]
      nlinarith
    exact hh.trans (by linarith)
  have hd' : ∀ᶠ n in atTop, ∀ j : J,
      1 - ((Fintype.card (SymmetricAlphabet n)).descFactorial ((T j).k+1):ℝ)/
        (Fintype.card (SymmetricAlphabet n):ℝ)^((T j).k+1) < ξ/2 := by
    rw [Filter.eventually_all]
    intro j
    exact ((FiniteLaw.distinct_error_tendsto ((T j).k+1)).comp alphabet_size_tendsto).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [eventually_exists_tables T M ha hb hd hd1 hsmall he0 he1 hτ0 hτ2,hd'] with n hn hdn
  obtain ⟨w,d,hw,hR,ht⟩ := hn
  refine ⟨w,d,hw,hR,fun j => (T j).satisfies_mono (ht j) ?_⟩
  linarith [hdn j]

end Occurrences

/-- A genuine stage with a bounded-rank certificate for the same arrays. The
size cutoff is arbitrary and fixed before the alphabet is selected. -/
structure RankSamplingStage (m M : ℕ) (φ : ℝ) extends SamplingStage m φ where
  rank_good : Occurrences.GoodUpTo M φ (8*φ) φ (Sum.elim master six)

lemma exists_rankSamplingStage (m M : ℕ) {φ : ℝ} (hφ : 0 < φ) (hφ1 : φ < 1)
    (hsmall : (m+1:ℝ)*(98*φ) ≤ 1/2) : Nonempty (RankSamplingStage m M φ) := by
  let T (j : ConditionalData × Fin (m+1)) := j.1.test j.2.val
  have hest : ∀ j, ((T j).k+1:ℝ)*(8*φ+90*φ) ≤ 1/2 := by
    intro j
    have hk : ((T j).k+1:ℝ) ≤ m+1 := by
      dsimp [T,ConditionalData.test]
      exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ j.2.isLt)
    have hh := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 98*φ)
    nlinarith
  have hh := Occurrences.eventually_exists_tables_precision T M hφ.le (by linarith : 7*φ ≤ 8*φ)
    hφ.le hφ1 hest (stageError_pos m) (stageError_pos m)
    ((stageError_le_third m).trans (by norm_num : (1:ℝ)/3 ≤ 2))
  obtain ⟨n,hn,hw⟩ := (hh.and (eventually_ge_atTop m)).exists
  obtain ⟨w,d,hd,hR,ht⟩ := hn
  have ht' (p : ConditionalData) (k : ℕ) (hk : k ≤ m) :
      (p.test k).Satisfies w (stageError m) := ht (p,⟨k,Nat.lt_succ_of_le hk⟩)
  have he : Nonempty Field := Fintype.card_pos_iff.mp (by rw [card_fields]; decide)
  let e : Field := Classical.choice he
  have hne := (ht' (singletonData e) 0 (Nat.zero_le _)).choose
  exact ⟨⟨⟨n,hw,w,d,hne,hd,ht'⟩,hR⟩⟩

/-- Diagonalizing in the desired diagram size imposes no additional sampling
hypothesis, and does not change the defining presentation. -/
def actualRankSamplingStage (M : ℕ → ℕ) (m : ℕ) : RankSamplingStage m (M m) (samplingParameter m) :=
  Classical.choice (exists_rankSamplingStage m (M m) (samplingParameter_pos m)
    (samplingParameter_lt_one m) (samplingParameter_small m))

def rankSelectedStage (M : ℕ → ℕ) (m : ℕ) : SamplingStage m (samplingParameter m) :=
  (actualRankSamplingStage M m).toSamplingStage

lemma rankSelectedStage_good (M : ℕ → ℕ) (m : ℕ) :
    Occurrences.GoodUpTo (M m) (samplingParameter m) (8*samplingParameter m) (samplingParameter m)
      (Sum.elim (rankSelectedStage M m).master (rankSelectedStage M m).six) :=
  (actualRankSamplingStage M m).rank_good

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/GraphGroupWalk.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.GraphGroupWalk
open SimpleGraph
variable {V H : Type*} {G : SimpleGraph V} [Group H]

def eval (c : G.Dart → H) {u v : V} (p : G.Walk u v) : H := (p.darts.map c).prod
@[simp] lemma eval_nil (c : G.Dart → H) (u : V) : eval c (.nil : G.Walk u u) = 1 := rfl
@[simp] lemma eval_cons (c : G.Dart → H) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    eval c (.cons h p) = c ⟨(u,v),h⟩ * eval c p := rfl
@[simp] lemma eval_append (c : G.Dart → H) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    eval c (p.append q) = eval c p * eval c q := by simp [eval]

lemma short_loop_eval (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    {u v : V} (h : G.Adj u v) (p : G.Walk v u) (hp : p.length + 1 < 3) :
    eval c (.cons h p) = 1 := by
  cases p with
  | nil => exact (h.ne rfl).elim
  | @cons v w u h' p =>
    have hp0 : p.length = 0 := by simp only [Walk.length_cons] at hp; omega
    have hn := Walk.length_eq_zero_iff.mp hp0
    cases hn
    have hh := hc ⟨(u,v),h⟩
    simp only [eval_cons,eval_nil,mul_one]
    rw [show c ⟨(v,u),h'⟩ = (c ⟨(u,v),h⟩)⁻¹ from hh,mul_inv_cancel]

/-- Noncommutative loop erasure. Killing all elementary cycles suffices;
commutativity, a commutator relation, or graph connectedness is not assumed. -/
theorem reduce_to_path (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle → eval c p = 1)
    {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ eval c p = eval c q := by
  classical
  induction p with
  | nil => exact ⟨.nil,Walk.IsPath.nil,rfl⟩
  | @cons u v w h p ih =>
    obtain ⟨q,hq,he⟩ := ih
    by_cases hu : u ∈ q.support
    · let a := q.takeUntil u hu
      let b := q.dropUntil u hu
      have hab : a.append b = q := q.take_spec hu
      have ha : a.IsPath := hq.takeUntil hu
      have hb : b.IsPath := hq.dropUntil hu
      have heab : eval c a * eval c b = eval c q := by rw [← eval_append,hab]
      have hz : eval c (Walk.cons h a) = 1 := by
        by_cases hlen : 3 ≤ a.length + 1
        · apply hcycle
          apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          exact ⟨by simpa using ha,hlen⟩
        · exact short_loop_eval c hc h a (by omega)
      refine ⟨b,hb,?_⟩
      rw [eval_cons,he,← heab,← mul_assoc]
      change eval c (Walk.cons h a) * eval c b = eval c b
      rw [hz,one_mul]
    · exact ⟨.cons h q,hq.cons hu,by simp only [eval_cons,he]⟩

theorem closed_eval_one (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle → eval c p = 1)
    {u : V} (p : G.Walk u u) : eval c p = 1 := by
  obtain ⟨q,hq,he⟩ := reduce_to_path c hc hcycle p
  have hn := Walk.isPath_iff_nil.mp hq
  cases hn
  exact he

lemma eval_reverse (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    {u v : V} (p : G.Walk u v) : eval c p.reverse = (eval c p)⁻¹ := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [Walk.reverse_cons,eval_append,ih]
    simp only [eval_cons,eval_nil,mul_one,mul_inv_rev]
    rw [show c ⟨(v,u),h.symm⟩ = (c ⟨(u,v),h⟩)⁻¹ from hc ⟨(u,v),h⟩]

/-- Route potentials under elementary-cycle relations. Only the chosen
routes, not a spanning-tree axiom, are needed. -/
theorem route_edge (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle → eval c p = 1)
    {r u v : V} (p : G.Walk r u) (q : G.Walk r v) (h : G.Adj u v) :
    eval c p * c ⟨(u,v),h⟩ = eval c q := by
  have hz := closed_eval_one c hc hcycle (p.append ((Walk.cons h Walk.nil).append q.reverse))
  simp only [eval_append,eval_cons,eval_nil,mul_one,eval_reverse c hc] at hz
  exact mul_inv_eq_one.mp (by simpa only [mul_assoc] using hz)

end HyperbolicObstruction.GraphGroupWalk
end
end

section

end
end

end OAI

end

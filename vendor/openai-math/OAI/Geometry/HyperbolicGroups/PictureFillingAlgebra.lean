-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.WalkTopTurns
import OAI.Geometry.HyperbolicGroups.WalkClasses
import OAI.Geometry.HyperbolicGroups.BoundaryEnumeration
import OAI.Geometry.HyperbolicGroups.PlanarFacePartition
import OAI.Geometry.HyperbolicGroups.ExteriorTarget
import OAI.Geometry.HyperbolicGroups.IndexedPayment
import OAI.Geometry.HyperbolicGroups.ConeGraph
import OAI.Geometry.HyperbolicGroups.GraphSubstitution
import OAI.Geometry.HyperbolicGroups.Budget
import OAI.Geometry.HyperbolicGroups.GraphGroupWalk
import OAI.Geometry.HyperbolicGroups.BoundaryRotation
import OAI.Geometry.HyperbolicGroups.DipoleStepChain
import OAI.Geometry.HyperbolicGroups.IndexedPictureBasic

-- OAI/Geometry/HyperbolicGroups/GlobalClosedPicture.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
universe u v

/-- Unbounded normal spherical-picture vanishing. The size cutoff is in the
rank EVENT, not in the picture: the theorem applies to every finite normal
picture for that realization, without any assumed separator interface. -/
theorem uniform_normal_picture_empty {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo (8*K) α β δ (Sum.elim w d) →
      ∀ (A : Type v) [AddCommGroup A]
        (c : Top n w → MacroGraph.graph.Dart → A)
        (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
        (P : WalkPicture.{u} (walkTarget n w d c hc f)),
        P.Simple → P.FrozenMapped (walkFrozenTarget n w d c hc f) →
        P.FullyReduced → P.RadialInjective (isApex n w) → P.NoBigon → IsEmpty P.Dart := by
  have hk := defectConstant_pos ha hb hd
  obtain ⟨K,hK,hh⟩ := uniform_genusZero_face_partition.{u} 15
    (defectConstant α β δ / 4) (div_pos hk (by norm_num))
  refine ⟨K,hK,?_⟩
  intro n w d hgood A _ c hc f P hs hm hred hrad hbig
  let U : Finset P.Face := Finset.univ
  have hdegree (F : P.Face) (_ : F ∈ U) :
      Nat.card {x : P.Dart // P.faceClass x = F} ≤ 15 := by
    rw [Nat.card_eq_fintype_card]
    exact actual_face_degree_le n w d c hc f P hs hbig hm F
  obtain ⟨I,inst,part,hsize,hcut⟩ := hh P.Dart P.pairing P.genusZero U hdegree
  let := inst
  apply normal_empty_of_sparse_partition n w d c hc f P part ha hb hd
    (η := defectConstant α β δ / 4) (by linarith) hgood hs hm hred hrad hbig
  · intro i
    simpa only [U,← Fintype.card_subtype] using hsize i
  · simp only [← Nat.card_eq_fintype_card] at hcut ⊢
    simpa only [U,Finset.mem_univ,Finset.card_univ,RelativeCutContact,CutContact,
      true_and,WalkPicture.faceClass,Function.comp_apply,← Nat.card_eq_fintype_card] using hcut

/-- Every literal genus-zero closed picture carries zero chain, after the
proved finite normal-form surgeries. This is not yet the topological theorem
that a nonzero Hurewicz cycle admits such a picture. -/
theorem uniform_closed_picture_chain_zero {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (A : Type v) [AddCommGroup A]
        (c : Top n w → MacroGraph.graph.Dart → A)
        (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
        (P : WalkPicture.{u} (walkTarget n w d c hc f)),
        P.FrozenMapped (walkFrozenTarget n w d c hc f) → P.chain = 0 := by
  obtain ⟨K,hK,hh⟩ := uniform_normal_picture_empty.{u,v} ha hb hd
  refine ⟨8*K,Nat.mul_pos (by decide) hK,?_⟩
  intro n w d hgood A _ c hc f P hm
  obtain ⟨Q,_,hmQ,hsQ,hbQ,hrQ,hradQ,hchain,_⟩ := normalizedPicture n w d c hc f P hm
  have : IsEmpty Q.Dart := hh n w d hgood A c hc f Q hsQ hmQ hrQ hradQ hbQ
  rw [← hchain]
  simp only [WalkPicture.chain,Finset.univ_eq_empty,Finset.sum_empty]

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/LiftedClosedPicture.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u v z

/-- Zero coefficients specify the base indexing target only: the cover
has arbitrary independent weights for each lifted step. -/
def indexingTarget (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
    (d : (Fin 6 → Alphabet n) → Bool) :=
  walkTarget n w d (fun _ _ => (0 : ℤ)) (by simp) (fun _ => 0)

def indexingFrozenTarget (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
    (d : (Fin 6 → Alphabet n) → Bool) :=
  walkFrozenTarget n w d (fun _ _ => (0 : ℤ)) (by simp) (fun _ => 0)

/-- Normal-form vanishing holds in every regular voltage cover, with each
signed lifted cell retained separately. This is stronger than vanishing of
the projected base-cell chain. -/
theorem uniform_lifted_picture_chain_zero {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (G : Type v) [Group G] (B : Type z) [AddCommMonoid B]
        (H : WalkCellCover (indexingTarget n w d) G) (weight : G → WalkStep n w d → B)
        (hw : ∀ g s, weight g s + weight g (walkOpposite n w d s) = 0)
        (P : WalkPicture.{u} (H.target weight (fun g s _ => hw g s))),
        P.FrozenMapped (H.frozenTarget weight (fun g s _ => hw g s)
          (indexingFrozenTarget n w d) hw) → P.chain = 0 := by
  obtain ⟨K,hK,hh⟩ := uniform_normal_picture_empty.{u,0} ha hb hd
  refine ⟨8*K,Nat.mul_pos (by decide) hK,?_⟩
  intro n w d hgood G _ B _ H weight hw P hm
  let T := H.target weight (fun g s _ => hw g s)
  let F := H.frozenTarget weight (fun g s _ => hw g s) (indexingFrozenTarget n w d) hw
  obtain ⟨Q,_,hmQ,hsQ,hbQ,hrQ,hradQ,hchain⟩ :=
    P.normalize_full F hm (isApex n w ∘ Prod.snd) (by
      intro s hs
      exact radial n w (walkLabel n w d s.2) hs)
  let R := H.forget weight (fun g s _ => hw g s) Q
  have hR : IsEmpty R.Dart := hh n w d hgood ℤ (fun _ _ => 0) (by simp) (fun _ => 0) R
    (H.forget_simple _ _ Q hsQ)
    (H.forget_frozenMapped _ _ Q (indexingFrozenTarget n w d) hw hmQ)
    (H.forget_fullyReduced _ _ Q hrQ)
    (H.forget_radialInjective _ _ Q (isApex n w) hradQ)
    (H.forget_noBigon _ _ Q hbQ)
  have : IsEmpty Q.Dart := hR
  rw [← hchain]
  simp only [WalkPicture.chain,Finset.univ_eq_empty,Finset.sum_empty]

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ConeCover.lean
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

/-- Cell lift coordinate at a frozen side, measured from its indexed first
vertex. Reversing orientation changes the initial point but not the cell lift. -/
def frozenOffset (s : (frozenBoundary n w d).Side) : G :=
  let p := (((List.ofFn ((frozenBoundary n w d).label s.1)).take s.2.2.val).map v).prod
  if s.2.1 then p else p * v ((frozenBoundary n w d).label s.1 s.2.2)

include hv in
lemma frozenOffset_opposite (s : (frozenBoundary n w d).Side) :
    frozenOffset n w d v ((frozenBoundary n w d).opposite s) =
      frozenOffset n w d v s * v ((frozenBoundary n w d).sideLabel s) := by
  rcases s with ⟨a,b,i⟩
  cases b with
  | false =>
    change _ = (_ * v ((frozenBoundary n w d).label a i)) * v (rev n w ((frozenBoundary n w d).label a i))
    rw [hv,mul_inv_cancel_right]
    rfl
  | true => rfl

def coverOffset : WalkStep n w d → G
  | .inl s => macroPotential n w v s.1 s.2.fst
  | .inr s => frozenOffset n w d v s

include hv hcell in
lemma coverOffset_opposite (s : WalkStep n w d) :
    coverOffset n w d v (walkOpposite n w d s) =
      coverOffset n w d v s * v (walkLabel n w d s) := by
  rcases s with ⟨a,e⟩ | s
  · exact (macroPotential_edge n w d v hv hcell a e.adj).symm
  · exact frozenOffset_opposite n w d v hv s

/-- The actual regular covering target, constructed from ordinary group edge
values satisfying the ORIGINAL cell equations. No lifted-chain conclusion is
assumed. In particular it applies to quotient group values, not only to the
bouquet auxiliary group. -/
def actualCellCover : WalkCellCover (indexingTarget n w d) G where
  voltage := v
  voltage_rev := hv
  offset := coverOffset n w d v
  offset_opposite := coverOffset_opposite n w d v hv hcell
  free_back := by
    rintro (⟨a,e⟩ | s) (⟨b,f⟩ | t) hs hk he
    · change Sum.inl (a,e.snd) = (Sum.inl (b,f.snd) : WalkVertex n w) at he
      have hh := Sum.inl.inj he
      exact congrArg (fun p : Top n w × MacroGraph.Vertex => macroPotential n w v p.1 p.2) hh
    · cases hk
    · cases hs
    · cases hs

/-- Canonical cover data for this presentation, with actual prefix-product
coordinates and the proved cone potentials. -/
def polygonGroupCover : WalkCellCover (indexingTarget n w d) (PolygonGroup n w d) :=
  actualCellCover n w d (polygonValue n w d) (polygonValue_rev n w d) (polygonValue_cell n w d)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/CoverBoundary.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

/-- Prefix coordinates really close at the last side. This uses the entire
cell relation, including the wraparound endpoint, not a weakened path equation. -/
lemma group_prefix_rotate {G : Type*} [Group G] {m : ℕ} (p : Fin m → G)
    (hp : (List.ofFn p).prod = 1) (i : Fin m) :
    ((List.ofFn p).take ((finRotate m i).val)).prod =
      ((List.ofFn p).take i.val).prod * p i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hs := List.prod_take_succ (List.ofFn p) i.val (by simpa only [List.length_ofFn] using i.isLt)
    have he : (List.ofFn p)[i.val] = p i := List.getElem_ofFn (by simpa only [List.length_ofFn] using i.isLt)
    rw [he] at hs
    by_cases hi : i = Fin.last m
    · subst i
      rw [finRotate_apply,Fin.val_add_one,ite_eq_left rfl]
      have hlen : (Fin.last m).val + 1 = (List.ofFn p).length := by simp only [Fin.val_last,List.length_ofFn]
      rw [hlen,List.take_length,hp] at hs
      simpa only [List.take_zero,List.prod_nil] using hs
    · rw [finRotate_apply,Fin.val_add_one,ite_eq_right hi]
      exact hs

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)
include hv hcell in
lemma frozenOffset_next (s : (frozenBoundary n w d).Side) :
    frozenOffset n w d v ((frozenBoundary n w d).next s) =
      frozenOffset n w d v s * v ((frozenBoundary n w d).sideLabel s) := by
  have hprefix (a : FrozenCell n w d) (i : Fin ((frozenBoundary n w d).size a)) :
      (((List.ofFn ((frozenBoundary n w d).label a)).take ((finRotate _ i).val)).map v).prod =
        (((List.ofFn ((frozenBoundary n w d).label a)).take i.val).map v).prod *
          v ((frozenBoundary n w d).label a i) := by
    simp only [List.map_take,List.map_ofFn]
    exact group_prefix_rotate (fun i => v ((frozenBoundary n w d).label a i))
      (hcell (frozenCell n w d a)) i
  rcases s with ⟨a,b,i⟩
  cases b with
  | false =>
    change _ = (_ * v ((frozenBoundary n w d).label a i)) * v (rev n w ((frozenBoundary n w d).label a i))
    rw [hv,mul_inv_cancel_right]
    change (((List.ofFn ((frozenBoundary n w d).label a)).take (((finRotate _)⁻¹ i).val)).map v).prod *
      v ((frozenBoundary n w d).label a ((finRotate _)⁻¹ i)) = _
    simpa only [Perm.inv_def,Equiv.apply_symm_apply] using (hprefix a ((finRotate _)⁻¹ i)).symm
  | true => exact hprefix a i

/-- Every indexed frozen face has its genuine closed lifted boundary, so the
cover's closed-walk condition does not discard any actual lifted cell. -/
lemma actualCellCover_frozen_closed (g : G) (s : (frozenBoundary n w d).Side) :
    let H := actualCellCover n w d v hv hcell
    let T := H.target (fun _ _ => (0 : ℤ)) (by simp)
    T.front (g,Sum.inr ((frozenBoundary n w d).next s)) =
      T.back (g,Sum.inr s) := by
  apply Prod.ext
  · change g * frozenOffset n w d v ((frozenBoundary n w d).next s) =
      g * frozenOffset n w d v ((frozenBoundary n w d).opposite s)
    rw [frozenOffset_next n w d v hv hcell,frozenOffset_opposite n w d v hv]
  · exact congrArg Sum.inr ((frozenBoundary n w d).next_start s)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ActualLiftedChain.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u v z
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type v} [Group G] (voltage : Dart n w → G)
  (hv : ∀ e, voltage (rev n w e) = (voltage e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => voltage (side n w d a i))).prod = 1)
variable {A : Type z} [AddCommGroup A]
  (c : G → Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ g a e, c g a e.symm = -c g a e) (f : G → FrozenCell n w d → A)

def liftedWalkTarget :=
  (actualCellCover n w d voltage hv hcell).target
    (fun g => walkWeight n w d (c g) (f g))
    (fun g s _ => walkWeight_opposite n w d (c g) (hc g) (f g) s)

def liftedFrozenTarget : FrozenTarget (liftedWalkTarget n w d voltage hv hcell c hc f) :=
  (actualCellCover n w d voltage hv hcell).frozenTarget
    (fun g => walkWeight n w d (c g) (f g))
    (fun g s _ => walkWeight_opposite n w d (c g) (hc g) (f g) s)
    (indexingFrozenTarget n w d)
    (fun g s => walkWeight_opposite n w d (c g) (hc g) (f g) s)

/-- Source closed-picture conclusion with independent signed coefficients for
EACH lift of every elementary cone triangle and frozen cell, and actual
prefix-product and cone-route coordinates. The cutoff is selected before
the realization, deck group, voltage and coefficients. -/
theorem uniform_actual_lifted_chain_zero {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (G : Type v) [Group G] (A : Type z) [AddCommGroup A]
        (voltage : Dart n w → G) (hv : ∀ e, voltage (rev n w e) = (voltage e)⁻¹)
        (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => voltage (side n w d a i))).prod = 1)
        (c : G → Top n w → MacroGraph.graph.Dart → A)
        (hc : ∀ g a e, c g a e.symm = -c g a e) (f : G → FrozenCell n w d → A)
        (P : WalkPicture.{u} (liftedWalkTarget n w d voltage hv hcell c hc f)),
        P.FrozenMapped (liftedFrozenTarget n w d voltage hv hcell c hc f) → P.chain = 0 := by
  obtain ⟨M,hM,hh⟩ := uniform_lifted_picture_chain_zero.{u,v,z} ha hb hd
  refine ⟨M,hM,?_⟩
  intro n w d hgood G _ A _ voltage hv hcell c hc f P hm
  exact hh n w d hgood G A (actualCellCover n w d voltage hv hcell)
    (fun g => walkWeight n w d (c g) (f g))
    (fun g s => walkWeight_opposite n w d (c g) (hc g) (f g) s) P hm

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/CoreWordGraph.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.CoreWordGraph
open IncidenceTemplate CoreGeometry MasterGraph LetterPresentation SimpleGraph
variable (S : Finset IncidenceTemplate.Edge)

def adj : CoreGeometry.Vertex → CoreGeometry.Vertex → Prop
  | .inl r,.inr l => ∃ e : IncidenceTemplate.Edge, e.val = (r,l) ∧ e ∈ S
  | .inr l,.inl r => ∃ e : IncidenceTemplate.Edge, e.val = (r,l) ∧ e ∈ S
  | _,_ => False

def graph : SimpleGraph CoreGeometry.Vertex where
  Adj := adj S
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

lemma core_adj {a b : CoreGeometry.Vertex} (h : (graph S).Adj a b) :
    CoreGeometry.Adjacent a b := by
  cases a <;> cases b <;> try exact h.elim
  all_goals
    obtain ⟨e,he,hm⟩ := h
    have hh := e.property
    rw [he] at hh
    exact hh

lemma core_edge_mem {a b : CoreGeometry.Vertex} (h : (graph S).Adj a b) :
    MasterGraph.coreEdge (core_adj S h) ∈ S := by
  cases a <;> cases b <;> try exact h.elim
  all_goals
    have hold := h
    obtain ⟨e,he,hm⟩ := h
    have hh : MasterGraph.coreEdge (core_adj S hold) = e := Subtype.ext he.symm
    rwa [hh]

def projection : MasterGraph.Vertex → CoreGeometry.Vertex
  | .inl x => x
  | .inr _ => .inl 0

lemma oriented_adj {a b : MasterGraph.Vertex} (s : Step a b)
    (e : IncidenceTemplate.Edge) (he : s.field = .inl e) (hm : e ∈ S) :
    (graph S).Adj (projection a) (projection b) := by
  rcases s with ⟨f,o,hh⟩
  dsimp at he
  subst f
  cases o <;> simp only [Bool.false_eq_true,↓reduceIte,source,target] at hh
  all_goals rcases hh with ⟨rfl,rfl⟩; exact ⟨e,rfl,hm⟩

def label (n : ℕ) (l : Field → Alphabet n) (e : (graph S).Dart) : Alphabet n :=
  stepLetter n l (coreStep (core_adj S e.adj))

lemma label_rev (n : ℕ) (l : Field → Alphabet n) (e : (graph S).Dart) :
    label S n l e.symm = ((label S n l e).1,!(label S n l e).2) := by
  rcases e with ⟨⟨a,b⟩,h⟩
  cases a <;> cases b <;> try exact h.elim
  all_goals
    dsimp [label,SimpleGraph.Dart.symm,coreStep,stepLetter,Step.pos,Step.neg,inverseLetter] <;>
      simp only [Bool.not_not]

lemma oriented_label (n : ℕ) (l : Field → Alphabet n)
    {a b : MasterGraph.Vertex} (s : Step a b)
    (e : IncidenceTemplate.Edge) (he : s.field = .inl e) (hm : e ∈ S) :
    label S n l ⟨(projection a,projection b),oriented_adj S s e he hm⟩ = stepLetter n l s := by
  rcases s with ⟨f,o,hh⟩
  dsimp at he
  subst f
  cases o <;> simp only [Bool.false_eq_true,↓reduceIte,source,target] at hh
  all_goals rcases hh with ⟨rfl,rfl⟩; rfl

abbrev Fields {a b : MasterGraph.Vertex} (p : MasterGraph.Path a b) : Prop :=
  ∀ f ∈ p.fields, ∃ e : IncidenceTemplate.Edge, f = .inl e ∧ e ∈ S

def path {a b : MasterGraph.Vertex} (p : MasterGraph.Path a b) (hp : Fields S p) :
    (graph S).Walk (projection a) (projection b) := by
  induction p with
  | nil a => exact .nil
  | cons s p ih =>
    let hh := hp _ List.mem_cons_self
    let e := Classical.choose hh
    exact .cons (oriented_adj S s e (Classical.choose_spec hh).1 (Classical.choose_spec hh).2) (ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)))

lemma path_length {a b : MasterGraph.Vertex} (p : MasterGraph.Path a b) (hp : Fields S p) :
    (path S p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    change (path S p (fun f hf => hp f (List.mem_cons_of_mem _ hf))).length + 1 = p.length + 1
    rw [ih]

lemma path_word (n : ℕ) (l : Field → Alphabet n)
    {a b : MasterGraph.Vertex} (p : MasterGraph.Path a b) (hp : Fields S p) :
    GraphWordFilling.word (label S n l) (path S p hp) = pathWord n l p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    let hh := hp _ List.mem_cons_self
    let ht : Fields S p := fun f hf => hp f (List.mem_cons_of_mem _ hf)
    change label S n l ⟨_,oriented_adj S s (Classical.choose hh)
      (Classical.choose_spec hh).1 (Classical.choose_spec hh).2⟩ ::
      GraphWordFilling.word (label S n l) (path S p ht) = _ :: _
    rw [oriented_label S n l s (Classical.choose hh) (Classical.choose_spec hh).1 (Classical.choose_spec hh).2,ih]

def toMaster : {a b : CoreGeometry.Vertex} → (graph S).Walk a b → MasterGraph.Path (.inl a) (.inl b)
  | _,_,.nil => .nil _
  | _,_,.cons h p => .cons (coreStep (core_adj S h)) (toMaster p)

lemma toMaster_fields {a b : CoreGeometry.Vertex} (p : (graph S).Walk a b) :
    Fields S (toMaster S p) := by
  induction p with
  | nil => simp [toMaster,Fields,Path.fields]
  | cons h p ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨_,coreStep_field _,core_edge_mem S h⟩
    · exact ih f hf

lemma toMaster_word (n : ℕ) (l : Field → Alphabet n)
    {a b : CoreGeometry.Vertex} (p : (graph S).Walk a b) :
    pathWord n l (toMaster S p) = GraphWordFilling.word (label S n l) p := by
  induction p with
  | nil => rfl
  | cons h p ih => change _ :: _ = _ :: _; exact congrArg (List.cons _) ih

lemma cycle_length {a : CoreGeometry.Vertex} (p : (graph S).Walk a a) (hp : p.IsCycle) :
    p.length ≤ 18 := by
  have h := hp.nodup_dropLast_support
  have hd := h.length_le_card
  have hl := p.length_support
  have hd' : p.support.dropLast.length ≤ 18 := by simpa using hd
  simpa using hd'

end HyperbolicObstruction.CoreWordGraph
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/FanRoute.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.CoreWordGraph
open IncidenceTemplate CoreGeometry SimpleGraph

def base (i : Fin 7) : Fin 11 := ⟨i.val,lt_trans i.isLt (by decide)⟩
def common (i : Fin 7) : Fin 7 := ![1,2,1,6,2,1,6] i

lemma base_to_port (i l : Fin 7) (h : IsFanVertex i (.inr l)) :
    (graph (fan i)).Adj (.inl (base i)) (.inr l) := by
  have cert : ∀ i l : Fin 7, IsFanVertex i (.inr l) →
      ∃ e : IncidenceTemplate.Edge, e.val = (base i,l) ∧ e ∈ fan i := by decide
  exact cert i l h

lemma common_port (i : Fin 7) : IsFanVertex i (.inr (common i)) := by
  have cert : ∀ i : Fin 7, IsFanVertex i (.inr (common i)) := by decide
  exact cert i

lemma common_to_rep (i : Fin 7) (r : Fin 11) (h : IsFanVertex i (.inl r)) :
    (graph (fan i)).Adj (.inr (common i)) (.inl r) := by
  have cert : ∀ (i : Fin 7) (r : Fin 11), IsFanVertex i (.inl r) →
      ∃ e : IncidenceTemplate.Edge, e.val = (r,common i) ∧ e ∈ fan i := by decide
  exact cert i r h

/-- The source's fixed fan paths, length at most two, in the actual indexed
fan before its edge labels are identified in the bouquet. -/
def fanRoute (i : Fin 7) (v : FanVertex i) : (graph (fan i)).Walk (.inl (base i)) v.val := by
  rcases v with ⟨r|l,h⟩
  · exact .cons (base_to_port i (common i) (common_port i)) (.cons (common_to_rep i r h) .nil)
  · exact .cons (base_to_port i l h) .nil

lemma fanRoute_length (i : Fin 7) (v : FanVertex i) : (fanRoute i v).length ≤ 2 := by
  rcases v with ⟨r|l,h⟩ <;> simp [fanRoute]

/-- Inclusion in the core does not alter the orientation or the literal
random field used by an edge. -/
def inclusion (S : Finset IncidenceTemplate.Edge) : graph S →g graph Finset.univ where
  toFun := id
  map_rel' := by
    intro a b h
    cases a <;> cases b <;> try exact h.elim
    all_goals obtain ⟨e,he,hm⟩ := h; exact ⟨e,he,Finset.mem_univ _⟩

lemma inclusion_label (S : Finset IncidenceTemplate.Edge) (n : ℕ)
    (l : Field → LetterPresentation.Alphabet n) (e : (graph S).Dart) :
    label Finset.univ n l ((inclusion S).mapDart e) = label S n l e := by
  rcases e with ⟨⟨a,b⟩,h⟩
  cases a <;> cases b <;> try exact h.elim
  all_goals rfl

lemma inclusion_word (S : Finset IncidenceTemplate.Edge) (n : ℕ)
    (l : Field → LetterPresentation.Alphabet n) {a b : CoreGeometry.Vertex} (p : (graph S).Walk a b) :
    GraphWordFilling.word (label Finset.univ n l) (p.map (inclusion S)) =
      GraphWordFilling.word (label S n l) p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [SimpleGraph.Walk.map_cons,GraphWordFilling.word_cons,ih]; rfl

end HyperbolicObstruction.CoreWordGraph
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SimpleLetterPresentation.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.LetterPresentation
open IncidenceTemplate CoreGeometry MasterGraph SimpleGraph
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Exactly the source03 finite presentation: all simple cycles of each
included fan and compatible included top graph, plus the two decorations.
The underlying template graph is not quotiented by its random labels. -/
inductive SimpleWordRelator : List (Alphabet n) → Prop
  | fan (l : Field → Alphabet n) (i : Fin 7)
      (present : w (TableModel.row rowSupport l (.inl i)) = true)
      (v : CoreGeometry.Vertex) (p : (CoreWordGraph.graph (fan i)).Walk v v)
      (simple : p.IsCycle) :
      SimpleWordRelator (GraphWordFilling.word (CoreWordGraph.label (fan i) n l) p)
  | top (l : Field → Alphabet n)
      (present : w (TableModel.row rowSupport l (.inr (.inl ()))) = true)
      (fans : ∀ i : Fin 7, w (TableModel.row rowSupport l (.inl i)) = true)
      (v : CoreGeometry.Vertex) (p : (CoreWordGraph.graph Finset.univ).Walk v v)
      (simple : p.IsCycle) :
      SimpleWordRelator (GraphWordFilling.word (CoreWordGraph.label Finset.univ n l) p)
  | square (l : Field → Alphabet n) (τ : TwoPath)
      (present : w (TableModel.row rowSupport l (.inr (.inr τ))) = true) :
      SimpleWordRelator (literalSquare n l τ)
  | six (x : Fin 6 → Alphabet n) (present : d x = true) : SimpleWordRelator (List.ofFn x)

lemma simpleWordRelator_length {z : List (Alphabet n)} (hz : SimpleWordRelator n w d z) :
    z.length ≤ 18 := by
  cases hz with
  | fan l i present v p hp =>
      rw [GraphWordFilling.word_length]; exact CoreWordGraph.cycle_length _ p hp
  | top l present fans v p hp =>
      rw [GraphWordFilling.word_length]; exact CoreWordGraph.cycle_length _ p hp
  | square => simp [literalSquare]
  | six => simp

/-- Finiteness is proved from literal words, including coinciding labels and
repeated rows, not asserted as an extra presentation hypothesis. -/
theorem simpleWordRelator_finite : Set.Finite {z | SimpleWordRelator n w d z} := by
  let g : (Σ k : Fin 19, Fin k.val → Alphabet n) → List (Alphabet n) := fun x => List.ofFn x.2
  apply (Set.finite_range g).subset
  intro z hz
  refine ⟨⟨⟨z.length,by have hh := simpleWordRelator_length n w d hz; omega⟩,
    fun i => z[i]⟩,?_⟩
  exact List.ofFn_get z

lemma simpleWordRelator_original {z : List (Alphabet n)} (hz : SimpleWordRelator n w d z) :
    WordRelator n w d z := by
  cases hz with
  | fan l i present v p simple =>
    rw [← CoreWordGraph.toMaster_word]
    apply WordRelator.fan l i present (.inl v)
    intro f hf
    have hm := CoreWordGraph.toMaster_fields (fan i) p f (List.mem_toFinset.mp hf)
    obtain ⟨e,rfl,he⟩ := hm
    simpa [rowSupport] using he
  | top l present fans v p simple =>
    rw [← CoreWordGraph.toMaster_word]
    apply WordRelator.top l present fans (.inl v)
    intro f hf
    obtain ⟨e,rfl,he⟩ := CoreWordGraph.toMaster_fields Finset.univ p f hf
    exact ⟨e,rfl⟩
  | square l τ present => exact WordRelator.square l τ present
  | six x present => exact WordRelator.six x present

lemma fan_fields {v z : MasterGraph.Vertex} (i : Fin 7)
    (p : MasterGraph.Path v z) (hp : p.fields.toFinset ⊆ rowSupport (.inl i)) :
    CoreWordGraph.Fields (fan i) p := by
  intro f hf
  have hh := hp (List.mem_toFinset.mpr hf)
  rcases f with e | x
  · exact ⟨e,rfl,by simpa [rowSupport] using hh⟩
  · simp [rowSupport] at hh

lemma top_fields {v z : MasterGraph.Vertex} (p : MasterGraph.Path v z) (hp : p.IsCore) :
    CoreWordGraph.Fields Finset.univ p := by
  intro f hf
  obtain ⟨e,rfl⟩ := hp f hf
  exact ⟨e,rfl,Finset.mem_univ _⟩

/-- Every ORIGINAL relator has a quantitative derivation in the finite
simple-cycle presentation. The bound is its literal length (zero included). -/
theorem relator_simple_filling {z : List (Alphabet n)} (hz : WordRelator n w d z) :
    ∃ a ≤ z.length, WordPictures.Homotopy (SimpleWordRelator n w d) z [] a := by
  cases hz with
  | fan l i present v p fields =>
    have hp := fan_fields i p fields
    obtain ⟨a,ha,hh⟩ := GraphWordFilling.closed_filling (CoreWordGraph.label (fan i) n l)
      (CoreWordGraph.label_rev _ _ _) (SimpleWordRelator n w d)
      (fun v p h => SimpleWordRelator.fan l i present v p h) (CoreWordGraph.path _ p hp)
    rw [CoreWordGraph.path_word] at hh
    rw [CoreWordGraph.path_length] at ha
    exact ⟨a,by simpa only [pathWord_length] using ha,hh⟩
  | top l present fans v p core =>
    have hp := top_fields p core
    obtain ⟨a,ha,hh⟩ := GraphWordFilling.closed_filling (CoreWordGraph.label Finset.univ n l)
      (CoreWordGraph.label_rev _ _ _) (SimpleWordRelator n w d)
      (fun v p h => SimpleWordRelator.top l present fans v p h) (CoreWordGraph.path _ p hp)
    rw [CoreWordGraph.path_word] at hh
    rw [CoreWordGraph.path_length] at ha
    exact ⟨a,by simpa only [pathWord_length] using ha,hh⟩
  | square l τ present =>
    refine ⟨1,by simp [literalSquare],?_⟩
    simpa only [List.nil_append,List.append_nil] using
      (WordPictures.Homotopy.move (WordPictures.Move.face [] [] _
        (SimpleWordRelator.square l τ present)))
  | six x present =>
    refine ⟨1,by simp,?_⟩
    simpa only [List.nil_append,List.append_nil] using
      (WordPictures.Homotopy.move (WordPictures.Move.face [] [] _
        (SimpleWordRelator.six x present)))

/-- Exact normal-closure equality, giving the same original marked group,
not merely a surjection from a conveniently chosen finite presentation. -/
theorem simple_presentation_normalClosure :
    Subgroup.normalClosure (FreeGroup.mk '' SimpleWordRelator n w d) =
    Subgroup.normalClosure (Relator n w d) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_mono
    rintro _ ⟨z,hz,rfl⟩
    rw [← wordRelator_image]
    exact ⟨z,simpleWordRelator_original n w d hz,rfl⟩
  · apply Subgroup.normalClosure_le_normal
    intro g hg
    rw [← wordRelator_image] at hg
    obtain ⟨z,hz,rfl⟩ := hg
    obtain ⟨a,ha,hh⟩ := relator_simple_filling n w d hz
    apply PresentedGroup.mk_eq_one_iff.mp
    have he := WordPictures.sound hh
    exact he

end HyperbolicObstruction.LetterPresentation
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ConeLetterCollapse.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation SimpleGraph
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

def radialWord (f : Fan n w) (v : FanVertex f.val.1) : List (Alphabet n) :=
  GraphWordFilling.word (CoreWordGraph.label (fan f.val.1) n (extendRow n (.inl f.val.1) f.val.2))
    (CoreWordGraph.fanRoute f.val.1 v)

/-- Literal radial-path collapse of the actual cone one-skeleton. It fixes
all letter edges, and does not identify two indexed radial positions. -/
def collapse : Dart n w → List (Alphabet n)
  | (.inl a,b) => [(a,b)]
  | (.inr ⟨f,v⟩,true) => radialWord n w f v
  | (.inr ⟨f,v⟩,false) => FreeGroup.invRev (radialWord n w f v)

lemma collapse_rev (e : Dart n w) : collapse n w (rev n w e) = FreeGroup.invRev (collapse n w e) := by
  rcases e with ⟨a|⟨f,v⟩,b⟩ <;> cases b <;>
    simp only [collapse,rev,Bool.not_false,Bool.not_true,FreeGroup.invRev_invRev] <;> rfl

lemma collapse_letter (a : Alphabet n) : collapse n w (letterDart n w a) = [a] := rfl

lemma collapse_length (e : Dart n w) : (collapse n w e).length ≤ 2 := by
  rcases e with ⟨a|⟨f,v⟩,b⟩ <;> cases b
  · simp [collapse]
  · simp [collapse]
  · simpa only [collapse,FreeGroup.invRev_length,radialWord,GraphWordFilling.word_length] using
      CoreWordGraph.fanRoute_length f.val.1 v
  · simpa only [collapse,radialWord,GraphWordFilling.word_length] using
      CoreWordGraph.fanRoute_length f.val.1 v

def collapsedBoundary (c : Cell n w d) : List (Alphabet n) :=
  (List.ofFn (side n w d c)).flatMap (collapse n w)

lemma fan_edge_adj (f : FanTriangle n w) :
    (CoreWordGraph.graph (fan f.1.val.1)).Adj (fanLeft n w f).val (fanRight n w f).val :=
  ⟨f.2.val,rfl,f.2.property⟩

lemma fan_edge_label (f : FanTriangle n w) :
    CoreWordGraph.label (fan f.1.val.1) n (extendRow n (.inl f.1.val.1) f.1.val.2)
      ⟨((fanLeft n w f).val,(fanRight n w f).val),fan_edge_adj n w f⟩ = fanLetter n w f := by
  change extendRow n (.inl f.1.val.1) f.1.val.2 (.inl f.2.val) = _
  simp [extendRow,fanLetter,show (.inl f.2.val : Field) ∈ rowSupport (.inl f.1.val.1) from
    by simp [rowSupport]]

def fanCollapsedWalk (f : FanTriangle n w) :
    (CoreWordGraph.graph (fan f.1.val.1)).Walk (.inl (CoreWordGraph.base f.1.val.1))
      (.inl (CoreWordGraph.base f.1.val.1)) :=
  (CoreWordGraph.fanRoute f.1.val.1 (fanLeft n w f)).append
    (.cons (fan_edge_adj n w f) (CoreWordGraph.fanRoute f.1.val.1 (fanRight n w f)).reverse)

lemma fanCollapsedWalk_length (f : FanTriangle n w) : (fanCollapsedWalk n w f).length ≤ 5 := by
  have hl := CoreWordGraph.fanRoute_length f.1.val.1 (fanLeft n w f)
  have hr := CoreWordGraph.fanRoute_length f.1.val.1 (fanRight n w f)
  simp only [fanCollapsedWalk,Walk.length_append,Walk.length_cons,Walk.length_reverse]
  omega

lemma fanCollapsedWalk_word (f : FanTriangle n w) :
    GraphWordFilling.word (CoreWordGraph.label (fan f.1.val.1) n (extendRow n (.inl f.1.val.1) f.1.val.2))
      (fanCollapsedWalk n w f) = collapsedBoundary n w d (.inl f) := by
  rw [fanCollapsedWalk,GraphWordFilling.word_append,GraphWordFilling.word_cons,
    GraphWordFilling.word_reverse _ (CoreWordGraph.label_rev _ _ _),fan_edge_label]
  change _ = radialWord n w f.1 (fanLeft n w f) ++
    ([fanLetter n w f] ++ (FreeGroup.invRev (radialWord n w f.1 (fanRight n w f)) ++ []))
  simp only [List.append_nil, List.singleton_append, radialWord]

/-- The actual source fan-triangle substitution, including backtracking fan
paths, needs no more than five faces of the finite simple-cycle presentation. -/
theorem fan_collapse_filling (f : FanTriangle n w) :
    ∃ a ≤ 5, WordPictures.Homotopy (SimpleWordRelator n w d)
      (collapsedBoundary n w d (.inl f)) [] a := by
  let l := extendRow n (.inl f.1.val.1) f.1.val.2
  have hp : w (TableModel.row rowSupport l (.inl f.1.val.1)) = true := by
    simpa only [l,row_extend] using f.1.property
  obtain ⟨a,ha,hh⟩ := GraphWordFilling.closed_filling
    (CoreWordGraph.label (fan f.1.val.1) n l) (CoreWordGraph.label_rev _ _ _)
    (SimpleWordRelator n w d) (fun v p h => SimpleWordRelator.fan l f.1.val.1 hp v p h)
    (fanCollapsedWalk n w f)
  refine ⟨a,ha.trans (fanCollapsedWalk_length n w f),?_⟩
  dsimp only [l] at hh
  rw [fanCollapsedWalk_word n w d f] at hh
  exact hh

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ConeTopCollapse.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction
namespace CoreWordGraph
open IncidenceTemplate CoreGeometry LetterPresentation SimpleGraph

lemma label_congr (S : Finset IncidenceTemplate.Edge) (n : ℕ)
    (l k : Field → Alphabet n) (h : ∀ e ∈ S, l (.inl e) = k (.inl e)) (e : (graph S).Dart) :
    label S n l e = label S n k e := by
  unfold label stepLetter
  rw [MasterGraph.coreStep_field,h _ (core_edge_mem S e.adj)]

lemma word_congr (S : Finset IncidenceTemplate.Edge) (n : ℕ)
    (l k : Field → Alphabet n) (h : ∀ e ∈ S, l (.inl e) = k (.inl e))
    {a b : CoreGeometry.Vertex} (p : (graph S).Walk a b) :
    GraphWordFilling.word (label S n l) p = GraphWordFilling.word (label S n k) p := by
  unfold GraphWordFilling.word
  apply List.map_congr_left
  intro e he
  exact label_congr S n l k h e

end CoreWordGraph
namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation SimpleGraph
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

lemma slot_radial_word (a : Top n w) (i : Fin 7) (v : FanVertex i) :
    GraphWordFilling.word (CoreWordGraph.label Finset.univ n (extendCore n a.val))
      ((CoreWordGraph.fanRoute i v).map (CoreWordGraph.inclusion (fan i))) =
      radialWord n w (slot n w a i) v := by
  rw [CoreWordGraph.inclusion_word]
  apply CoreWordGraph.word_congr
  intro e he
  simp [extendRow,slot,show (.inl e : Field) ∈ rowSupport (.inl i) from by simpa [rowSupport] using he]

def macroBase : MacroGraph.Vertex → CoreGeometry.Vertex
  | .inl (.inl i) => .inl (CoreWordGraph.base i)
  | .inl (.inr l) => .inr l
  | .inr _ => .inl 3

/-- Send apex i to its fixed actual fan base and expand radial edges by
fixed fan paths. The exceptional two-step incidence uses the genuine loose
letter, not a fictitious eighth fan. -/
def macroRoute {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    (CoreWordGraph.graph Finset.univ).Walk (macroBase u) (macroBase v) := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · exact (CoreWordGraph.fanRoute i ⟨.inr m,h⟩).map (CoreWordGraph.inclusion (fan i))
  · have hi : i = 3 := h
    subst i
    exact (CoreWordGraph.fanRoute 3 ⟨.inl 3,by decide⟩).map (CoreWordGraph.inclusion (fan 3))
  · exact ((CoreWordGraph.fanRoute j ⟨.inr l,h⟩).map (CoreWordGraph.inclusion (fan j))).reverse
  · exact h.elim
  · have hl : l = 4 := h
    subst l
    exact .cons (show (CoreWordGraph.graph Finset.univ).Adj (.inr 4) (.inl 3) from
      ⟨loose,rfl,Finset.mem_univ _⟩) .nil
  · have hj : j = 3 := h
    subst j
    exact ((CoreWordGraph.fanRoute 3 ⟨.inl 3,by decide⟩).map (CoreWordGraph.inclusion (fan 3))).reverse
  · have hm : m = 4 := h
    subst m
    exact .cons (show (CoreWordGraph.graph Finset.univ).Adj (.inl 3) (.inr 4) from
      ⟨loose,rfl,Finset.mem_univ _⟩) .nil
  · exact h.elim

lemma macroRoute_length {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    (macroRoute h).length ≤ 2 := by
  have mapped_length (i : Fin 7) (v : FanVertex i) :
      ((CoreWordGraph.fanRoute i v).map (CoreWordGraph.inclusion (fan i))).length ≤ 2 :=
    (Walk.length_map (CoreWordGraph.inclusion (fan i)) (CoreWordGraph.fanRoute i v)).trans_le
      (CoreWordGraph.fanRoute_length i v)
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · exact mapped_length i ⟨.inr m, h⟩
  · have hi : i = 3 := h; subst i
    exact mapped_length 3 ⟨.inl 3, by decide⟩
  · exact (Walk.length_reverse _).trans_le (mapped_length j ⟨.inr l, h⟩)
  · exact h.elim
  · have hl : l = 4 := h; subst l
    change (1 : ℕ) ≤ 2
    decide
  · have hj : j = 3 := h; subst j
    exact (Walk.length_reverse _).trans_le (mapped_length 3 ⟨.inl 3, by decide⟩)
  · have hm : m = 4 := h; subst m
    change (1 : ℕ) ≤ 2
    decide
  · exact h.elim

lemma macroRoute_word (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    GraphWordFilling.word (CoreWordGraph.label Finset.univ n (extendCore n a.val)) (macroRoute h) =
      collapse n w (macroStep n w a h) := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · exact slot_radial_word n w a i ⟨.inr m,h⟩
  · have hi : i = 3 := h; subst i
    exact slot_radial_word n w a 3 ⟨.inl 3,by decide⟩
  · change GraphWordFilling.word _ ((CoreWordGraph.fanRoute j ⟨.inr l,h⟩).map _).reverse = _
    rw [GraphWordFilling.word_reverse _ (CoreWordGraph.label_rev _ _ _),slot_radial_word]
    rfl
  · exact h.elim
  · have hl : l = 4 := h; subst l
    change [inverseLetter n (a.val loose)] = _
    rfl
  · have hj : j = 3 := h; subst j
    change GraphWordFilling.word _ ((CoreWordGraph.fanRoute 3 ⟨.inl 3,by decide⟩).map _).reverse = _
    rw [GraphWordFilling.word_reverse _ (CoreWordGraph.label_rev _ _ _),slot_radial_word]
    rfl
  · have hm : m = 4 := h; subst m
    rfl
  · exact h.elim

def topCollapsedWalk (a : TopPolygon n w) :
    (CoreWordGraph.graph Finset.univ).Walk (macroBase a.2.1) (macroBase a.2.1) :=
  GraphWordFilling.expand macroBase (fun {_ _} h => macroRoute h) a.2.2.val

lemma topCollapsedWalk_length (a : TopPolygon n w) : (topCollapsedWalk n w a).length ≤ 30 := by
  have hl := GraphWordFilling.expand_length macroBase (fun {_ _} h => macroRoute h)
    2 (fun {_ _} h => macroRoute_length h) a.2.2.val
  have hp := MacroGraph.cycle_perimeter a.2.2.val a.2.2.property
  exact hl.trans (by omega)

lemma topCollapsedWalk_word (a : TopPolygon n w) :
    GraphWordFilling.word (CoreWordGraph.label Finset.univ n (extendCore n a.1.val))
      (topCollapsedWalk n w a) = collapsedBoundary n w d (.inr (.inl a)) := by
  rw [topCollapsedWalk,GraphWordFilling.expand_word]
  change _ = (List.ofFn (topSide n w a)).flatMap (collapse n w)
  rw [← macro_darts n w a.1 a.2.2.val a.2.2.property,List.flatMap_map]
  apply List.flatMap_congr
  intro e he
  exact macroRoute_word n w a.1 e.adj

/-- Every actual simple top polygon collapses to a core closed walk of length
at most thirty, and hence to at most thirty exact finite-presentation faces. -/
theorem top_collapse_filling (a : TopPolygon n w) :
    ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
      (collapsedBoundary n w d (.inr (.inl a))) [] k := by
  obtain ⟨k,hk,hh⟩ := GraphWordFilling.closed_filling
    (CoreWordGraph.label Finset.univ n (extendCore n a.1.val)) (CoreWordGraph.label_rev _ _ _)
    (SimpleWordRelator n w d)
    (fun v p h => SimpleWordRelator.top (extendCore n a.1.val) a.1.property.1 a.1.property.2 v p h)
    (topCollapsedWalk n w a)
  exact ⟨k,hk.trans (topCollapsedWalk_length n w a),by rw [topCollapsedWalk_word n w d a] at hh; exact hh⟩

end ConeSkeleton
end HyperbolicObstruction
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ConeCellCollapse.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

lemma square_collapsedBoundary (s : Square n w) :
    collapsedBoundary n w d (.inr (.inr (.inl s))) =
      literalSquare n (extendRow n (.inr (.inr s.1)) s.2.val) s.1 := by
  rfl

lemma six_collapsedBoundary (s : Six n d) :
    collapsedBoundary n w d (.inr (.inr (.inr s))) = List.ofFn s.val := by
  rfl

/-- Uniform factor 30 for every actual bounded normal-form cell. The
fan paths, macro walk, exceptional loose edge and both decoration families
have all been expanded literally into the finite simple-cycle presentation. -/
theorem cell_collapse_filling (a : Cell n w d) :
    ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
      (collapsedBoundary n w d a) [] k := by
  rcases a with f | (a | (s | s))
  · obtain ⟨k,hk,hh⟩ := fan_collapse_filling n w d f
    exact ⟨k,by omega,hh⟩
  · exact top_collapse_filling n w d a
  · rw [square_collapsedBoundary]
    have hp : w (TableModel.row rowSupport (extendRow n (.inr (.inr s.1)) s.2.val)
        (.inr (.inr s.1))) = true := by
      simpa only [row_extend] using s.2.property
    refine ⟨1,by decide,?_⟩
    simpa only [List.nil_append,List.append_nil] using
      WordPictures.Homotopy.move (WordPictures.Move.face [] [] _
        (SimpleWordRelator.square _ s.1 hp))
  · rw [six_collapsedBoundary]
    refine ⟨1,by decide,?_⟩
    simpa only [List.nil_append,List.append_nil] using
      WordPictures.Homotopy.move (WordPictures.Move.face [] [] _
        (SimpleWordRelator.six s.val s.property))

lemma collapse_letter_word (z : List (Alphabet n)) :
    (z.map (letterDart n w)).flatMap (collapse n w) = z := by
  induction z with
  | nil => rfl
  | cons a z ih => simp only [List.map_cons,List.flatMap_cons,collapse_letter,List.singleton_append,ih]

/-- Quantitative replacement of a literal polygon word derivation. This is
an algebraic substitution theorem, not an assumed bound on disk production. -/
theorem polygon_filling_to_simple {z : List (Alphabet n)} {k : ℕ}
    (h : WordPictures.Homotopy (Set.range (boundary n w d).attachingWord)
      (z.map (letterDart n w)) [] k) :
    ∃ a ≤ 30*k, WordPictures.Homotopy (SimpleWordRelator n w d) z [] a := by
  have hs : ∀ r ∈ Set.range (boundary n w d).attachingWord,
      ∃ a ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d) (r.flatMap (collapse n w)) [] a := by
    rintro r ⟨c,rfl⟩
    exact cell_collapse_filling n w d c
  obtain ⟨a,ha,hh⟩ := h.substitute (collapse n w) (fun e => collapse_rev n w e) hs
  exact ⟨a,ha,by simpa only [collapse_letter_word,List.flatMap_nil] using hh⟩

/-- The cone-polygon comparison creates no new relations among original
letters. Combined with the opposite implication, it is an exact null-word
equivalence in the original marked presentation, not a surjection claim. -/
theorem nullWord_polygon_iff (z : List (Alphabet n)) :
    PresentedGroup.mk (FreeGroup.mk '' Set.range (boundary n w d).attachingWord)
      (FreeGroup.mk (z.map (letterDart n w))) = 1 ↔
    PresentedGroup.mk (Relator n w d) (FreeGroup.mk z) = 1 := by
  constructor
  · intro hz
    obtain ⟨k,hk⟩ := WordPictures.existence (z.map (letterDart n w)) hz
    obtain ⟨a,ha,hh⟩ := polygon_filling_to_simple n w d hk
    have he := WordPictures.sound hh
    apply PresentedGroup.mk_eq_one_iff.mpr
    have hm := PresentedGroup.mk_eq_one_iff.mp he
    rw [simple_presentation_normalClosure] at hm
    exact hm
  · exact nullWord_to_polygon n w d z

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BoundaryGraphWalk.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm SimpleGraph
attribute [local instance] Classical.propDecidable
variable {D V : Type*} [DecidableEq D] {p : Perm D} {G : SimpleGraph V}
variable {xs : List D} (h : IsBoundary p xs) (j : D → G.Dart)
  (hc : ∀ x ∈ xs, (j (p x)).fst = (j x).snd)

include h hc in
lemma IsBoundary.graph_chain : (xs.map j).IsChain G.DartAdj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hl : i+1 < xs.length := by simpa only [List.length_map] using hi
  have hi' : i < xs.length := by omega
  simp only [List.getElem_map]
  change (j xs[i]).snd = (j xs[i+1]).fst
  have he := hc xs[i] (List.getElem_mem hi')
  rw [h.turn _ (List.getElem_mem hi'),List.formPerm_apply_getElem _ h.nodup] at he
  simpa only [Nat.mod_eq_of_lt hl] using he.symm

include h hc in
/-- Read a literal permutation face as an actual graph closed walk. -/
lemma IsBoundary.graph_closed_walk (hne : xs ≠ []) :
    ∃ (v : V) (q : G.Walk v v), q.darts = xs.map j := by
  have hn : xs.map j ≠ [] := by
    intro hh
    exact hne (List.map_eq_nil_iff.mp hh)
  let q := Walk.ofDarts (xs.map j) hn (h.graph_chain j hc)
  have he : ((xs.map j).getLast hn).snd = ((xs.map j).head hn).fst := by
    rw [List.getLast_map,List.head_map]
    have hh := hc (xs.getLast hne) (List.getLast_mem hne)
    rw [h.turn _ (List.getLast_mem hne)] at hh
    have hp : xs.formPerm (xs.getLast hne) = xs.head hne := by
      cases xs with
      | nil => contradiction
      | cons a xs => exact List.formPerm_apply_getLast a xs
    rw [hp] at hh
    exact hh.symm
  refine ⟨((xs.map j).head hn).fst,q.copy rfl he,?_⟩
  rw [Walk.darts_copy]
  exact Walk.darts_ofDarts hn (h.graph_chain j hc)

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BoundaryIndex.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D S L : Type*} [DecidableEq D]

/-- A literal indexed match between two enumerated boundaries. Repeated
edge letters are not quotiented: this map uses the unique side positions. -/
def boundaryIndex (xs : List D) (ys : List S) (hlen : xs.length = ys.length)
    (x : D) (hx : x ∈ xs) : S :=
  ys[xs.idxOf x]'(by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hx)

lemma boundaryIndex_get (xs : List D) (ys : List S) (hn : xs.Nodup)
    (hlen : xs.length = ys.length) (i : ℕ) (hi : i < xs.length) :
    boundaryIndex xs ys hlen xs[i] (List.getElem_mem hi) = ys[i]'(by omega) := by
  have hh : xs.idxOf xs[i] < xs.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  have he : xs.idxOf xs[i] = i := hn.getElem_inj_iff.mp (List.getElem_idxOf hh)
  simp only [boundaryIndex,he]

lemma boundaryIndex_label (xs : List D) (ys : List S) (hlen : xs.length = ys.length)
    (label : D → L) (edge : S → L) (he : xs.map label = ys.map edge)
    (x : D) (hx : x ∈ xs) : edge (boundaryIndex xs ys hlen x hx) = label x := by
  have hi : xs.idxOf x < xs.length := List.idxOf_lt_length_iff.mpr hx
  have h := congrArg (fun l => l[xs.idxOf x]?) he
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show xs.idxOf x < ys.length by omega),Option.map_some,
    Option.some.injEq,List.getElem_idxOf] at h
  exact h.symm

lemma boundaryIndex_inj (xs : List D) (ys : List S) (hny : ys.Nodup)
    (hlen : xs.length = ys.length) {x y : D} (hx : x ∈ xs) (hy : y ∈ xs)
    (he : boundaryIndex xs ys hlen x hx = boundaryIndex xs ys hlen y hy) : x = y := by
  have hi := hny.getElem_inj_iff.mp he
  have hx' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
  have hy' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)
  have ht : xs[xs.idxOf x]'(List.idxOf_lt_length_iff.mpr hx) =
      xs[xs.idxOf y]'(List.idxOf_lt_length_iff.mpr hy) := by simp only [hi]
  exact hx'.symm.trans (ht.trans hy')

variable [DecidableEq S]

lemma boundaryIndex_commute {f : Perm D} {t : Perm S} {xs : List D} {ys : List S}
    (hf : IsBoundary f xs) (ht : IsBoundary t ys) (hlen : xs.length = ys.length)
    (x : D) (hx : x ∈ xs) :
    boundaryIndex xs ys hlen (f x) (hf.invariant hx) = t (boundaryIndex xs ys hlen x hx) := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  have hn : 0 < xs.length := (Nat.zero_le i).trans_lt hi
  have hn' : 0 < ys.length := by omega
  rw [boundaryIndex_get xs ys hf.nodup hlen i hi,ht.turn _ (List.getElem_mem (by omega)),
    List.formPerm_apply_getElem ys ht.nodup i (by omega)]
  have he : f xs[i] = xs[(i+1)%xs.length]'(Nat.mod_lt _ hn) :=
    (hf.turn _ (List.getElem_mem hi)).trans (List.formPerm_apply_getElem xs hf.nodup i hi)
  simp only [he,boundaryIndex_get xs ys hf.nodup hlen,hlen]

/-- Build a coherent index map by selecting one boundary match PER FACE,
not independently per side. This is the coherence step between
word van Kampen diagrams and actual cellular pictures. -/
theorem indexedFaceMap_exists (f : Perm D) (t : Perm S) (label : D → L) (edge : S → L)
    (h : ∀ x : D, ∃ xs : List D, ∃ ys : List S,
      IsBoundary f xs ∧ x ∈ xs ∧ IsBoundary t ys ∧ xs.map label = ys.map edge) :
    ∃ j : D → S, IndexedFaceMap f t j ∧ ∀ x, edge (j x) = label x := by
  let F := Quotient (SameCycle.setoid f)
  let cls : D → F := Quotient.mk _
  let xs : F → List D := fun c => (h c.out).choose
  let ys : F → List S := fun c => (h c.out).choose_spec.choose
  have hd : ∀ c : F, IsBoundary f (xs c) ∧ c.out ∈ xs c ∧
      IsBoundary t (ys c) ∧ (xs c).map label = (ys c).map edge :=
    fun c => (h c.out).choose_spec.choose_spec
  have hlen : ∀ c, (xs c).length = (ys c).length := fun c => by
    have hh := congrArg List.length (hd c).2.2.2
    simpa only [List.length_map] using hh
  have hm : ∀ x, x ∈ xs (cls x) := by
    intro x
    exact (hd (cls x)).1.mem_of_sameCycle (hd (cls x)).2.1
      (Quotient.exact (Quotient.out_eq' (cls x)))
  have hc : ∀ x, cls (f x) = cls x := fun x =>
    Quotient.sound (SameCycle.rfl.apply_right.symm)
  let j : D → S := fun x => boundaryIndex (xs (cls x)) (ys (cls x)) (hlen _) x (hm x)
  refine ⟨j,⟨?_,?_⟩,?_⟩
  · intro x
    dsimp only [j]
    simp only [hc x]
    exact boundaryIndex_commute (hd (cls x)).1 (hd (cls x)).2.2.1 (hlen _) x (hm x)
  · intro x y hxy he
    have hec : cls x = cls y := Quotient.sound hxy
    dsimp only [j] at he
    simp only [← hec] at he
    exact boundaryIndex_inj _ _ (hd (cls x)).2.2.1.nodup (hlen _) (hm x) (hec ▸ hm y) he
  · intro x
    exact boundaryIndex_label _ _ (hlen _) label edge (hd (cls x)).2.2.2 x (hm x)

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WordPictureCell.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {S L V B : Type*} [DecidableEq S] [AddCommMonoid B]
namespace CellTarget
variable (T : CellTarget S L V B)

omit [DecidableEq S] in
lemma opposite_inv_next (s : S) : T.opposite (T.next⁻¹ s) = T.next (T.opposite s) := by
  have h := semiconj_perm_inv T.reverse_next s
  simpa only [inv_inv] using h

lemma reverse_boundary {xs : List S} (h : IsBoundary T.next xs) :
    IsBoundary T.next (xs.reverse.map T.opposite) := by
  have hrev : IsBoundary T.next⁻¹ xs.reverse := by
    refine ⟨by simpa using h.nodup,?_⟩
    intro x hx
    rw [List.formPerm_reverse]
    have hx' : x ∈ xs := List.mem_reverse.mp hx
    have hy : xs.formPerm⁻¹ x ∈ xs := by
      apply List.mem_of_formPerm_apply_mem
      simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hx'
    apply T.next.injective
    rw [Perm.inv_def,Equiv.apply_symm_apply,h.turn _ hy,Perm.inv_def,Equiv.apply_symm_apply]
  exact hrev.map T.opposite T.opposite.injective T.opposite_inv_next

omit [DecidableEq S] in
lemma reverse_boundary_labels {xs : List S} :
    (xs.reverse.map T.opposite).map T.edge = (xs.map (T.rev ∘ T.edge)).reverse := by
  simp only [List.map_map,List.map_reverse,Function.comp_def,T.edge_opposite]

end CellTarget
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A S V B : Type*} [DecidableEq S] [AddCommMonoid B]
variable (T : CellTarget S (A × Bool) V B) (hinv : T.rev = invLetter)
variable {R : Set (Word A)} {w : Word A}
include hinv
namespace WordPicture
variable (P : WordPicture R w)

/-- Each relator is represented by its genuine enumerated indexed target
boundary. Coherent cellular maps are CONSTRUCTED from this attaching data;
side labels need not be injective. -/
theorem cellular_index
    (hR : ∀ r ∈ R, ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = r)
    (hw : ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = w) :
    ∃ j : P.Dart → S, IndexedFaceMap P.pairing.face T.next j ∧
      ∀ x, T.edge (j x) = P.label x := by
  apply indexedFaceMap_exists
  intro x
  by_cases hx : x ∈ P.outside
  · obtain ⟨ys,hy,hyw⟩ := hw
    exact ⟨P.outside,ys,P.boundary,hx,hy,P.word.trans hyw.symm⟩
  · obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x hx
    rcases hr with hr | hr
    · obtain ⟨ys,hys,hy⟩ := hR _ hr
      exact ⟨xs,ys,hxs,hxm,hys,hy.symm⟩
    · obtain ⟨ys,hys,hy⟩ := hR _ hr
      refine ⟨xs,ys.reverse.map T.opposite,hxs,hxm,T.reverse_boundary hys,?_⟩
      rw [T.reverse_boundary_labels,hinv]
      have he : (ys.map (invLetter ∘ T.edge)).reverse = FreeGroup.invRev (ys.map T.edge) := by
        simp only [FreeGroup.invRev,List.map_map,invLetter,Function.comp_def]
      rw [he,hy,FreeGroup.invRev_invRev]

/-- An actual mapped cellular picture, with the SAME side pairing and genus,
not a new picture-existence or normality assumption. The arbitrary exterior
must be supplied as its own target polygon, not confused with a relator. -/
theorem cellular_picture
    (hR : ∀ r ∈ R, ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = r)
    (hw : ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = w) :
    ∃ Q : CellPicture T, HEq Q.pairing P.pairing := by
  obtain ⟨j,hj,hl⟩ := P.cellular_index T hinv hR hw
  let Q : CellPicture T := {
    Dart := P.Dart
    pairing := P.pairing
    index := j
    mapped := hj
    respects := T.respects_of_edge P.pairing j hj (by
      intro x
      rw [hl,hl,hinv]
      exact P.paired x)
    genusZero := P.genusZero }
  exact ⟨Q,HEq.rfl⟩

end WordPicture

/-- Literal null words produce actual indexed target-cell pictures whenever
these are the given attaching polygons together with one exterior polygon. -/
theorem cellular_picture_existence
    (hR : ∀ r ∈ R, ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = r)
    (hw : ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = w)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    Nonempty (CellPicture.{0} T) := by
  obtain ⟨P⟩ := literal_picture_existence w h
  obtain ⟨Q,_⟩ := P.cellular_picture T hinv hR hw
  exact ⟨Q⟩

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureFillingAlgebra.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
variable {A : Type*} {R : Set (Word A)}
namespace SymmetricRelator
lemma filling {w : Word A} (h : SymmetricRelator R w) : Homotopy R w [] 1 := by
  rcases h with h | h
  · simpa using Homotopy.move (Move.face [] [] w h)
  · simpa using Homotopy.move (Move.reverseFace [] [] (FreeGroup.invRev w) h)
end SymmetricRelator
namespace Homotopy
lemma rotate_filling {w : Word A} {n : ℕ} (h : Homotopy R w [] n)
    (i : ℕ) (hi : i ≤ w.length) : Homotopy R (w.rotate i) [] n := by
  rw [List.rotate_eq_drop_append_take hi]
  apply Homotopy.rotate_null
  simpa only [List.take_append_drop] using h

/-- The paid step for peeling an actual adjacent relator: its first side is
paired to the first outside side. All other new boundary letters stay literal. -/
lemma peel {a b : A × Bool} {l r : Word A} {n : ℕ}
    (hp : b = invLetter a) (hr : Homotopy R (b::r) [] 1)
    (h : Homotopy R (r++l) [] n) : Homotopy R (a::l) [] (1+n) := by
  have h₁ : Homotopy R (a::l) (a::b::(r++l)) 1 := by
    simpa only [List.singleton_append,List.cons_append,List.nil_append] using
      (hr.contextual [a] l).symm
  have hf : FreeGroup.mk [a,b] = 1 := by
    rw [hp]
    change FreeGroup.mk ([a] ++ FreeGroup.invRev [a]) = 1
    rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk,mul_inv_cancel]
  have h₂ : Homotopy R (a::b::(r++l)) (r++l) 0 := Homotopy.free (by
    change FreeGroup.mk ([a,b]++(r++l)) = _
    rw [← FreeGroup.mul_mk,hf,one_mul])
  simpa only [Nat.add_zero] using (h₁.trans h₂).trans h
end Homotopy
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI

end

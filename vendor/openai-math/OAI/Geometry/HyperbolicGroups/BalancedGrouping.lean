-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.WalkClasses
import OAI.Geometry.HyperbolicGroups.Fragment
import OAI.Geometry.HyperbolicGroups.WalkNormal
import OAI.Geometry.HyperbolicGroups.PathInSet
import OAI.Geometry.HyperbolicGroups.DipoleStepChain

-- OAI/Geometry/HyperbolicGroups/WalkRadial.lean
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

def RadialInjective (apex : V → Bool) : Prop := ∀ a b,
  apex (T.start (T.label (P.index a))) = true → P.pairing.vertex.SameCycle a b →
    T.label (P.index a) = T.label (P.index b) → a = b

lemma makeSimpleRadial (apex : V → Bool)
    (hr : ∀ s, apex (T.start (T.label s)) = true →
      apex (T.start (T.rev (T.label s))) = false) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Retains Q) ∧
      Q.Simple ∧ Q.RadialInjective apex ∧ Q.chain = P.chain := by
  obtain ⟨P',⟨hret⟩,hs,hc⟩ := P.makeSimple
  obtain ⟨N,hf,hN,hG,hinj⟩ := PictureMap.normalize_radial apex P'.respects P'.genusZero
    (fun x => hr (P'.index x))
  let Q : WalkPicture.{u} T := {
    Dart := P'.Dart
    pairing := N
    index := P'.index
    closed := by unfold PictureMap.FaceClosed; rw [hf]; exact P'.closed
    kind := by unfold PictureMap.FaceKind; rw [hf]; exact P'.kind
    paired := hN.2
    genusZero := hG }
  have hRQ : P'.Retains Q := {
    map := id
    injective := Function.injective_id
    index := fun _ => rfl
    face := fun x _ => congrArg (fun p : Perm P'.Dart => p x) hf
    complete := fun x _ => ⟨x,rfl⟩ }
  refine ⟨Q,⟨Retains.trans P hret hRQ⟩,?_,hinj,hc⟩
  change ∀ a b, _ → N.face.SameCycle a b → _ → a = b
  rw [hf]; exact hs

/-- Simultaneous macro simplicity, top-side cancellation, and radial-label
injectivity. Cross-pairing radial sides may create new cancellable macro
adjacencies; the induction re-tests and removes them rather than silently
assuming old reducedness survives a switch. -/
theorem normalize_radial (apex : V → Bool)
    (hr : ∀ s, apex (T.start (T.label s)) = true →
      apex (T.start (T.rev (T.label s))) = false) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.NoBigon ∧
      Q.Reduced ∧ Q.RadialInjective apex ∧ Q.chain = P.chain := by
  classical
  have produce : ∀ n, ∀ P : WalkPicture.{u} T, Fintype.card P.Dart = n →
      ∃ Q : WalkPicture.{u} T, Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.NoBigon ∧
        Q.Reduced ∧ Q.RadialInjective apex ∧ Q.chain = P.chain := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hn
      obtain ⟨P',⟨hret⟩,hs,hrad,hc⟩ := P.makeSimpleRadial apex hr
      have hle : Fintype.card P'.Dart ≤ n := by
        rw [← hn]
        exact Fintype.card_le_of_injective _ hret.injective
      by_cases hnb : P'.NoBigon
      · by_cases hred : P'.Reduced
        · exact ⟨P',⟨hret⟩,hs,hnb,hred,hrad,hc⟩
        · obtain ⟨a,ha⟩ := not_forall.mp hred
          have ha : T.free (T.kind (P'.index a)) = true ∧
              P'.index (P'.pairing.edge a) = T.opposite (P'.index a) := by
            simpa only [Classical.not_imp,not_not] using ha
          have hf := P'.opposite_distinct_faces hs hnb ha.1 ha.2
          let P₀ := P'.cancelledSide ha.1 ha.2 hf
          have hsmall : Fintype.card P₀.Dart < n := by
            apply lt_of_lt_of_le _ hle
            exact Fintype.card_subtype_lt (x := a) (by intro h; exact h.1 rfl)
          obtain ⟨Q,⟨hq⟩,hqs,hqn,hqr,hqd,hqc⟩ := ih _ hsmall P₀ rfl
          obtain ⟨hcancel⟩ := P'.cancelledSide_retains ha.1 ha.2 hf
          exact ⟨Q,⟨Retains.trans P hret (Retains.trans P' hcancel hq)⟩,hqs,hqn,hqr,hqd,
            hqc.trans ((P'.cancelledSide_chain ha.1 ha.2 hf).trans hc)⟩
      · obtain ⟨a,ha⟩ := not_forall.mp hnb
        have ha : T.free (T.kind (P'.index a)) = true ∧
            P'.pairing.face (P'.pairing.face a) = a := by
          simpa only [Classical.not_imp,not_not] using ha
        let P₀ := P'.deletedBigon ha.1 ha.2
        have hsmall : Fintype.card P₀.Dart < n := by
          apply lt_of_lt_of_le _ hle
          exact Fintype.card_subtype_lt (x := a) (by intro h; exact h.1 rfl)
        obtain ⟨Q,⟨hq⟩,hqs,hqn,hqr,hqd,hqc⟩ := ih _ hsmall P₀ rfl
        obtain ⟨hdel⟩ := P'.deletedBigon_retains ha.1 ha.2
        exact ⟨Q,⟨Retains.trans P hret (Retains.trans P' hdel hq)⟩,hqs,hqn,hqr,hqd,
          hqc.trans ((P'.deletedBigon_chain ha.1 ha.2).trans hc)⟩
  exact produce (Fintype.card P.Dart) P rfl

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureDual.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
namespace PictureMap
variable {D : Type*} (P : PictureMap D)

/-- Literal rotation-system duality: faces and vertices exchange, while
individual edge-side copies and their pairing are unchanged. -/
def dual : PictureMap D where
  face := P.vertex
  edge := P.edge
  edge_sq := P.edge_sq
  edge_ne := P.edge_ne

@[simp] lemma dual_edge : P.dual.edge = P.edge := rfl
@[simp] lemma dual_face : P.dual.face = P.vertex := rfl
@[simp] lemma dual_vertex : P.dual.vertex = P.face := by
  change (P.face * P.edge) * P.edge = P.face
  rw [mul_assoc,P.edge_sq,mul_one]
@[simp] lemma dual_dual : P.dual.dual = P := by
  cases P
  simp only [dual,vertex,mul_assoc]
  congr 1
  rename_i f e hs hn
  rw [hs,mul_one]

variable [Fintype D]

lemma dual_components : P.dual.components = P.components := by
  apply le_antisymm
  · apply P.dual.components_le
    · intro x
      exact P.vertex_le_components (SameCycle.rfl.apply_right)
    · intro x
      exact P.edge_le_components (SameCycle.rfl.apply_right)
  · apply P.components_le
    · intro x
      apply P.dual.vertex_le_components
      rw [P.dual_vertex]
      exact SameCycle.rfl.apply_right
    · intro x
      exact P.dual.edge_le_components (SameCycle.rfl.apply_right)

variable [DecidableEq D]

@[simp] lemma dual_euler : P.dual.euler = P.euler := by
  simp only [euler,dual_vertex,dual_face]
  omega

lemma dual_genusZero (h : P.GenusZero) : P.dual.GenusZero := by
  change P.dual.euler = 2 * (Nat.card (Quotient P.dual.components) : ℤ)
  rw [P.dual_euler,P.dual_components]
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

-- OAI/Geometry/HyperbolicGroups/PictureUnderlyingGraph.lean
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

/-- The vertices of the actual rotation system, without collapsing darts or
parallel edge copies. Only the associated simple adjacency ignores loops. -/
abbrev GraphVertex := Quotient (SameCycle.setoid M.vertex)

def vertexClass (x : D) : M.GraphVertex := Quotient.mk _ x

omit [DecidableEq D] [Fintype D] in
lemma vertexClass_eq_iff (x y : D) :
    M.vertexClass x = M.vertexClass y ↔ M.vertex.SameCycle x y :=
  Quotient.eq

/-- The underlying simple graph used in the planar-separator argument.
Its adjacency is induced by real edge copies of the rotation system. -/
def underlyingGraph : SimpleGraph M.GraphVertex where
  Adj v w := v ≠ w ∧ ∃ x : D, M.vertexClass x = v ∧ M.vertexClass (M.edge x) = w
  symm := ⟨by
    rintro v w ⟨hne,x,hx,he⟩
    exact ⟨hne.symm,M.edge x,he,by rw [M.edge_edge]; exact hx⟩⟩
  loopless := ⟨by rintro v ⟨h,_⟩; exact h rfl⟩

omit [DecidableEq D] [Fintype D] in
lemma underlying_adj_iff (v w : M.GraphVertex) :
    M.underlyingGraph.Adj v w ↔ v ≠ w ∧ ∃ x : D,
      M.vertexClass x = v ∧ M.vertexClass (M.edge x) = w := Iff.rfl

omit [DecidableEq D] in
/-- Distinct neighbors inject into actual incident darts. This is the exact
reason the multigraph valence bound also bounds the underlying simple degree. -/
theorem underlying_neighbor_card_le (v : M.GraphVertex) :
    Nat.card (M.underlyingGraph.neighborSet v) ≤ Nat.card {x : D // M.vertexClass x = v} := by
  let f : M.underlyingGraph.neighborSet v → {x : D // M.vertexClass x = v} := fun w =>
    ⟨w.property.2.choose,w.property.2.choose_spec.1⟩
  apply Nat.card_le_card_of_injective f
  intro a b hab
  apply Subtype.ext
  have hx : (f a).val = (f b).val := congrArg Subtype.val hab
  exact a.property.2.choose_spec.2.symm.trans
    ((congrArg (fun x => M.vertexClass (M.edge x)) hx).trans b.property.2.choose_spec.2)

def vertex_fiber_equiv (x : D) :
    {y : D // M.vertexClass y = M.vertexClass x} ≃ {y : D // M.vertex.SameCycle x y} :=
  Equiv.subtypeEquivRight fun y => (M.vertexClass_eq_iff y x).trans sameCycle_comm

lemma underlying_neighbor_card_le_cycle (x : D) :
    Nat.card (M.underlyingGraph.neighborSet (M.vertexClass x)) ≤
      Fintype.card {y : D // M.vertex.SameCycle x y} := by
  have h := M.underlying_neighbor_card_le (M.vertexClass x)
  rw [Nat.card_congr (M.vertex_fiber_equiv x)] at h
  simpa only [Nat.card_eq_fintype_card] using h

omit [DecidableEq D] in
lemma components_le_underlying_reachable :
    M.components ≤ Setoid.comap M.vertexClass M.underlyingGraph.reachableSetoid := by
  apply sup_le
  · intro x y h
    change M.underlyingGraph.Reachable (M.vertexClass x) (M.vertexClass y)
    rw [(M.vertexClass_eq_iff x y).mpr h]
  · apply sameCycle_le_of_apply
    intro x
    change M.underlyingGraph.Reachable (M.vertexClass x) (M.vertexClass (M.edge x))
    by_cases h : M.vertexClass x = M.vertexClass (M.edge x)
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨h,x,rfl,rfl⟩

/-- Sending each rotation vertex to its true connected component. -/
def graphComponent : M.GraphVertex → Quotient M.components :=
  Quotient.map id (fun _ _ h => M.vertex_le_components h)

omit [DecidableEq D] [Fintype D] in
lemma graphComponent_adj {v w : M.GraphVertex} (h : M.underlyingGraph.Adj v w) :
    M.graphComponent v = M.graphComponent w := by
  obtain ⟨hne,x,rfl,rfl⟩ := h
  exact Quotient.sound (M.edge_le_components SameCycle.rfl.apply_right)

omit [DecidableEq D] [Fintype D] in
lemma graphComponent_reachable {v w : M.GraphVertex} (h : M.underlyingGraph.Reachable v w) :
    M.graphComponent v = M.graphComponent w := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h p ih => exact (M.graphComponent_adj h).trans ih

omit [DecidableEq D] in
/-- Simple-graph reachability is exactly connectivity of the actual side
identifications, not an additional assumption about a planar drawing. -/
theorem underlying_reachable_iff (x y : D) :
    M.underlyingGraph.Reachable (M.vertexClass x) (M.vertexClass y) ↔ M.components x y := by
  constructor
  · intro h
    exact Quotient.exact (M.graphComponent_reachable h)
  · intro h; exact M.components_le_underlying_reachable h

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureBoundaryParity.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

/-- A cyclic word cannot have just one change of color. The colors need not
be Boolean; the proof counts the occurrences of the color at the exceptional
position. This is the literal rotation-system boundary conservation law. -/
lemma perm_transition_not_unique {C : Type*} (p : Perm D) (color : D → C) (x : D)
    (hx : color (p x) ≠ color x) :
    ∃ y : D, y ≠ x ∧ p.SameCycle x y ∧ color (p y) ≠ color y := by
  classical
  by_contra h
  push Not at h
  let V := {y : D // p.SameCycle x y}
  let z : V := ⟨x,SameCycle.rfl⟩
  let r : Perm V := p.subtypePerm (fun y => sameCycle_apply_right)
  let f : V → ℕ := fun y => if color y.val = color x then 1 else 0
  have hz : f z = 1 := by simp [f,z]
  have hrz : f (r z) = 0 := by
    change (if color (p x) = color x then 1 else 0) = 0
    simp only [ite_eq_right hx]
  have hrest : ∀ y ∈ (Finset.univ : Finset V).erase z, f (r y) = f y := by
    intro y hy
    have hne : y.val ≠ x := fun he => (Finset.mem_erase.mp hy).1 (Subtype.ext he)
    have hc := h y.val hne y.property
    change (if color (p y.val) = color x then 1 else 0) =
      (if color y.val = color x then 1 else 0)
    rw [hc]
  have hs := Equiv.sum_comp r f
  have hs₁ := Finset.sum_erase_add (Finset.univ : Finset V) (f ∘ r) (Finset.mem_univ z)
  have hs₂ := Finset.sum_erase_add (Finset.univ : Finset V) f (Finset.mem_univ z)
  have he : ∑ y ∈ (Finset.univ : Finset V).erase z, (f ∘ r) y =
      ∑ y ∈ (Finset.univ : Finset V).erase z, f y := by
    apply Finset.sum_congr rfl
    exact hrest
  change (∑ y ∈ (Finset.univ : Finset V).erase z, (f ∘ r) y) + f (r z) = _ at hs₁
  rw [he,hrz] at hs₁
  rw [hz] at hs₂
  change (∑ y : V, f (r y)) = ∑ y : V, f y at hs
  simp only [Function.comp_apply] at hs₁
  omega

namespace PictureMap
variable (M : PictureMap D)

/-- If a coloring is constant around faces, every vertex incident to a
color-boundary edge has at least TWO distinct incident boundary darts.
Parallel edges and loops are retained; there is no simple-graph assumption. -/
theorem boundary_dart_not_unique {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (x : D)
    (hx : color (M.edge x) ≠ color x) :
    ∃ y : D, y ≠ x ∧ M.vertexClass y = M.vertexClass x ∧
      color (M.edge y) ≠ color y := by
  have hv : ∀ y, color (M.vertex y) = color (M.edge y) := by
    intro y
    exact hface (M.edge y)
  obtain ⟨y,hne,hcycle,hy⟩ := perm_transition_not_unique M.vertex color x (by rwa [hv])
  refine ⟨y,hne,(M.vertexClass_eq_iff y x).mpr hcycle.symm,?_⟩
  rwa [hv] at hy

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SubpairingGraph.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [Fintype D] in
lemma swaps_fix_of_outside (l : List (D × D)) (x : D)
    (h : ∀ ab ∈ l, x ≠ ab.1 ∧ x ≠ ab.2) : swaps l x = x := by
  induction l with
  | nil => rfl
  | cons ab l ih =>
    change swap ab.1 ab.2 (swaps l x) = x
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    exact swap_apply_of_ne_of_ne (h ab List.mem_cons_self).1
      (h ab List.mem_cons_self).2

namespace PictureMap
variable (M : PictureMap D) (q : Perm D) (hq : q*q = 1)

def subpairingGraph : SimpleGraph M.GraphVertex where
  Adj v w := v ≠ w ∧ ∃ x : D, M.vertexClass x = v ∧ M.vertexClass (q x) = w
  symm := ⟨by
    rintro v w ⟨hne,x,hx,he⟩
    refine ⟨hne.symm,q x,he,?_⟩
    have hh : q (q x) = x := congrArg (fun p : Perm D => p x) hq
    rw [hh]; exact hx⟩
  loopless := ⟨by rintro v ⟨h,_⟩; exact h rfl⟩

omit [DecidableEq D] in
lemma subpairing_reachable (x y : D)
    (h : (SameCycle.setoid M.vertex ⊔ SameCycle.setoid q) x y) :
    (M.subpairingGraph q hq).Reachable (M.vertexClass x) (M.vertexClass y) := by
  have hle : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q ≤
      Setoid.comap M.vertexClass (M.subpairingGraph q hq).reachableSetoid := by
    apply sup_le
    · intro a b hab
      change (M.subpairingGraph q hq).Reachable (M.vertexClass a) (M.vertexClass b)
      rw [(M.vertexClass_eq_iff a b).mpr hab]
    · apply sameCycle_le_of_apply
      intro a
      change (M.subpairingGraph q hq).Reachable (M.vertexClass a) (M.vertexClass (q a))
      by_cases he : M.vertexClass a = M.vertexClass (q a)
      · rw [he]
      · exact SimpleGraph.Adj.reachable ⟨he,a,rfl,rfl⟩
  exact hle h

omit [DecidableEq D] in
lemma subpairing_connected [Nonempty D]
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤) :
    (M.subpairingGraph q hq).Connected := by
  have : Nonempty M.GraphVertex := ⟨M.vertexClass (Classical.arbitrary D)⟩
  apply SimpleGraph.Connected.mk
  intro v w
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective v
  obtain ⟨y,rfl⟩ := Quotient.mk_surjective w
  apply M.subpairing_reachable q hq x y
  rw [hspan]; trivial

lemma subpairing_edge_card_le (l : List (D × D)) (hl : swaps l = q)
    (hpairs : ∀ ab ∈ l, q ab.1 = ab.2) :
    Nat.card (M.subpairingGraph q hq).edgeSet ≤ l.length := by
  classical
  let f : D × D → Sym2 M.GraphVertex := fun ab => s(M.vertexClass ab.1,M.vertexClass ab.2)
  have hsub : (M.subpairingGraph q hq).edgeFinset ⊆ l.toFinset.image f := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf v w =>
      have hadj : (M.subpairingGraph q hq).Adj v w := by simpa using he
      obtain ⟨hne,x,rfl,rfl⟩ := hadj
      have hqx : q x ≠ x := fun hh => hne (congrArg M.vertexClass hh.symm)
      have hex : ∃ ab ∈ l, x = ab.1 ∨ x = ab.2 := by
        by_contra h
        push Not at h
        exact hqx (hl ▸ swaps_fix_of_outside l x h)
      obtain ⟨ab,hab,ha | hb⟩ := hex
      · apply Finset.mem_image.mpr
        refine ⟨ab,List.mem_toFinset.mpr hab,?_⟩
        dsimp only [f]
        rw [ha,hpairs ab hab]
      · apply Finset.mem_image.mpr
        refine ⟨ab,List.mem_toFinset.mpr hab,?_⟩
        have hh : q ab.2 = ab.1 := by
          rw [← hpairs ab hab]
          exact congrArg (fun p : Perm D => p ab.1) hq
        dsimp only [f]
        rw [hb,hh,Sym2.eq_swap]
  calc
    Nat.card (M.subpairingGraph q hq).edgeSet = (M.subpairingGraph q hq).edgeFinset.card := by
      rw [Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]
    _ ≤ (l.toFinset.image f).card := Finset.card_le_card hsub
    _ ≤ l.toFinset.card := Finset.card_image_le
    _ ≤ l.length := List.toFinset_card_le l

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureVertexCut.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D I : Type*} [DecidableEq D] [Fintype D] [Fintype I]
namespace PictureMap
variable (M : PictureMap D)

omit [DecidableEq D] in
lemma incident_darts_card (S : Finset M.GraphVertex) :
    Nat.card {x : D // M.vertexClass x ∈ S} =
      ∑ v : S, Nat.card {x : D // M.vertexClass x = v.val} := by
  let e : {x : D // M.vertexClass x ∈ S} ≃
      (v : S) × {x : D // M.vertexClass x = v.val} := {
    toFun := fun x => ⟨⟨M.vertexClass x.val,x.property⟩,x.val,rfl⟩
    invFun := fun x => ⟨x.2.val,by rw [x.2.property]; exact x.1.property⟩
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨⟨v,hv⟩,x,hx⟩; cases hx; rfl }
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

omit [DecidableEq D] [Fintype I] in
/-- Recover the true multigraph cut count from a vertex separator in the
underlying simple graph. Every unordered edge copy is retained; multiple
contacts inject into distinct incident darts of separator vertices. -/
theorem relative_cuts_le_separator (active : D → Prop) (part : M.GraphVertex → I)
    (S : Finset M.GraphVertex) (d : ℕ)
    (hdegree : ∀ v ∈ S, Nat.card {x : D // M.vertexClass x = v} ≤ d)
    (hhit : ∀ x, active x → active (M.edge x) →
      part (M.vertexClass x) ≠ part (M.vertexClass (M.edge x)) →
      M.vertexClass x ∈ S ∨ M.vertexClass (M.edge x) ∈ S) :
    Fintype.card (RelativeCutContact M active (part ∘ M.vertexClass)) ≤ d * S.card := by
  let f : RelativeCutContact M active (part ∘ M.vertexClass) →
      {x : D // M.vertexClass x ∈ S} := fun x =>
    if h : M.vertexClass x.val ∈ S then ⟨x.val,h⟩ else
      ⟨M.edge x.val,(hhit x.val x.property.1 x.property.2.1 x.property.2.2.1).resolve_left h⟩
  have hf : Function.Injective f := by
    intro x y heq
    have he := congrArg Subtype.val heq
    apply Subtype.ext
    dsimp only [f] at he
    split_ifs at he with hx hy hy
    · exact he
    · have hxlt := x.property.2.2.2
      have hylt := y.property.2.2.2
      change x.val = M.edge y.val at he
      have hh : M.number (M.edge y.val) < M.number y.val := by
        simpa only [he,M.edge_edge] using hxlt
      exact (lt_asymm hylt hh).elim
    · have hxlt := x.property.2.2.2
      have hylt := y.property.2.2.2
      change M.edge x.val = y.val at he
      have hh : M.number (M.edge x.val) < M.number x.val := by
        simpa only [← he,M.edge_edge] using hylt
      exact (lt_asymm hxlt hh).elim
    · exact M.edge.injective he
  have h1 := Nat.card_le_card_of_injective f hf
  have h2 : Nat.card {x : D // M.vertexClass x ∈ S} ≤ d * S.card := by
    rw [M.incident_darts_card]
    calc
      _ ≤ ∑ _v : S, d := Finset.sum_le_sum (fun v _ => hdegree v.val v.property)
      _ = d * S.card := by simp [mul_comm]
  simpa only [Nat.card_eq_fintype_card] using h1.trans h2

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PlanarEdgeOrdering.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [DecidableEq D] [Fintype D] in
lemma joins_append (s : Setoid D) (l r : List (D × D)) :
    joins s (l ++ r) = joins (joins s l) r := by
  induction l generalizing s with
  | nil => rfl
  | cons ab l ih => exact ih _

omit [Fintype D] in
lemma swaps_append (l r : List (D × D)) : swaps (l ++ r) = swaps l * swaps r := by
  simp only [swaps,List.map_append,List.prod_append]

/-- Equality in the Euler potential propagates to every initial segment.
It therefore rules out a hidden handle in every sub-pairing, not only in the
fully glued surface. -/
lemma potential_prefix_eq {p : Perm D} {s : Setoid D}
    (hp : SameCycle.setoid p ≤ s) (l r : List (D × D))
    (he : cycles (p * swaps (l ++ r)) - 2 * (Nat.card (Quotient (joins s (l ++ r))) : ℤ) =
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + (l ++ r).length) :
    cycles (p * swaps l) - 2 * (Nat.card (Quotient (joins s l)) : ℤ) =
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + l.length := by
  have h₁ := potential_list hp l
  have h₂ := potential_list (sameCycle_joins hp l) r
  rw [swaps_append,joins_append,← mul_assoc,List.length_append,Nat.cast_add] at he
  omega

/-- At an Euler-equality step, an edge already in a connected component MUST
split a boundary cycle. Merging two boundary cycles within that component
would create a handle and strictly lose two units of Euler potential. -/
lemma potential_step_sameCycle {p : Perm D} {s : Setoid D}
    (hp : SameCycle.setoid p ≤ s) (a b : D)
    (he : cycles (p * swap a b) - 2 * (Nat.card (Quotient (glue s a b)) : ℤ) =
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + 1) :
    p.SameCycle a b ↔ s a b := by
  refine ⟨fun h => hp h,?_⟩
  intro hs
  by_contra hn
  rw [glue_eq_of_rel _ _ _ hs] at he
  have hc := cycles_merge_right p hn
  omega

namespace PictureMap
variable (M : PictureMap D)

lemma paired_joins (l : List (D × D)) (hl : swaps l = M.edge)
    (hpairs : ∀ ab ∈ l, M.edge ab.1 = ab.2) :
    joins (SameCycle.setoid M.vertex) l = M.components := by
  apply le_antisymm
  · apply joins_le _ _ _ M.vertex_le_components
    intro ab hab
    apply M.edge_le_components
    rw [← hpairs ab hab]
    exact SameCycle.rfl.apply_right
  · apply sup_le
    · exact le_joins _ _
    · have h₁ : SameCycle.setoid (1 : Perm D) ≤ SameCycle.setoid M.vertex := by
        intro a b hab
        exact (hab.eq_of_left rfl).sameCycle M.vertex
      have h := sameCycle_joins h₁ l
      simpa only [one_mul,hl] using h

lemma paired_potential_eq (hG : M.GenusZero) (l : List (D × D))
    (hl : swaps l = M.edge) (hn : 2 * l.length = Fintype.card D)
    (hpairs : ∀ ab ∈ l, M.edge ab.1 = ab.2) :
    cycles (M.vertex * swaps l) -
      2 * (Nat.card (Quotient (joins (SameCycle.setoid M.vertex) l)) : ℤ) =
      cycles M.vertex - 2 * (Nat.card (Quotient (SameCycle.setoid M.vertex)) : ℤ) + l.length := by
  rw [M.paired_joins l hl hpairs,hl]
  have hv : M.vertex * M.edge = M.face := by rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rw [hv,← cycles_eq_card_classes]
  have he : M.euler = cycles M.vertex + cycles M.face - l.length := by
    rw [euler]
    omega
  change M.euler = _ at hG
  omega

/-- Every actual genus-zero side pairing admits an edge ordering in which
EVERY partial gluing is maximally planar. This is a finite-permutation
consequence of the actual Euler definition, not a planarity assumption. -/
theorem planar_pairing_order (hG : M.GenusZero) :
    ∃ l : List (D × D), swaps l = M.edge ∧ 2 * l.length = Fintype.card D ∧
      (∀ ab ∈ l, ab.1 ≠ ab.2 ∧ M.edge ab.1 = ab.2) ∧
      ∀ (r t : List (D × D)) (a b : D), l = r ++ (a,b)::t →
        ((M.vertex * swaps r).SameCycle a b ↔ joins (SameCycle.setoid M.vertex) r a b) := by
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs M.edge M.edge_sq
  have hsupp : M.edge.support = Finset.univ := by
    ext x; simp only [mem_support,Finset.mem_univ,iff_true]; exact M.edge_ne x
  rw [hsupp,Finset.card_univ] at hn
  refine ⟨l,hl,hn,hpairs,?_⟩
  intro r t a b he
  have hfull := M.paired_potential_eq hG l hl hn (fun ab hab => (hpairs ab hab).2)
  rw [he] at hfull
  have hr := potential_prefix_eq (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl r ((a,b)::t) hfull
  have hmid : cycles (M.vertex * swaps (r ++ [(a,b)])) -
      2 * (Nat.card (Quotient (joins (SameCycle.setoid M.vertex) (r ++ [(a,b)]))) : ℤ) =
      cycles M.vertex - 2 * (Nat.card (Quotient (SameCycle.setoid M.vertex)) : ℤ) + (r ++ [(a,b)]).length := by
    apply potential_prefix_eq (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl (r ++ [(a,b)]) t
    simpa only [List.append_assoc,List.singleton_append] using hfull
  apply potential_step_sameCycle (sameCycle_joins (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl r) a b
  rw [swaps_append,show swaps [(a,b)] = swap a b from by simp only [swaps,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one],← mul_assoc,joins_append] at hmid
  simp only [joins,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] at hmid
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

-- OAI/Geometry/HyperbolicGroups/PlanarSubpairing.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma joins_pairing (p q : Perm D) (l : List (D × D)) (hl : swaps l = q)
    (hpairs : ∀ ab ∈ l, q ab.1 = ab.2) :
    joins (SameCycle.setoid p) l = SameCycle.setoid p ⊔ SameCycle.setoid q := by
  apply le_antisymm
  · apply joins_le _ _ _ le_sup_left
    intro ab hab
    apply (show SameCycle.setoid q ≤ SameCycle.setoid p ⊔ SameCycle.setoid q from le_sup_right)
    rw [← hpairs ab hab]; exact SameCycle.rfl.apply_right
  · apply sup_le (le_joins _ _)
    have h₁ : SameCycle.setoid (1 : Perm D) ≤ SameCycle.setoid p := by
      intro a b hab; exact (hab.eq_of_left rfl).sameCycle p
    have h := sameCycle_joins h₁ l
    simpa only [one_mul,hl] using h

namespace PictureMap
variable (M : PictureMap D) (q : Perm D)
variable (hsub : ∀ x, q x = x ∨ q x = M.edge x)
include hsub

omit [DecidableEq D] [Fintype D] in
lemma subpairing_edge (x : D) : q (M.edge x) = M.edge (q x) := by
  rcases hsub x with hx | hx
  · rw [hx]
    rcases hsub (M.edge x) with he | he
    · exact he
    · rw [M.edge_edge] at he
      have hh := q.injective (he.trans hx.symm)
      exact False.elim (M.edge_ne x hh)
  · rw [hx,M.edge_edge]
    rcases hsub (M.edge x) with he | he
    · have hh := q.injective (hx.trans he.symm)
      exact False.elim ((M.edge_ne x) hh.symm)
    · simpa only [M.edge_edge] using he

omit [DecidableEq D] [Fintype D] in
lemma subpairing_sq : q * q = 1 := by
  ext x
  change q (q x) = x
  rcases hsub x with hx | hx
  · rw [hx,hx]
  · rw [hx,M.subpairing_edge q hsub x,hx,M.edge_edge]

omit [DecidableEq D] [Fintype D] in
lemma complement_subpairing (x : D) : (q * M.edge) x = x ∨ (q * M.edge) x = M.edge x := by
  rw [mul_apply,M.subpairing_edge q hsub x]
  rcases hsub x with hx | hx
  · exact Or.inr (congrArg M.edge hx)
  · exact Or.inl ((congrArg M.edge hx).trans (M.edge_edge x))

lemma complement_support : (q * M.edge).support = Finset.univ \ q.support := by
  ext x
  simp only [mem_support,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not]
  rw [mul_apply,M.subpairing_edge q hsub x]
  rcases hsub x with hx | hx
  · rw [hx]; exact ⟨fun _ => rfl,fun _ => M.edge_ne x⟩
  · rw [hx,M.edge_edge]
    simp only [ne_eq,not_true_eq_false]
    exact iff_of_false (fun h => h) (M.edge_ne x)

/-- Literal edge-subgraph planarity with retained vertex slots. Fixed points
of q are unpaired stubs, so support/2 counts ONLY remaining edges. This
Euler equation is proved for EVERY chosen subset of actual edges, and is the
subgraph input needed in a recursive planar separator construction. -/
theorem subpairing_euler (hG : M.GenusZero) :
    cycles M.vertex + cycles (M.vertex * q) - (q.support.card : ℤ) / 2 =
      2 * (Nat.card (Quotient (SameCycle.setoid M.vertex ⊔ SameCycle.setoid q)) : ℤ) := by
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs q (M.subpairing_sq q hsub)
  let r := q * M.edge
  have hrsub := M.complement_subpairing q hsub
  obtain ⟨t,ht,htn,htpairs⟩ := involution_pairs r (M.subpairing_sq r hrsub)
  have hsupp : q.support.card + r.support.card = Fintype.card D := by
    rw [show r.support = Finset.univ \ q.support from M.complement_support q hsub]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have hh := Finset.card_le_card (Finset.subset_univ q.support)
    rw [Finset.card_univ] at hh
    omega
  have hprod : swaps (l ++ t) = M.edge := by
    rw [swaps_append,show swaps l = q from hl,show swaps t = r from ht]
    change q * (q * M.edge) = M.edge
    rw [← mul_assoc,M.subpairing_sq q hsub,one_mul]
  have hlen : 2 * (l ++ t).length = Fintype.card D := by
    rw [List.length_append]; omega
  have hact : ∀ ab ∈ l ++ t, M.edge ab.1 = ab.2 := by
    intro ab hab
    rcases List.mem_append.mp hab with hab | hab
    · obtain ⟨hne,he⟩ := hpairs ab hab
      rcases hsub ab.1 with hx | hx
      · exact False.elim (hne (hx.symm.trans he))
      · exact hx.symm.trans he
    · obtain ⟨hne,he⟩ := htpairs ab hab
      rcases hrsub ab.1 with hx | hx
      · exact False.elim (hne (hx.symm.trans he))
      · exact hx.symm.trans he
  have hfull := M.paired_potential_eq hG (l ++ t) hprod hlen hact
  have hp := potential_prefix_eq (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl l t hfull
  rw [joins_pairing M.vertex q l hl (fun ab hab => (hpairs ab hab).2),
    show swaps l = q from hl,← cycles_eq_card_classes] at hp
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

-- OAI/Geometry/HyperbolicGroups/GraphSubpairing.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}
variable (M : PictureMap D)

/-- Retain all literal edge copies whose endpoints are adjacent in T.
Fixed darts are stubs; no parallel edge is silently identified. -/
def graphPairing (T : SimpleGraph M.GraphVertex) : Perm D :=
  Function.Involutive.toPerm (fun x => if T.Adj (M.vertexClass x) (M.vertexClass (M.edge x))
    then M.edge x else x) (by
    intro x
    by_cases h : T.Adj (M.vertexClass x) (M.vertexClass (M.edge x))
    · simp only [ite_eq_left h,M.edge_edge,ite_eq_left h.symm]
    · simp only [ite_eq_right h])

lemma graphPairing_apply (T : SimpleGraph M.GraphVertex) (x : D) :
    M.graphPairing T x = if T.Adj (M.vertexClass x) (M.vertexClass (M.edge x))
      then M.edge x else x := rfl

lemma graphPairing_sub (T : SimpleGraph M.GraphVertex) (x : D) :
    M.graphPairing T x = x ∨ M.graphPairing T x = M.edge x := by
  rw [M.graphPairing_apply]; split_ifs <;> simp

lemma graphPairing_graph (T : SimpleGraph M.GraphVertex) (hle : T ≤ M.underlyingGraph) :
    M.subpairingGraph (M.graphPairing T) (M.subpairing_sq _ (M.graphPairing_sub T)) = T := by
  ext v w
  constructor
  · rintro ⟨hne,x,rfl,rfl⟩
    rw [M.graphPairing_apply] at hne ⊢
    split_ifs at hne ⊢ with h
    · exact h
    · exact (hne rfl).elim
  · intro h
    obtain ⟨hne,x,hx,hy⟩ := hle h
    refine ⟨hne,x,hx,?_⟩
    rw [M.graphPairing_apply,ite_eq_left (by rwa [hx,hy])]
    exact hy

lemma subpairing_span_of_connected (q : Perm D) (hq : q*q = 1)
    (hc : (M.subpairingGraph q hq).Connected) :
    SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ := by
  let s := SameCycle.setoid M.vertex ⊔ SameCycle.setoid q
  let f : M.GraphVertex → Quotient s := Quotient.map id (show SameCycle.setoid M.vertex ≤ s from le_sup_left)
  have hadj : ∀ {v w}, (M.subpairingGraph q hq).Adj v w → f v = f w := by
    rintro v w ⟨_,x,rfl,rfl⟩
    exact Quotient.sound ((show SameCycle.setoid q ≤ s from le_sup_right) (SameCycle.rfl.apply_right (f := q)))
  have hpath : ∀ {v w}, (M.subpairingGraph q hq).Walk v w → f v = f w := by
    intro v w p
    induction p with
    | nil => rfl
    | cons h p ih => exact (hadj h).trans ih
  apply top_unique
  intro x y _
  obtain ⟨p⟩ := hc (M.vertexClass x) (M.vertexClass y)
  exact Quotient.exact (hpath p)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PairingForest.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}

/-- Kruskal's spanning forest, retaining literal paired-side indices. -/
def forestEdges (s : Setoid D) : List (D × D) → List (D × D)
  | [] => []
  | (a,b)::l => if s a b then forestEdges s l else (a,b)::forestEdges (glue s a b) l

lemma forestEdges_sublist (s : Setoid D) (l : List (D × D)) : (forestEdges s l).Sublist l := by
  induction l generalizing s with
  | nil => exact List.Sublist.refl _
  | cons ab l ih =>
    simp only [forestEdges]
    split_ifs
    · exact (ih s).cons _
    · exact (ih _).cons_cons _

lemma forestEdges_joins (s : Setoid D) (l : List (D × D)) :
    joins s (forestEdges s l) = joins s l := by
  induction l generalizing s with
  | nil => rfl
  | cons ab l ih =>
    simp only [forestEdges]
    split_ifs with h
    · rw [ih,joins,glue_eq_of_rel _ _ _ h]
    · exact ih _

variable [Fintype D]

lemma forestEdges_card (s : Setoid D) (l : List (D × D)) :
    (Nat.card (Quotient (joins s l)) : ℤ) + (forestEdges s l).length = Nat.card (Quotient s) := by
  induction l generalizing s with
  | nil => simp only [joins,forestEdges,List.length_nil,Nat.cast_zero,add_zero]
  | cons ab l ih =>
    simp only [forestEdges]
    split_ifs with h
    · rw [joins,glue_eq_of_rel _ _ _ h]; exact ih s
    · have hc := card_glue s ab.1 ab.2
      rw [ite_eq_right h] at hc
      have hh := ih (glue s ab.1 ab.2)
      simp only [joins,List.length_cons,Nat.cast_add,Nat.cast_one]
      omega

variable [DecidableEq D]

lemma forestEdges_cycles (p : Perm D) (s : Setoid D) (hp : SameCycle.setoid p ≤ s)
    (l : List (D × D)) :
    cycles (p * swaps (forestEdges s l)) = cycles p - (forestEdges s l).length := by
  induction l generalizing p s with
  | nil => simp only [forestEdges,swaps,List.map_nil,List.prod_nil,mul_one,List.length_nil,Nat.cast_zero,sub_zero]
  | cons ab l ih =>
    simp only [forestEdges]
    split_ifs with h
    · exact ih p s hp
    · have hh := ih (p * swap ab.1 ab.2) (glue s ab.1 ab.2) (sameCycle_glue hp _ _)
      have hc := cycles_merge_right p (fun hab => h (hp hab))
      have he : swaps (ab :: forestEdges (glue s ab.1 ab.2) l) =
          swap ab.1 ab.2 * swaps (forestEdges (glue s ab.1 ab.2) l) := rfl
      rw [he,← mul_assoc,hh]
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      omega

omit [DecidableEq D] in
lemma setoid_eq_of_card_eq {s t : Setoid D} (hle : s ≤ t)
    (hc : Nat.card (Quotient s) = Nat.card (Quotient t)) : s = t := by
  let f : Quotient s → Quotient t := Quotient.map id (fun _ _ h => hle h)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective y
    exact ⟨Quotient.mk s x,rfl⟩
  have hi : Function.Injective f := ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hf,hc⟩).1
  apply le_antisymm hle
  intro x y h
  exact Quotient.exact (hi (show f (Quotient.mk s x) = f (Quotient.mk s y) from Quotient.sound h))

namespace PictureMap
variable (M : PictureMap D)

omit [Fintype D] in
lemma swap_subpair (a b : D) (he : M.edge a = b) (x : D) :
    swap a b x = x ∨ swap a b x = M.edge x := by
  by_cases ha : x = a
  · subst x; exact Or.inr (by rw [swap_apply_left,he])
  by_cases hb : x = b
  · subst x; apply Or.inr
    rw [swap_apply_right,← he,M.edge_edge]
  · exact Or.inl (swap_apply_of_ne_of_ne ha hb)

omit [Fintype D] [DecidableEq D] in
lemma subpairing_mul (q r : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)
    (hr : ∀ x, r x = x ∨ r x = M.edge x) (x : D) :
    (q*r) x = x ∨ (q*r) x = M.edge x := by
  rw [mul_apply]
  rcases hr x with hx | hx
  · rw [hx]; exact hq x
  · rw [hx,M.subpairing_edge q hq x]
    rcases hq x with hy | hy
    · exact Or.inr (congrArg M.edge hy)
    · exact Or.inl ((congrArg M.edge hy).trans (M.edge_edge x))

omit [Fintype D] in
lemma swaps_subpairing (l : List (D × D)) (hl : ∀ ab ∈ l, M.edge ab.1 = ab.2) (x : D) :
    swaps l x = x ∨ swaps l x = M.edge x := by
  induction l generalizing x with
  | nil => exact Or.inl rfl
  | cons ab l ih =>
    apply M.subpairing_mul (swap ab.1 ab.2) (swaps l)
    · exact M.swap_subpair _ _ (hl _ (by simp))
    · exact ih (fun cd hc => hl cd (List.mem_cons_of_mem _ hc))

/-- An actual spanning forest sub-pairing. It has precisely one boundary
cycle per component; no topological drawing, tree axiom, or separator is
assumed. This constructor is valid even before imposing genus zero. -/
theorem spanning_forest : ∃ q : Perm D,
    (∀ x, q x = x ∨ q x = M.edge x) ∧
    SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = M.components ∧
    cycles (M.vertex * q) = (Nat.card (Quotient M.components) : ℤ) := by
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs M.edge M.edge_sq
  let t := forestEdges (SameCycle.setoid M.vertex) l
  let q := swaps t
  have hmem : ∀ ab ∈ t, M.edge ab.1 = ab.2 := by
    intro ab hab
    exact (hpairs ab ((forestEdges_sublist _ l).subset hab)).2
  have hq := M.swaps_subpairing t hmem
  have hb : cycles (M.vertex * q) = (Nat.card (Quotient M.components) : ℤ) := by
    have hc := forestEdges_cycles M.vertex (SameCycle.setoid M.vertex) le_rfl l
    have hn := forestEdges_card (SameCycle.setoid M.vertex) l
    rw [M.paired_joins l hl (fun ab hab => (hpairs ab hab).2),← cycles_eq_card_classes] at hn
    change cycles (M.vertex * q) = _ at hc
    omega
  have hle : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q ≤ M.components := by
    apply sup_le M.vertex_le_components
    apply sameCycle_le_of_apply
    intro x
    rcases hq x with hx | hx
    · rw [hx]
    · rw [hx]; exact M.edge_le_components SameCycle.rfl.apply_right
  have hvq : SameCycle.setoid (M.vertex*q) ≤ SameCycle.setoid M.vertex ⊔ SameCycle.setoid q :=
    sameCycle_mul_le le_sup_left le_sup_right
  have heq : SameCycle.setoid (M.vertex*q) = M.components := by
    apply setoid_eq_of_card_eq (hvq.trans hle)
    rw [cycles_eq_card_classes] at hb
    exact_mod_cast hb
  refine ⟨q,hq,le_antisymm hle ?_,hb⟩
  rw [← heq]
  exact hvq

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PairingTreeCotree.lean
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
lemma subpairing_components_le (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x) :
    SameCycle.setoid M.vertex ⊔ SameCycle.setoid q ≤ M.components := by
  apply sup_le M.vertex_le_components
  apply sameCycle_le_of_apply
  intro x
  rcases hq x with hx | hx
  · rw [hx]
  · rw [hx]; exact M.edge_le_components SameCycle.rfl.apply_right

/-- Actual tree--cotree decomposition of each component of a genus-zero
ribbon graph. Both permutations pair subsets of the original edge copies.
Their supports are complementary, neither collapses parallel edges, and
both spanning forests have exactly one boundary cycle per component. -/
theorem tree_cotree (hG : M.GenusZero) : ∃ q : Perm D,
    (∀ x, q x = x ∨ q x = M.edge x) ∧
    SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = M.components ∧
    cycles (M.vertex * q) = (Nat.card (Quotient M.components) : ℤ) ∧
    SameCycle.setoid M.face ⊔ SameCycle.setoid (q * M.edge) = M.components ∧
    cycles (M.face * (q * M.edge)) = (Nat.card (Quotient M.components) : ℤ) := by
  obtain ⟨q,hq,hspan,hboundary⟩ := M.spanning_forest
  let r := q * M.edge
  have hr := M.complement_subpairing q hq
  have hcomp : q * M.edge = M.edge * q := by
    ext x; exact M.subpairing_edge q hq x
  have hface : M.face = M.vertex * M.edge := by
    rw [vertex,mul_assoc,M.edge_sq,mul_one]
  have hdualboundary : M.face * r = M.vertex * q := by
    rw [hface]
    change (M.vertex * M.edge) * (q * M.edge) = M.vertex * q
    calc
      _ = M.vertex * (M.edge * q) * M.edge := by simp only [mul_assoc]
      _ = M.vertex * (q * M.edge) * M.edge := by rw [← hcomp]
      _ = (M.vertex * q) * (M.edge * M.edge) := by simp only [mul_assoc]
      _ = M.vertex * q := by rw [M.edge_sq,mul_one]
  have hqE := M.subpairing_euler q hq hG
  rw [hspan,hboundary] at hqE
  have hrE := M.dual.subpairing_euler r hr (M.dual_genusZero hG)
  rw [M.dual_vertex,hdualboundary,hboundary] at hrE
  have hsupp : q.support.card + r.support.card = Fintype.card D := by
    rw [show r.support = Finset.univ \ q.support from M.complement_support q hq,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have hle := Finset.card_le_card (Finset.subset_univ q.support)
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨l,_,hl,_⟩ := involution_pairs q (M.subpairing_sq q hq)
  obtain ⟨t,_,ht,_⟩ := involution_pairs r (M.subpairing_sq r hr)
  have hE := hG
  change cycles M.vertex + cycles M.face - (Fintype.card D : ℤ) / 2 = _ at hE
  have hcard : Nat.card (Quotient (SameCycle.setoid M.face ⊔ SameCycle.setoid r)) =
      Nat.card (Quotient M.components) := by omega
  have hle : SameCycle.setoid M.face ⊔ SameCycle.setoid r ≤ M.components := by
    have hh := M.dual.subpairing_components_le r hr
    simpa only [M.dual_vertex,M.dual_components] using hh
  refine ⟨q,hq,hspan,hboundary,setoid_eq_of_card_eq hle hcard,?_⟩
  change cycles (M.face * r) = _
  rw [hdualboundary,hboundary]

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SubpairingTree.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]

omit [DecidableEq D] [Fintype D] in
lemma card_quotient_top_one : Nat.card (Quotient (⊤ : Setoid D)) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · constructor
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound trivial
  · exact ⟨Quotient.mk _ (Classical.arbitrary D)⟩

namespace PictureMap
variable (M : PictureMap D)

/-- A literal one-boundary spanning subpairing of a connected genus-zero
map is a tree on the actual rotation vertices. This also rules out retained
loops and duplicate edges: the edge-count bound and connectivity force equality. -/
theorem subpairing_isTree (hG : M.GenusZero) (q : Perm D)
    (hsub : ∀ x, q x = x ∨ q x = M.edge x)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1) :
    (M.subpairingGraph q (M.subpairing_sq q hsub)).IsTree := by
  have hconn := M.subpairing_connected q (M.subpairing_sq q hsub) hspan
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs q (M.subpairing_sq q hsub)
  have hedge := M.subpairing_edge_card_le q (M.subpairing_sq q hsub) l hl
    (fun ab hab => (hpairs ab hab).2)
  have heuler := M.subpairing_euler q hsub hG
  rw [hspan,card_quotient_top_one,hboundary,cycles_eq_card_classes] at heuler
  change (Nat.card M.GraphVertex : ℤ) + 1 - (q.support.card : ℤ)/2 = 2 at heuler
  have hnZ : (q.support.card : ℤ) = 2*(l.length : ℤ) := by exact_mod_cast hn.symm
  have hdiv : (q.support.card : ℤ)/2 = (l.length : ℤ) := by
    rw [hnZ]
    omega
  rw [hdiv] at heuler
  have hv : Nat.card M.GraphVertex = l.length+1 := by
    have hh : (Nat.card M.GraphVertex : ℤ) = (l.length : ℤ)+1 := by linarith
    exact_mod_cast hh
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hconn,?_⟩
  have hlo := hconn.card_vert_le_card_edgeSet_add_one
  omega

/-- Complementary primal and dual TREE graphs, obtained from the real
side-pairing and exact genus-zero equation. No abstract drawing or tree
interface has been substituted for the rotation system. -/
theorem connected_tree_cotree (hG : M.GenusZero) (hconn : M.components = ⊤) :
    ∃ q : Perm D, ∃ hq : ∀ x, q x = x ∨ q x = M.edge x,
      (M.subpairingGraph q (M.subpairing_sq q hq)).IsTree ∧
      (M.dual.subpairingGraph (q*M.edge)
        (M.subpairing_sq (q*M.edge) (M.complement_subpairing q hq))).IsTree := by
  obtain ⟨q,hq,hspan,hb,hdspan,hdb⟩ := M.tree_cotree hG
  have hc : Nat.card (Quotient M.components) = 1 := by
    rw [hconn]; exact card_quotient_top_one
  rw [hc] at hb hdb
  norm_num at hb hdb
  refine ⟨q,hq,M.subpairing_isTree hG q hq (hspan.trans hconn) hb,?_⟩
  apply M.dual.subpairing_isTree (M.dual_genusZero hG) (q*M.edge)
    (M.complement_subpairing q hq)
  · simpa only [M.dual_vertex] using hdspan.trans hconn
  · simpa only [M.dual_vertex] using hdb

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/TreeSubpairingLift.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

/-- Every spanning tree of the actual underlying graph lifts to a genuine
one-boundary dart subpairing. Kruskal is applied ONLY to actual copies of
its own edges; connectedness then forces equality with the selected tree.
This permits a shortest-path tree, rather than an arbitrary-radius tree. -/
theorem lift_spanning_tree (T : SimpleGraph M.GraphVertex)
    (hle : T ≤ M.underlyingGraph) (hT : T.IsTree) :
    ∃ q : Perm D, ∃ hq : ∀ x, q x = x ∨ q x = M.edge x,
      SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ ∧
      cycles (M.vertex*q) = 1 ∧
      M.subpairingGraph q (M.subpairing_sq q hq) = T := by
  let p := M.graphPairing T
  have hp := M.graphPairing_sub T
  have hpg := M.graphPairing_graph T hle
  have hspan := M.subpairing_span_of_connected p (M.subpairing_sq p hp)
    (hpg ▸ hT.connected)
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs p (M.subpairing_sq p hp)
  let t := forestEdges (SameCycle.setoid M.vertex) l
  let q := swaps t
  have hmem : ∀ ab ∈ l, M.edge ab.1 = ab.2 := by
    intro ab hab
    rcases hp ab.1 with he | he
    · exact ((hpairs ab hab).1 (he.symm.trans (hpairs ab hab).2)).elim
    · exact he.symm.trans (hpairs ab hab).2
  have hq := M.swaps_subpairing t (fun ab hab => hmem ab ((forestEdges_sublist _ l).subset hab))
  have hjoin : joins (SameCycle.setoid M.vertex) l = ⊤ :=
    (joins_pairing M.vertex p l hl (fun ab hab => (hpairs ab hab).2)).trans hspan
  have hb : cycles (M.vertex*q) = 1 := by
    have hc := forestEdges_cycles M.vertex (SameCycle.setoid M.vertex) le_rfl l
    have hd := forestEdges_card (SameCycle.setoid M.vertex) l
    rw [hjoin,card_quotient_top_one,← cycles_eq_card_classes] at hd
    change cycles (M.vertex*q) = _ at hc
    omega
  have hqs : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ := by
    have hs : SameCycle.setoid (M.vertex*q) = ⊤ := by
      apply setoid_eq_of_card_eq le_top
      rw [cycles_eq_card_classes] at hb
      have hc : Nat.card (Quotient (SameCycle.setoid (M.vertex*q))) = 1 := by exact_mod_cast hb
      exact hc.trans card_quotient_top_one.symm
    exact top_unique (hs ▸ sameCycle_mul_le (p := M.vertex) (q := q) le_sup_left le_sup_right)
  let Q := M.subpairingGraph q (M.subpairing_sq q hq)
  have hQT : Q ≤ T := by
    rintro v w ⟨hne,x,rfl,rfl⟩
    have hx : q x ≠ x := fun he => hne (congrArg M.vertexClass he.symm)
    have hqx : q x = M.edge x := (hq x).resolve_left hx
    rw [hqx]
    have hex : ∃ ab ∈ t, x = ab.1 ∨ x = ab.2 := by
      by_contra hh
      push Not at hh
      exact hx (swaps_fix_of_outside t x hh)
    obtain ⟨ab,hab,ha | ha⟩ := hex
    all_goals
      have habl := (forestEdges_sublist _ l).subset hab
      have hpab := (hpairs ab habl).2
      have ht : T.Adj (M.vertexClass ab.1) (M.vertexClass ab.2) := by
        rw [show p ab.1 = if T.Adj (M.vertexClass ab.1) (M.vertexClass (M.edge ab.1))
          then M.edge ab.1 else ab.1 from rfl] at hpab
        split_ifs at hpab with hadj
        · rwa [hpab] at hadj
        · exact ((hpairs ab habl).1 hpab).elim
    · simpa only [ha,hmem ab habl] using ht
    · have haedge : M.edge ab.2 = ab.1 := by rw [← hmem ab habl,M.edge_edge]
      simpa only [ha,haedge] using ht.symm
  have hQc : Q.Connected := M.subpairing_connected q (M.subpairing_sq q hq) hqs
  have hmin := SimpleGraph.isTree_iff_minimal_connected.mp hT
  have hEQ : Q = T := le_antisymm hQT (hmin.2 hQc hQT)
  exact ⟨q,hq,hqs,hb,hEQ⟩

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BalancedGrouping.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Group blocks of size at most half into two groups of size at most two
thirds. The total may be less than n because removed vertices are absent. -/
theorem balanced_grouping (w : I → ℕ) (n : ℕ) (htotal : ∑ i, w i ≤ n)
    (hblock : ∀ i, 2*w i ≤ n) :
    ∃ A : Finset I, 3*(∑ i ∈ A, w i) ≤ 2*n ∧ 3*(∑ i ∈ Aᶜ, w i) ≤ 2*n := by
  classical
  by_cases hsmall : 3*(∑ i, w i) ≤ 2*n
  · exact ⟨∅,by simp,by simpa using hsmall⟩
  by_cases hlarge : ∃ i, n ≤ 3*w i
  · obtain ⟨i,hi⟩ := hlarge
    refine ⟨{i},?_,?_⟩
    · simp only [Finset.sum_singleton]
      have hh := hblock i
      omega
    · have hs := Finset.sum_add_sum_compl ({i} : Finset I) w
      simp only [Finset.sum_singleton] at hs
      omega
  push Not at hlarge
  let P := (Finset.univ : Finset I).powerset.filter (fun A => n ≤ 3*(∑ i ∈ A, w i))
  have hP : P.Nonempty := ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),by omega⟩⟩
  obtain ⟨A,hAP,hmin⟩ := Finset.exists_min_image P Finset.card hP
  have hAn := (Finset.mem_filter.mp hAP).2
  have hAne : A.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [he,Finset.sum_empty,mul_zero] at hAn
    omega
  obtain ⟨a,ha⟩ := hAne
  have hremove : 3*(∑ i ∈ A.erase a, w i) < n := by
    by_contra h
    have hm := hmin (A.erase a) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),by omega⟩)
    have hcard := Finset.card_erase_lt_of_mem ha
    omega
  have hs : w a + ∑ i ∈ A.erase a, w i = ∑ i ∈ A, w i := Finset.add_sum_erase A w ha
  have ha' := hlarge a
  have hcompl := Finset.sum_add_sum_compl A w
  exact ⟨A,by omega,by omega⟩

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

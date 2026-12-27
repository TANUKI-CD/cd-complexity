-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.PathInSet
import OAI.Geometry.HyperbolicGroups.BalancedGrouping
import OAI.Geometry.HyperbolicGroups.GraphSubstitution
import OAI.Geometry.HyperbolicGroups.WalkClasses
import OAI.Geometry.HyperbolicGroups.BoundaryEnumeration

-- OAI/Geometry/HyperbolicGroups/SubpairingCopies.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

abbrev RetainedContact := M.Contact (fun _ => True) (fun x => q x ≠ x)

def retainedContactEdge (a : M.RetainedContact q) : Sym2 M.GraphVertex :=
  s(M.vertexClass a.val, M.vertexClass (M.edge a.val))

include hq in
omit [DecidableEq D] [Fintype D] [Nonempty D] in
lemma retained_raw_edge (x : D) : q (M.edge x) ≠ M.edge x ↔ q x ≠ x := by
  rw [M.subpairing_edge q hq]
  exact not_congr M.edge.injective.eq_iff

include hq in
omit [Nonempty D] in
lemma retained_contact_card : q.support.card = 2 * Fintype.card (M.RetainedContact q) := by
  have hh := M.internal_card (fun _ => True) (fun x => q x ≠ x)
    (M.retained_raw_edge q hq)
  have he : q.support.card = Fintype.card {x : D // q x ≠ x} := by
    simpa only [mem_support] using (Fintype.card_coe q.support).symm
  rw [he]
  simpa only [← Nat.card_eq_fintype_card,InternalSide,and_true] using hh

include hq in
omit [DecidableEq D] [Nonempty D] in
lemma retained_contact_covers (x : D) (hx : q x ≠ x) :
    ∃ a : M.RetainedContact q, a.val = x ∨ a.val = M.edge x := by
  by_cases hn : M.number x < M.number (M.edge x)
  · exact ⟨⟨x,hx,trivial,trivial,hn⟩,Or.inl rfl⟩
  · refine ⟨⟨M.edge x,(M.retained_raw_edge q hq x).mpr hx,trivial,trivial,?_⟩,Or.inr rfl⟩
    rw [M.edge_edge]
    exact lt_of_le_of_ne (le_of_not_gt hn) (M.number_ne x).symm

omit [Nonempty D] in
lemma subpairing_edges_subset_retained :
    (M.subpairingGraph q (M.subpairing_sq q hq)).edgeFinset ⊆
      Finset.univ.image (M.retainedContactEdge q) := by
  intro e he
  induction e using Sym2.inductionOn with
  | hf v w =>
    have hadj : (M.subpairingGraph q (M.subpairing_sq q hq)).Adj v w := by simpa using he
    obtain ⟨hne,x,rfl,rfl⟩ := hadj
    have hx : q x ≠ x := fun hh => hne (congrArg M.vertexClass hh.symm)
    have hxe : q x = M.edge x := (hq x).resolve_left hx
    obtain ⟨a,ha | ha⟩ := M.retained_contact_covers q hq x hx
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by simp [retainedContactEdge,ha,hxe]⟩
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by
        simp only [retainedContactEdge,ha,M.edge_edge,hxe]
        exact Sym2.eq_swap⟩

/-- A one-boundary spanning subpairing has exactly one retained contact for
each edge of its underlying tree. Euler and connectivity rule out BOTH
loops and parallel copies, rather than silently forgetting them. -/
theorem tree_retained_contacts_bijective (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1) :
    Function.Injective (M.retainedContactEdge q) ∧
    (M.subpairingGraph q (M.subpairing_sq q hq)).edgeFinset =
      Finset.univ.image (M.retainedContactEdge q) := by
  classical
  have heuler := M.subpairing_euler q hq hG
  rw [hspan,card_quotient_top_one,hboundary,cycles_eq_card_classes] at heuler
  change (Nat.card M.GraphVertex : ℤ) + 1 - (q.support.card : ℤ)/2 = 2 at heuler
  have hc := M.retained_contact_card q hq
  have hcZ : (q.support.card : ℤ) = 2*(Fintype.card (M.RetainedContact q) : ℤ) := by
    exact_mod_cast hc
  rw [hcZ] at heuler
  have hv : Fintype.card M.GraphVertex = Fintype.card (M.RetainedContact q) + 1 := by
    rw [Nat.card_eq_fintype_card] at heuler
    omega
  have hconn := M.subpairing_connected q (M.subpairing_sq q hq) hspan
  have hlo := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] at hlo
  have hs := M.subpairing_edges_subset_retained q hq
  have hle := Finset.card_le_card hs
  have hi := Finset.card_image_le (s := Finset.univ) (f := M.retainedContactEdge q)
  rw [Finset.card_univ] at hi
  have heq : (M.subpairingGraph q (M.subpairing_sq q hq)).edgeFinset = Finset.univ.image (M.retainedContactEdge q) := by
    apply Finset.eq_of_subset_of_card_le hs
    omega
  refine ⟨?_,heq⟩
  have hic : (Finset.univ.image (M.retainedContactEdge q)).card =
      (Finset.univ : Finset (M.RetainedContact q)).card := by
    rw [Finset.card_univ]
    rw [← heq]
    omega
  have hinj := Finset.card_image_iff.mp hic
  exact fun a b hab => hinj (Finset.mem_univ a) (Finset.mem_univ b) hab

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SubpairingDarts.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)
variable (hG : M.GenusZero) (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
variable (hboundary : cycles (M.vertex*q) = 1)

omit [DecidableEq D] [Nonempty D] in
lemma retained_contact_edge_of_covers (x : D) (a : M.RetainedContact q)
    (ha : a.val = x ∨ a.val = M.edge x) :
    M.retainedContactEdge q a = s(M.vertexClass x,M.vertexClass (M.edge x)) := by
  rcases ha with ha | ha
  · simp only [retainedContactEdge,ha]
  · simp only [retainedContactEdge,ha,M.edge_edge]
    exact Sym2.eq_swap

include hq hG hspan hboundary in
lemma tree_retained_loopless (x : D) (hx : q x ≠ x) :
    M.vertexClass x ≠ M.vertexClass (M.edge x) := by
  obtain ⟨a,ha⟩ := M.retained_contact_covers q hq x hx
  have he := (M.tree_retained_contacts_bijective q hq hG hspan hboundary).2
  have hm : s(M.vertexClass x,M.vertexClass (M.edge x)) ∈
      (M.subpairingGraph q (M.subpairing_sq q hq)).edgeFinset := by
    rw [he]
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,M.retained_contact_edge_of_covers q x a ha⟩
  have hadj : (M.subpairingGraph q (M.subpairing_sq q hq)).Adj
      (M.vertexClass x) (M.vertexClass (M.edge x)) := by simpa using hm
  exact hadj.1

include hq hG hspan hboundary in
/-- Exact oriented dart-copy uniqueness in the primal spanning tree. It is
stronger than acyclicity of the simplified graph: parallel copies cannot
be discarded before using a boundary-conservation argument. -/
theorem tree_retained_dart_unique (x y : D) (hx : q x ≠ x) (hy : q y ≠ y)
    (hv : M.vertexClass x = M.vertexClass y)
    (hw : M.vertexClass (M.edge x) = M.vertexClass (M.edge y)) : x = y := by
  obtain ⟨a,ha⟩ := M.retained_contact_covers q hq x hx
  obtain ⟨b,hb⟩ := M.retained_contact_covers q hq y hy
  have hab : a = b := (M.tree_retained_contacts_bijective q hq hG hspan hboundary).1 (by
    rw [M.retained_contact_edge_of_covers q x a ha,
      M.retained_contact_edge_of_covers q y b hb,hv,hw])
  have habv := congrArg Subtype.val hab
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ha.symm.trans (habv.trans hb)
  · have he : x = M.edge y := ha.symm.trans (habv.trans hb)
    exact False.elim (M.tree_retained_loopless q hq hG hspan hboundary y hy
      (hv.symm.trans (congrArg M.vertexClass he)))
  · have he : M.edge x = y := ha.symm.trans (habv.trans hb)
    exact False.elim (M.tree_retained_loopless q hq hG hspan hboundary x hx
      (hv.trans (congrArg M.vertexClass he).symm))
  · exact M.edge.injective (ha.symm.trans (habv.trans hb))

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureBoundaryHull.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

/-- The topological separation mechanism behind the tree--cotree separator.
A face coloring can change across tree edges only inside the root-path hull
of its non-tree changes. Proof: literal vertex-rotation conservation gives
two distinct boundary Dart copies at every unprotected boundary vertex;
exact tree-copy uniqueness turns them into two distinct tree neighbors,
contradicting a furthest-vertex argument. -/
theorem face_color_boundary_in_hull (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1)
    (root : M.GraphVertex) (S : Set M.GraphVertex)
    (hS : RootClosed (M.subpairingGraph q (M.subpairing_sq q hq)) root S)
    {C : Type*} (color : D → C) (hface : ∀ x, color (M.face x) = color x)
    (hother : ∀ x, q x = x → color (M.edge x) ≠ color x → M.vertexClass x ∈ S) :
    ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S := by
  let G := M.subpairingGraph q (M.subpairing_sq q hq)
  have hT : G.IsTree := M.subpairing_isTree hG q hq hspan hboundary
  let B : M.GraphVertex → Prop := fun v => ∃ x, M.vertexClass x = v ∧ color (M.edge x) ≠ color x
  have hb : ∀ v, B v → v ∈ S := by
    apply tree_boundary_in_hull hT root S hS B
    intro v hv hvS
    obtain ⟨x,hxv,hxc⟩ := hv
    have hxq : q x ≠ x := fun he => hvS (hxv ▸ hother x he hxc)
    obtain ⟨y,hyx,hyv,hyc⟩ := M.boundary_dart_not_unique color hface x hxc
    have hyq : q y ≠ y := fun he => hvS ((hyv.trans hxv) ▸ hother y he hyc)
    have hxe : q x = M.edge x := (hq x).resolve_left hxq
    have hye : q y = M.edge y := (hq y).resolve_left hyq
    refine ⟨M.vertexClass (M.edge x),M.vertexClass (M.edge y),?_,?_,?_,?_,?_⟩
    · intro he
      exact hyx (M.tree_retained_dart_unique q hq hG hspan hboundary x y hxq hyq hyv.symm he).symm
    · refine ⟨?_,x,hxv,?_⟩
      · rw [← hxv]
        exact M.tree_retained_loopless q hq hG hspan hboundary x hxq
      · rw [hxe]
    · refine ⟨?_,y,hyv.trans hxv,?_⟩
      · rw [← hxv,← hyv]
        exact M.tree_retained_loopless q hq hG hspan hboundary y hyq
      · rw [hye]
    · refine ⟨M.edge x,rfl,?_⟩
      rw [M.edge_edge]
      exact hxc.symm
    · refine ⟨M.edge y,rfl,?_⟩
      rw [M.edge_edge]
      exact hyc.symm
  intro x hx
  exact hb _ ⟨x,rfl,hx⟩

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureCotreeColor.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

omit [DecidableEq D] [Fintype D] in
lemma vertexClass_vertex (x : D) : M.vertexClass (M.vertex x) = M.vertexClass x :=
  (M.vertexClass_eq_iff _ _).mpr SameCycle.rfl.apply_left

omit [DecidableEq D] [Fintype D] in
lemma dual_vertexClass_face (x : D) : M.dual.vertexClass (M.face x) = M.dual.vertexClass x := by
  apply (M.dual.vertexClass_eq_iff _ _).mpr
  rw [M.dual_vertex]
  exact SameCycle.rfl.apply_left

/-- The actual corners of a selected dual vertex (primal face). -/
def faceCorners (f : M.dual.GraphVertex) : Finset M.GraphVertex :=
  (Finset.univ.filter (fun x => M.dual.vertexClass x = f)).image M.vertexClass

omit [DecidableEq D] in
lemma corner_mem (f : M.dual.GraphVertex) (x : D) (hx : M.dual.vertexClass x = f) :
    M.vertexClass x ∈ M.faceCorners f :=
  Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩

omit [DecidableEq D] in
lemma corner_opposite_mem (f : M.dual.GraphVertex) (x : D)
    (hx : M.dual.vertexClass (M.edge x) = f) : M.vertexClass x ∈ M.faceCorners f := by
  have hh := M.corner_mem f (M.face (M.edge x)) ((M.dual_vertexClass_face _).trans hx)
  change M.vertexClass (M.vertex x) ∈ M.faceCorners f at hh
  rwa [M.vertexClass_vertex] at hh

variable (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

def cotreeGraph : SimpleGraph M.dual.GraphVertex :=
  M.dual.subpairingGraph (q*M.edge) (M.subpairing_sq (q*M.edge) (M.complement_subpairing q hq))

/-- Colors are ACTUAL components of the complementary dual graph after
isolating one specified face; the face itself receives its isolated color. -/
def cotreeColor (f : M.dual.GraphVertex) (x : D) :
    ((M.cotreeGraph q hq).deleteIncidenceSet f).ConnectedComponent :=
  ((M.cotreeGraph q hq).deleteIncidenceSet f).connectedComponentMk (M.dual.vertexClass x)

omit [DecidableEq D] [Fintype D] in
lemma cotreeColor_face (f : M.dual.GraphVertex) (x : D) :
    M.cotreeColor q hq f (M.face x) = M.cotreeColor q hq f x := by
  unfold cotreeColor
  rw [M.dual_vertexClass_face]

omit [DecidableEq D] [Fintype D] in
lemma cotreeColor_fixed_edge (f : M.dual.GraphVertex) (x : D)
    (hx : q x = x) (hf : M.dual.vertexClass x ≠ f)
    (he : M.dual.vertexClass (M.edge x) ≠ f) :
    M.cotreeColor q hq f (M.edge x) = M.cotreeColor q hq f x := by
  by_cases hc : M.dual.vertexClass x = M.dual.vertexClass (M.edge x)
  · exact congrArg (((M.cotreeGraph q hq).deleteIncidenceSet f).connectedComponentMk) hc.symm
  · apply SimpleGraph.ConnectedComponent.sound
    apply SimpleGraph.Adj.reachable
    apply SimpleGraph.deleteIncidenceSet_adj.mpr
    refine ⟨?_,he,hf⟩
    apply SimpleGraph.Adj.symm
    refine ⟨hc,x,rfl,?_⟩
    rw [mul_apply,M.subpairing_edge q hq,hx]

variable [Nonempty D]

/-- The rooted paths to the corners of a dual-tree vertex contain every
edge across which the associated deleted-dual-component color changes.
Unlike an abstract Jordan-curve assumption, this follows from the exact
rotation permutations, genus-zero Euler formula and tree copy counts. -/
theorem cotree_color_boundary_in_path_hull (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1) (root : M.GraphVertex)
    (f : M.dual.GraphVertex) :
    ∀ x, M.cotreeColor q hq f (M.edge x) ≠ M.cotreeColor q hq f x →
      M.vertexClass x ∈ treePathHull (M.subpairingGraph q (M.subpairing_sq q hq))
        (M.subpairing_isTree hG q hq hspan hboundary) root (M.faceCorners f) := by
  apply M.face_color_boundary_in_hull q hq hG hspan hboundary root _
    (treePathHull_rootClosed _ _ root _) (M.cotreeColor q hq f) (M.cotreeColor_face q hq f)
  intro x hx hc
  by_cases hf : M.dual.vertexClass x = f
  · exact subset_treePathHull _ _ _ _ (M.corner_mem f x hf)
  · by_cases he : M.dual.vertexClass (M.edge x) = f
    · exact subset_treePathHull _ _ _ _ (M.corner_opposite_mem f x he)
    · exact (hc (M.cotreeColor_fixed_edge q hq f x hx hf he)).elim

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureCotreeTree.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

include hq in
omit [DecidableEq D] [Fintype D] [Nonempty D] in
lemma complement_boundary_eq : M.face * (q*M.edge) = M.vertex*q := by
  have hcomm : q*M.edge = M.edge*q := by
    ext x; exact M.subpairing_edge q hq x
  have hface : M.face = M.vertex*M.edge := by
    rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rw [hface]
  calc
    _ = M.vertex * (M.edge*q) * M.edge := by simp only [mul_assoc]
    _ = M.vertex * (q*M.edge) * M.edge := by rw [← hcomm]
    _ = (M.vertex*q) * (M.edge*M.edge) := by simp only [mul_assoc]
    _ = M.vertex*q := by rw [M.edge_sq,mul_one]

/-- The complement of ANY literal spanning-tree subpairing is a dual tree,
not just the particular Kruskal forest supplied by tree_cotree. This is
needed when the primal tree is chosen for a radius bound. -/
theorem cotree_isTree (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1) : (M.cotreeGraph q hq).IsTree := by
  have hconn : M.components = ⊤ := top_unique (hspan ▸ M.subpairing_components_le q hq)
  let r := q*M.edge
  have hr := M.complement_subpairing q hq
  have hrb : cycles (M.face*r) = 1 := by
    rw [show M.face*r = M.vertex*q from M.complement_boundary_eq q hq,hboundary]
  have hqE := M.subpairing_euler q hq hG
  rw [hspan,card_quotient_top_one,hboundary] at hqE
  have hrE := M.dual.subpairing_euler r hr (M.dual_genusZero hG)
  rw [M.dual_vertex,hrb] at hrE
  have hE := hG
  change cycles M.vertex + cycles M.face - (Fintype.card D : ℤ)/2 =
    2*(Nat.card (Quotient M.components) : ℤ) at hE
  rw [hconn,card_quotient_top_one] at hE
  have hsupp : q.support.card + r.support.card = Fintype.card D := by
    rw [show r.support = Finset.univ \ q.support from M.complement_support q hq,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have hh := Finset.card_le_card (Finset.subset_univ q.support)
    rw [Finset.card_univ] at hh
    omega
  obtain ⟨l,_,hl,_⟩ := involution_pairs q (M.subpairing_sq q hq)
  obtain ⟨t,_,ht,_⟩ := involution_pairs r (M.subpairing_sq r hr)
  have hc : Nat.card (Quotient (SameCycle.setoid M.face ⊔ SameCycle.setoid r)) = 1 := by omega
  have hds : SameCycle.setoid M.face ⊔ SameCycle.setoid r = ⊤ :=
    setoid_eq_of_card_eq le_top (hc.trans card_quotient_top_one.symm)
  apply M.dual.subpairing_isTree (M.dual_genusZero hG) r hr
  · simpa only [M.dual_vertex] using hds
  · simpa only [M.dual_vertex] using hrb

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureOutsideColor.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

def vertexRepresentative (v : M.GraphVertex) : D := Quotient.out v
omit [DecidableEq D] [Fintype D] in
lemma vertexClass_representative (v : M.GraphVertex) :
    M.vertexClass (M.vertexRepresentative v) = v := Quotient.out_eq v

def vertexColor {C : Type*} (color : D → C) (v : M.GraphVertex) : C :=
  color (M.vertexRepresentative v)

omit [DecidableEq D]

/-- Outside a set containing every edge-color boundary, incident face
colors agree around the ENTIRE literal vertex rotation orbit. -/
lemma color_eq_on_vertex_outside {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (S : Set M.GraphVertex)
    (hboundary : ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S)
    (x y : D) (hv : M.vertexClass x = M.vertexClass y) (hx : M.vertexClass x ∉ S) :
    color x = color y := by
  classical
  let f : D → Option C := fun z => if M.vertexClass z ∈ S then none else some (color z)
  have hf : ∀ z, f (M.vertex z) = f z := by
    intro z
    simp only [f,M.vertexClass_vertex]
    by_cases hz : M.vertexClass z ∈ S
    · rw [ite_eq_left hz,ite_eq_left hz]
    · rw [ite_eq_right hz,ite_eq_right hz]
      congr 1
      have he : color (M.edge z) = color z := by
        by_contra hh
        exact hz (hboundary z hh)
      exact (hface (M.edge z)).trans he
  have he : f x = f y := (sameCycle_le_of_apply (s := Setoid.ker f)
    (fun z => (hf z).symm)) ((M.vertexClass_eq_iff _ _).mp hv)
  have hy : M.vertexClass y ∉ S := hv ▸ hx
  simp only [f,ite_eq_right hx,ite_eq_right hy,Option.some.injEq] at he
  exact he

lemma vertexColor_eq_dart_outside {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (S : Set M.GraphVertex)
    (hboundary : ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S)
    (x : D) (hx : M.vertexClass x ∉ S) :
    M.vertexColor color (M.vertexClass x) = color x := by
  apply M.color_eq_on_vertex_outside color hface S hboundary
  · exact M.vertexClass_representative _
  · rwa [M.vertexClass_representative]

lemma vertexColor_adj_outside {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (S : Set M.GraphVertex)
    (hboundary : ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S)
    {v w : M.GraphVertex} (hadj : M.underlyingGraph.Adj v w) (hv : v ∉ S) (hw : w ∉ S) :
    M.vertexColor color v = M.vertexColor color w := by
  obtain ⟨hne,x,rfl,rfl⟩ := hadj
  rw [M.vertexColor_eq_dart_outside color hface S hboundary _ hv,
    M.vertexColor_eq_dart_outside color hface S hboundary _ hw]
  by_contra he
  exact hv (hboundary x (fun hh => he hh.symm))

/-- A connected set of primal vertices off the rooted separator carries
one deleted-dual-component color. This closes the actual separation bridge
from rotation-system boundaries to the underlying graph. -/
theorem vertexColor_connected_outside {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (S : Set M.GraphVertex)
    (hboundary : ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S)
    (U : Set M.GraphVertex) (hU : ∀ v ∈ U, v ∉ S)
    (hconn : (M.underlyingGraph.induce U).Preconnected) :
    ∀ v ∈ U, ∀ w ∈ U, M.vertexColor color v = M.vertexColor color w := by
  have hpath : ∀ {a b : U}, (M.underlyingGraph.induce U).Walk a b →
      M.vertexColor color a.val = M.vertexColor color b.val := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons a b c h p ih =>
      exact (M.vertexColor_adj_outside color hface S hboundary h
        (hU a.val a.property) (hU b.val b.property)).trans ih
  intro v hv w hw
  obtain ⟨p⟩ := hconn ⟨v,hv⟩ ⟨w,hw⟩
  exact hpath p

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureFaceCorners.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [Fintype D]
variable (M : PictureMap D)

lemma faceCorners_card_le_fiber (f : M.dual.GraphVertex) :
    (M.faceCorners f).card ≤ Nat.card {x : D // M.dual.vertexClass x = f} := by
  have hh := Finset.card_image_le (f := M.vertexClass)
    (s := Finset.univ.filter (fun x => M.dual.vertexClass x = f))
  change (M.faceCorners f).card ≤ _ at hh
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact hh

/-- A bound on the literal side-degree of each face bounds the number of
its distinct corner vertices, even for faces touching the same vertex
repeatedly or traversing both sides of a loop. -/
theorem faceCorners_card_le (k : ℕ)
    (hdegree : ∀ x : D, Fintype.card {y : D // M.face.SameCycle x y} ≤ k)
    (f : M.dual.GraphVertex) : (M.faceCorners f).card ≤ k := by
  have hh := M.faceCorners_card_le_fiber f
  let x := M.dual.vertexRepresentative f
  have hx : M.dual.vertexClass x = f := M.dual.vertexClass_representative f
  have he : Nat.card {y : D // M.dual.vertexClass y = f} =
      Nat.card {y : D // M.face.SameCycle x y} := by
    rw [← hx,Nat.card_congr (M.dual.vertex_fiber_equiv x),M.dual_vertex]
  rw [he,Nat.card_eq_fintype_card] at hh
  exact hh.trans (hdegree x)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureRadiusSeparator.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

/-- Weighted bounded-radius planar separator for LITERAL genus-zero
rotation systems. If faces have at most k sides and a spanning tree has
radius R, at most k*(R+1) actual vertices separate every connected remainder
into mass at most one half. Loops and parallel edges are allowed in the
original map. No planar drawing/separator conclusion is assumed. -/
theorem bounded_radius_weighted_separator (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1)
    (k : ℕ) (hdegree : ∀ x : D, Fintype.card {y : D // M.face.SameCycle x y} ≤ k)
    (root : M.GraphVertex) (R : ℕ)
    (hR : ∀ v, (M.subpairingGraph q (M.subpairing_sq q hq)).dist root v ≤ R)
    (weight : M.GraphVertex → ℝ) (hw : ∀ v, 0 ≤ weight v) :
    ∃ S : Finset M.GraphVertex, S.card ≤ k*(R+1) ∧
      ∀ U : Finset M.GraphVertex, Disjoint U S →
        (M.underlyingGraph.induce (U : Set M.GraphVertex)).Preconnected →
        2 * ∑ v ∈ U, weight v ≤ ∑ v : M.GraphVertex, weight v := by
  classical
  let T := M.subpairingGraph q (M.subpairing_sq q hq)
  have hT : T.IsTree := M.subpairing_isTree hG q hq hspan hboundary
  let A : M.GraphVertex → M.dual.GraphVertex :=
    fun v => M.dual.vertexClass (M.vertexRepresentative v)
  let mass := pushMass A weight
  have hm : ∀ f, 0 ≤ mass f := pushMass_nonneg A weight hw
  obtain ⟨f,hf⟩ := weighted_tree_component_separator (M.cotreeGraph q hq)
    (M.cotree_isTree q hq hG hspan hboundary) mass hm
  let S := treePathHull T hT root (M.faceCorners f)
  have hS : S.card ≤ k*(R+1) := by
    calc
      S.card ≤ (M.faceCorners f).card * (R+1) :=
        treePathHull_card_le T hT root (M.faceCorners f) R (fun vertex _ => hR vertex)
      _ ≤ k*(R+1) := Nat.mul_le_mul_right (R+1)
        (M.faceCorners_card_le k (fun dart => by
          simpa only [← Nat.card_eq_fintype_card] using hdegree dart) f)
  refine ⟨S,hS,?_⟩
  intro U hUS hconn
  have hout : ∀ v ∈ U, v ∉ (S : Set M.GraphVertex) := by
    intro v hv hs
    exact Finset.disjoint_left.mp hUS hv hs
  have hbound : ∀ x, M.cotreeColor q hq f (M.edge x) ≠ M.cotreeColor q hq f x →
      M.vertexClass x ∈ (S : Set M.GraphVertex) :=
    M.cotree_color_boundary_in_path_hull q hq hG hspan hboundary root f
  have hcolor := M.vertexColor_connected_outside (M.cotreeColor q hq f)
    (M.cotreeColor_face q hq f) (S : Set M.GraphVertex) hbound
    (U : Set M.GraphVertex) hout hconn
  by_cases hU : U.Nonempty
  · obtain ⟨v,hv⟩ := hU
    let H := (M.cotreeGraph q hq).deleteIncidenceSet f
    let C := H.connectedComponentMk (A v)
    have hAf : A v ≠ f := by
      intro he
      have hcorner := M.corner_mem f (M.vertexRepresentative v) he
      rw [M.vertexClass_representative] at hcorner
      exact hout v hv (subset_treePathHull T hT root (M.faceCorners f) hcorner)
    have hC : C ≠ H.connectedComponentMk f := by
      intro he
      exact hAf ((deleteIncidence_center_component_iff (M.cotreeGraph q hq) f (A v)).mp he)
    have hUC : ∀ w ∈ U, A w ∈ C.supp.toFinset := by
      intro w hwU
      rw [Set.mem_toFinset]
      exact hcolor w hwU v hv
    calc
      2 * ∑ v ∈ U, weight v ≤ 2 * ∑ g ∈ C.supp.toFinset, mass g :=
        mul_le_mul_of_nonneg_left (mass_le_pushMass A weight hw U C.supp.toFinset hUC) (by norm_num)
      _ ≤ ∑ g : M.dual.GraphVertex, mass g := hf C hC
      _ = ∑ v : M.GraphVertex, weight v := pushMass_total A weight
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU]
    simp only [Finset.sum_empty,mul_zero]
    exact Finset.sum_nonneg (fun v _ => hw v)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureRootSeparator.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

/-- A dual centroid gives a separator consisting of the actual root paths
to one face. No radius hypothesis is imposed; a later annulus argument
counts only the portion between two selected BFS levels. -/
theorem root_path_weighted_separator (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1)
    (root : M.GraphVertex)
    (weight : M.GraphVertex → ℝ) (hw : ∀ v, 0 ≤ weight v) :
    ∃ f : M.dual.GraphVertex, ∀ U : Finset M.GraphVertex,
      Disjoint U (treePathHull _ (M.subpairing_isTree hG q hq hspan hboundary) root (M.faceCorners f)) →
      (M.underlyingGraph.induce (U : Set M.GraphVertex)).Preconnected →
      2 * ∑ v ∈ U, weight v ≤ ∑ v : M.GraphVertex, weight v := by
  classical
  let T := M.subpairingGraph q (M.subpairing_sq q hq)
  have hT : T.IsTree := M.subpairing_isTree hG q hq hspan hboundary
  let A : M.GraphVertex → M.dual.GraphVertex :=
    fun v => M.dual.vertexClass (M.vertexRepresentative v)
  let mass := pushMass A weight
  have hm : ∀ f, 0 ≤ mass f := pushMass_nonneg A weight hw
  obtain ⟨f,hf⟩ := weighted_tree_component_separator (M.cotreeGraph q hq)
    (M.cotree_isTree q hq hG hspan hboundary) mass hm
  let S := treePathHull T hT root (M.faceCorners f)
  refine ⟨f,?_⟩
  intro U hUS hconn
  have hout : ∀ v ∈ U, v ∉ (S : Set M.GraphVertex) := by
    intro v hv hs
    exact Finset.disjoint_left.mp hUS hv hs
  have hbound : ∀ x, M.cotreeColor q hq f (M.edge x) ≠ M.cotreeColor q hq f x →
      M.vertexClass x ∈ (S : Set M.GraphVertex) :=
    M.cotree_color_boundary_in_path_hull q hq hG hspan hboundary root f
  have hcolor := M.vertexColor_connected_outside (M.cotreeColor q hq f)
    (M.cotreeColor_face q hq f) (S : Set M.GraphVertex) hbound
    (U : Set M.GraphVertex) hout hconn
  by_cases hU : U.Nonempty
  · obtain ⟨v,hv⟩ := hU
    let H := (M.cotreeGraph q hq).deleteIncidenceSet f
    let C := H.connectedComponentMk (A v)
    have hAf : A v ≠ f := by
      intro he
      have hcorner := M.corner_mem f (M.vertexRepresentative v) he
      rw [M.vertexClass_representative] at hcorner
      exact hout v hv (subset_treePathHull T hT root (M.faceCorners f) hcorner)
    have hC : C ≠ H.connectedComponentMk f := by
      intro he
      exact hAf ((deleteIncidence_center_component_iff (M.cotreeGraph q hq) f (A v)).mp he)
    have hUC : ∀ w ∈ U, A w ∈ C.supp.toFinset := by
      intro w hwU
      rw [Set.mem_toFinset]
      exact hcolor w hwU v hv
    calc
      2 * ∑ v ∈ U, weight v ≤ 2 * ∑ g ∈ C.supp.toFinset, mass g :=
        mul_le_mul_of_nonneg_left (mass_le_pushMass A weight hw U C.supp.toFinset hUC) (by norm_num)
      _ ≤ ∑ g : M.dual.GraphVertex, mass g := hf C hC
      _ = ∑ v : M.GraphVertex, weight v := pushMass_total A weight
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU]
    simp only [Finset.sum_empty,mul_zero]
    exact Finset.sum_nonneg (fun v _ => hw v)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureBFSSeparator.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

/-- Radius-preserving literal dart-tree producer. The finite graph BFS
construction is lifted without forgetting actual parallel edge copies. -/
theorem bfs_subpairing (hc : M.underlyingGraph.Connected) (root : M.GraphVertex) :
    ∃ q : Perm D, ∃ hq : ∀ x, q x = x ∨ q x = M.edge x,
      SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ ∧
      cycles (M.vertex*q) = 1 ∧
      ∀ v, (M.subpairingGraph q (M.subpairing_sq q hq)).dist root v =
        M.underlyingGraph.dist root v := by
  obtain ⟨T,hle,hT,hdepth⟩ := exists_bfs_tree M.underlyingGraph hc root
  obtain ⟨q,hq,hspan,hb,he⟩ := M.lift_spanning_tree T hle hT
  exact ⟨q,hq,hspan,hb,fun v => by rw [he]; exact hdepth v⟩

/-- Bounded-radius weighted separator with NO provided tree or separator
assumption: the radius is that of the actual planar graph itself. -/
theorem separator_of_graph_radius (hG : M.GenusZero) (hc : M.underlyingGraph.Connected)
    (k : ℕ) (hdegree : ∀ x : D, Fintype.card {y : D // M.face.SameCycle x y} ≤ k)
    (root : M.GraphVertex) (R : ℕ) (hR : ∀ v, M.underlyingGraph.dist root v ≤ R)
    (weight : M.GraphVertex → ℝ) (hw : ∀ v, 0 ≤ weight v) :
    ∃ S : Finset M.GraphVertex, S.card ≤ k*(R+1) ∧
      ∀ U : Finset M.GraphVertex, Disjoint U S →
        (M.underlyingGraph.induce (U : Set M.GraphVertex)).Preconnected →
        2 * ∑ v ∈ U, weight v ≤ ∑ v : M.GraphVertex, weight v := by
  obtain ⟨q,hq,hspan,hb,hd⟩ := M.bfs_subpairing hc root
  exact M.bounded_radius_weighted_separator q hq hG hspan hb k hdegree root R
    (fun v => (hd v).trans_le (hR v)) weight hw

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureSqrtSeparator.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

/-- A sqrt-cardinality separator of EVERY specified vertex carrier in a
connected literal genus-zero map. Unlike the radius precursor, this has no
tree, diameter, radius, or separator assumption. -/
theorem sqrt_component_separator (hG : M.GenusZero) (hc : M.underlyingGraph.Connected)
    (k : ℕ) (hdegree : ∀ x : D, Fintype.card {y : D // M.face.SameCycle x y} ≤ k)
    (U : Finset M.GraphVertex) :
    ∃ S : Finset M.GraphVertex, S ⊆ U ∧ S.card ≤ (3*k+2)*Nat.sqrt U.card ∧
      ∀ W : Finset M.GraphVertex, W ⊆ U → Disjoint W S →
        (M.underlyingGraph.induce (W : Set M.GraphVertex)).Preconnected →
        2*W.card ≤ U.card := by
  classical
  let root : M.GraphVertex := M.vertexClass (Classical.choice inferInstance)
  obtain ⟨q,hq,hspan,hb,hd⟩ := M.bfs_subpairing hc root
  let T := M.subpairingGraph q (M.subpairing_sq q hq)
  have hT : T.IsTree := M.subpairing_isTree hG q hq hspan hb
  let weight : M.GraphVertex → ℝ := fun v => if v ∈ U then 1 else 0
  have hw : ∀ v, 0 ≤ weight v := by intro v; dsimp [weight]; split_ifs <;> norm_num
  obtain ⟨f,hf⟩ := M.root_path_weighted_separator q hq hG hspan hb root weight hw
  let B := treePathHull T hT root (M.faceCorners f)
  apply sqrt_separator_of_banded_hull M.underlyingGraph U B (M.underlyingGraph.dist root) k
    (graph_dist_int_adj M.underlyingGraph root)
  · intro L H
    have he : ∀ v, M.underlyingGraph.dist root v = T.dist root v := fun v => (hd v).symm
    simp only [he]
    exact (treePathHull_intBand_card_le T hT root (M.faceCorners f) L H).trans
      (Nat.mul_le_mul_right _ (M.faceCorners_card_le k (fun dart => by
        simpa only [← Nat.card_eq_fintype_card] using hdegree dart) f))
  · intro W hWU hWB hconn
    have hh := hf W hWB hconn
    have htotal : ∑ v : M.GraphVertex, weight v = (U.card : ℝ) := by
      simp [weight]
    have hpart : ∑ v ∈ W, weight v = (W.card : ℝ) := by
      calc
        _ = ∑ v ∈ W, (1 : ℝ) := Finset.sum_congr rfl (fun vertex hvertex => ite_eq_left (hWU hvertex))
        _ = _ := by simp
    rw [htotal,hpart] at hh
    exact_mod_cast hh

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PicturePlanarSeparator.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

/-- Literal genus-zero planar separator, independent of face degrees,
vertex degrees, all parallel copies, and the specified vertex carrier. -/
theorem planar_component_separator (hG : M.GenusZero) (hc : M.underlyingGraph.Connected)
    (U : Finset M.GraphVertex) :
    ∃ S : Finset M.GraphVertex, S ⊆ U ∧ S.card ≤ 11*Nat.sqrt U.card ∧
      ∀ W : Finset M.GraphVertex, W ⊆ U → Disjoint W S →
        (M.underlyingGraph.induce (W : Set M.GraphVertex)).Preconnected →
        2*W.card ≤ U.card := by
  have hs := M.triangulation.sqrt_component_separator (M.triangulation_genusZero hG)
    (M.triangulation_connected hc) 3 (fun x => (M.triangulation_face_degree x).le)
  exact component_separator_pullback M.underlyingGraph M.triangulation.underlyingGraph
    M.starOldHom M.starOldVertex_injective 11 (by simpa using hs) U

/-- A connected genus-zero rotation system has balanced separators. -/
theorem planar_balanced_separators (hG : M.GenusZero) (hc : M.underlyingGraph.Connected) :
    HasBalancedSeparators M.underlyingGraph 11 :=
  balanced_separators_of_component_separators M.underlyingGraph 11
    (M.planar_component_separator hG hc)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureComponentGraph.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion SimpleGraph
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D) (C : M.underlyingGraph.ConnectedComponent)

def componentDarts (x : D) : Prop := M.vertexClass x ∈ C.supp

omit [DecidableEq D] in
lemma componentDarts_face (x : D) : M.componentDarts C (M.face x) ↔ M.componentDarts C x := by
  have hh := ConnectedComponent.sound ((M.underlying_reachable_iff (M.face x) x).mpr
    (M.face_le_components SameCycle.rfl.apply_left))
  change M.underlyingGraph.connectedComponentMk (M.vertexClass (M.face x)) = C ↔
    M.underlyingGraph.connectedComponentMk (M.vertexClass x) = C
  rw [hh]

omit [DecidableEq D] in
lemma componentDarts_edge (x : D) : M.componentDarts C (M.edge x) ↔ M.componentDarts C x := by
  have hh := ConnectedComponent.sound ((M.underlying_reachable_iff (M.edge x) x).mpr
    (M.edge_le_components SameCycle.rfl.apply_left))
  change M.underlyingGraph.connectedComponentMk (M.vertexClass (M.edge x)) = C ↔
    M.underlyingGraph.connectedComponentMk (M.vertexClass x) = C
  rw [hh]

def componentPicture : PictureMap {x : D // M.componentDarts C x} :=
  M.restrict (M.componentDarts C) (M.componentDarts_face C) (M.componentDarts_edge C)

lemma componentPicture_genusZero (hG : M.GenusZero) : (M.componentPicture C).GenusZero :=
  M.restrict_genusZero _ hG _ _

omit [DecidableEq D] in
lemma componentPicture_cycle (x y : {x : D // M.componentDarts C x}) :
    (M.componentPicture C).vertex.SameCycle x y ↔ M.vertex.SameCycle x.val y.val := by
  unfold componentPicture
  rw [M.restrict_vertex]
  exact sameCycle_subtypePerm_iff _ _ x y

instance componentDarts_nonempty : Nonempty {x : D // M.componentDarts C x} := by
  obtain ⟨v,hv⟩ := C.connected_toSimpleGraph.nonempty
  obtain ⟨x,hx⟩ := Quotient.exists_rep v
  change M.vertexClass x = v at hx
  exact ⟨⟨x,by change M.vertexClass x ∈ C.supp; rw [hx]; exact hv⟩⟩

omit [DecidableEq D] in
lemma componentPicture_connected : (M.componentPicture C).underlyingGraph.Connected := by
  have : Nonempty (M.componentPicture C).GraphVertex :=
    ⟨(M.componentPicture C).vertexClass (Classical.choice (M.componentDarts_nonempty C))⟩
  apply Connected.mk
  intro v w
  induction v using Quotient.inductionOn with | _ x =>
    induction w using Quotient.inductionOn with | _ y =>
      apply ((M.componentPicture C).underlying_reachable_iff x y).mpr
      change (M.restrict (M.componentDarts C) _ _).components x y
      rw [M.restrict_components]
      exact (M.underlying_reachable_iff x.val y.val).mp
        (C.reachable_of_mem_supp x.property y.property)

/-- Original graph-component vertices are carried to the actual restricted
rotation system, using representatives only to define the quotient map. -/
def componentVertex (v : C.supp) : (M.componentPicture C).GraphVertex :=
  (M.componentPicture C).vertexClass ⟨M.vertexRepresentative v.val,by
    change M.vertexClass (M.vertexRepresentative v.val) ∈ C.supp
    rw [M.vertexClass_representative]
    exact v.property⟩

omit [DecidableEq D] in
lemma componentVertex_class (x : D) (hx : M.componentDarts C x) :
    M.componentVertex C ⟨M.vertexClass x,hx⟩ =
      (M.componentPicture C).vertexClass ⟨x,hx⟩ := by
  apply Quotient.sound
  apply (M.componentPicture_cycle C _ _).mpr
  exact Quotient.exact (M.vertexClass_representative (M.vertexClass x))

omit [DecidableEq D] in
lemma componentVertex_injective : Function.Injective (M.componentVertex C) := by
  intro v w h
  apply Subtype.ext
  have hh := (M.componentPicture_cycle C _ _).mp (Quotient.exact h)
  have he : M.vertexClass (M.vertexRepresentative v.val) =
      M.vertexClass (M.vertexRepresentative w.val) := Quotient.sound hh
  simpa only [M.vertexClass_representative] using he

def componentHom : C.toSimpleGraph →g (M.componentPicture C).underlyingGraph where
  toFun := M.componentVertex C
  map_rel' := by
    intro v w h
    obtain ⟨hne,x,hx,he⟩ := h
    have hxp : M.componentDarts C x := by change M.vertexClass x ∈ C.supp; rw [hx]; exact v.property
    have hep : M.componentDarts C (M.edge x) := by change M.vertexClass (M.edge x) ∈ C.supp; rw [he]; exact w.property
    have hxv : (⟨M.vertexClass x,hxp⟩ : C.supp) = v := Subtype.ext hx
    have hew : (⟨M.vertexClass (M.edge x),hep⟩ : C.supp) = w := Subtype.ext he
    refine ⟨fun hh => hne (congrArg Subtype.val (M.componentVertex_injective C hh)),⟨x,hxp⟩,?_,?_⟩
    · rw [← hxv,M.componentVertex_class]
    · rw [← hew,M.componentVertex_class]
      rfl

/-- Every graph component has the separator produced by its literal
restricted genus-zero map. In particular no embedding of an induced graph
is being assumed. -/
theorem graph_component_separator (hG : M.GenusZero) (U : Finset C.supp) :
    ∃ S : Finset C.supp, S ⊆ U ∧ S.card ≤ 11*Nat.sqrt U.card ∧
      ∀ W : Finset C.supp, W ⊆ U → Disjoint W S →
        (C.toSimpleGraph.induce (W : Set C.supp)).Preconnected → 2*W.card ≤ U.card := by
  exact component_separator_pullback C.toSimpleGraph (M.componentPicture C).underlyingGraph
    (M.componentHom C) (M.componentVertex_injective C) 11
    ((M.componentPicture C).planar_component_separator (M.componentPicture_genusZero C hG)
      (M.componentPicture_connected C)) U

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureFullSeparator.lean
section

namespace OAI

universe u

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

/-- Uniform planar separator for an arbitrary (possibly empty or
 disconnected) literal genus-zero rotation system and every vertex carrier.
 All genus, component, radius, triangulation and tree obligations are proved. -/
theorem genusZero_component_separator (hG : M.GenusZero) (U : Finset M.GraphVertex) :
    ∃ S : Finset M.GraphVertex, S ⊆ U ∧ S.card ≤ 11*Nat.sqrt U.card ∧
      ∀ W : Finset M.GraphVertex, W ⊆ U → Disjoint W S →
        (M.underlyingGraph.induce (W : Set M.GraphVertex)).Preconnected →
        2*W.card ≤ U.card :=
  component_separators_union M.underlyingGraph 11 (fun C => M.graph_component_separator C hG) U

/-- The actual Lipton--Tarjan-style input required by the manuscript's
recursive partition proof, proved from its finite genus-zero maps. -/
theorem genusZero_balanced_separators (hG : M.GenusZero) :
    HasBalancedSeparators M.underlyingGraph 11 :=
  balanced_separators_of_component_separators M.underlyingGraph 11
    (M.genusZero_component_separator hG)

end HyperbolicObstruction.PictureSwitch.PictureMap
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable

/-- The planar-multigraph partition producer. K is chosen
before EVERY finite dart type, genus-zero map and active carrier. The exact
multigraph cut cost is retained, including loops/parallel copies and an
arbitrary-degree protected exterior. -/
theorem uniform_genusZero_cut_partition (d : ℕ) (eta : ℝ) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ ∀ (D : Type u) [Fintype D] [DecidableEq D] (M : PictureMap D),
      M.GenusZero → ∀ U : Finset M.GraphVertex,
      (∀ v ∈ U, Nat.card {x : D // M.vertexClass x = v} ≤ d) →
      ∃ (I : Type) (_ : Fintype I) (part : M.GraphVertex → I),
        (∀ i, (U.filter (fun x => part x = i)).card ≤ K) ∧
        (Fintype.card (RelativeCutContact M (fun x => M.vertexClass x ∈ U)
          (part ∘ M.vertexClass)) : ℝ) ≤ eta * U.card := by
  obtain ⟨K,hK,hh⟩ := uniform_relative_cut_partition 11 d eta (by norm_num) heta
  exact ⟨K,hK,fun D _ _ M hM U hd => hh D M (M.genusZero_balanced_separators hM) U hd⟩

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PlanarFacePartition.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
universe u
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable

/-- Dual form of the proved genus-zero partition theorem, with literal
selected face classes and the original map's unordered edge-copy cuts. -/
theorem uniform_genusZero_face_partition (d : ℕ) (eta : ℝ) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ ∀ (D : Type u) [Fintype D] [DecidableEq D] (M : PictureMap D),
      M.GenusZero → ∀ U : Finset (Quotient (SameCycle.setoid M.face)),
      (∀ v ∈ U, Nat.card {x : D // Quotient.mk (SameCycle.setoid M.face) x = v} ≤ d) →
      ∃ (I : Type) (_ : Fintype I) (part : Quotient (SameCycle.setoid M.face) → I),
        (∀ i, (U.filter (fun x => part x = i)).card ≤ K) ∧
        (Fintype.card (RelativeCutContact M
          (fun x => Quotient.mk (SameCycle.setoid M.face) x ∈ U)
          (part ∘ Quotient.mk (SameCycle.setoid M.face))) : ℝ) ≤ eta * U.card := by
  obtain ⟨K,hK,hh⟩ := uniform_genusZero_cut_partition d eta heta
  refine ⟨K,hK,?_⟩
  intro D _ _ M hG
  let Q (v : Perm D) : Prop :=
    ∀ U : Finset (Quotient (SameCycle.setoid v)),
      (∀ f ∈ U, Nat.card {x : D // Quotient.mk (SameCycle.setoid v) x = f} ≤ d) →
      ∃ (I : Type) (_ : Fintype I) (part : Quotient (SameCycle.setoid v) → I),
        (∀ i, (U.filter (fun x => part x = i)).card ≤ K) ∧
        (Nat.card {x : D // Quotient.mk (SameCycle.setoid v) x ∈ U ∧
            Quotient.mk (SameCycle.setoid v) (M.edge x) ∈ U ∧
            part (Quotient.mk (SameCycle.setoid v) x) ≠
              part (Quotient.mk (SameCycle.setoid v) (M.edge x)) ∧
            M.number x < M.number (M.edge x)} : ℝ) ≤ eta * U.card
  have h := hh D M.dual (M.dual_genusZero hG)
  simp only [← Nat.card_eq_fintype_card] at h
  have hQ : Q M.dual.vertex := by
    simpa only [Q,PictureMap.GraphVertex,PictureMap.vertexClass,RelativeCutContact,
      Function.comp_apply,PictureMap.dual_edge,PictureMap.number] using h
  rw [M.dual_vertex] at hQ
  simpa only [Q,RelativeCutContact,Function.comp_apply,← Nat.card_eq_fintype_card] using hQ

end HyperbolicObstruction.PictureSwitch
end

end OAI

end

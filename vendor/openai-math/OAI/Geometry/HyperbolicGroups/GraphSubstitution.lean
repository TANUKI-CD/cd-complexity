-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.BoundaryRotation
import OAI.Geometry.HyperbolicGroups.GraphGroupWalk

-- OAI/Geometry/HyperbolicGroups/ConnectedLevels.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V C : Type*}

lemma preconnected_color_constant (G : SimpleGraph V) (U : Set V)
    (hc : (G.induce U).Preconnected) (color : V → C)
    (hcolor : ∀ v ∈ U, ∀ w ∈ U, G.Adj v w → color v = color w) :
    ∀ v ∈ U, ∀ w ∈ U, color v = color w := by
  have hp : ∀ {v w : U}, (G.induce U).Walk v w → color v.val = color w.val := by
    intro v w p
    induction p with
    | nil => rfl
    | @cons v w u h p ih => exact (hcolor _ v.property _ w.property h).trans ih
  intro v hv w hw
  obtain ⟨p⟩ := hc ⟨v,hv⟩ ⟨w,hw⟩
  exact hp p

/-- A connected set avoiding an integer level cannot pass from below to
above it when adjacent depths differ by at most one. Isolated/empty
induced graphs are covered by Preconnected, with no global connectedness
or positivity assumption. -/
theorem connected_avoids_level (G : SimpleGraph V) (depth : V → ℤ)
    (hd : ∀ v w, G.Adj v w → depth v ≤ depth w+1 ∧ depth w ≤ depth v+1)
    (U : Set V) (hc : (G.induce U).Preconnected) (z : ℤ)
    (hz : ∀ v ∈ U, depth v ≠ z) :
    ∀ v ∈ U, ∀ w ∈ U, (depth v < z ↔ depth w < z) := by
  have hh := preconnected_color_constant G U hc (fun v => depth v < z) (by
    intro v hv w hw hadj
    apply propext
    have hvz := hz v hv
    have hwz := hz w hw
    have hdist := hd v w hadj
    omega)
  intro v hv w hw
  exact Iff.of_eq (hh v hv w hw)

lemma graph_dist_int_adj (G : SimpleGraph V) (r : V) :
    ∀ v w, G.Adj v w → (G.dist r v : ℤ) ≤ (G.dist r w : ℤ)+1 ∧
      (G.dist r w : ℤ) ≤ (G.dist r v : ℤ)+1 := by
  intro v w h
  have hh := h.diff_dist_adj (u := r)
  omega

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SeparatorComponents.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At most one original connected component can occupy more than half of
a specified carrier. Thus a uniform separator theorem for the actual
connected components extends with the SAME constant to disconnected graphs. -/
theorem component_separators_union (G : SimpleGraph V) (c : ℕ)
    (hcomp : ∀ C : G.ConnectedComponent, ∀ U : Finset C.supp,
      ∃ S : Finset C.supp, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
        ∀ W : Finset C.supp, W ⊆ U → Disjoint W S →
          (C.toSimpleGraph.induce (W : Set C.supp)).Preconnected → 2*W.card ≤ U.card)
    (U : Finset V) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card := by
  classical
  have hcolor (W : Finset V) (hc : (G.induce (W : Set V)).Preconnected) :
      ∀ v ∈ W, ∀ w ∈ W, G.connectedComponentMk v = G.connectedComponentMk w :=
    preconnected_color_constant G (W : Set V) hc G.connectedComponentMk
      (fun _ _ _ _ hadj => ConnectedComponent.sound hadj.reachable)
  by_cases hbig : ∃ C : G.ConnectedComponent, U.card < 2*(U.filter (fun v => G.connectedComponentMk v = C)).card
  · obtain ⟨C,hbig⟩ := hbig
    let UC : Finset C.supp := Finset.univ.filter (fun v => v.val ∈ U)
    have hUCimage : UC.image Subtype.val = U.filter (fun v => G.connectedComponentMk v = C) := by
      ext v
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,UC]
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨hw,w.property⟩
      · intro hv
        exact ⟨⟨v,hv.2⟩,hv.1,rfl⟩
    have hUCcard : UC.card = (U.filter (fun v => G.connectedComponentMk v = C)).card := by
      rw [← hUCimage,Finset.card_image_of_injective _ Subtype.val_injective]
    have hUCle : UC.card ≤ U.card := hUCcard.trans_le (Finset.card_filter_le _ _)
    obtain ⟨SC,hSCU,hSCcard,hSCsep⟩ := hcomp C UC
    let S := SC.image Subtype.val
    have hSU : S ⊆ U := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp (hSCU hw)).2
    refine ⟨S,hSU,?_,?_⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hSCcard.trans (Nat.mul_le_mul_left c (Nat.sqrt_le_sqrt hUCle))
    · intro W hWU hWS hc
      by_cases hmeet : ∃ v ∈ W, G.connectedComponentMk v = C
      · obtain ⟨v,hv,hvC⟩ := hmeet
        have hall : ∀ w ∈ W, w ∈ C.supp := by
          intro w hw
          exact (hcolor W hc w hw v hv).trans hvC
        let WC : Finset C.supp := Finset.univ.filter (fun w => w.val ∈ W)
        have hWCimage : WC.image Subtype.val = W := by
          ext w
          simp only [Finset.mem_image,WC,Finset.mem_filter,Finset.mem_univ,true_and]
          constructor
          · rintro ⟨z,hz,rfl⟩; exact hz
          · intro hw; exact ⟨⟨w,hall w hw⟩,hw,rfl⟩
        have hWCcard : WC.card = W.card := by
          rw [← hWCimage,Finset.card_image_of_injective _ Subtype.val_injective]
        have hWCU : WC ⊆ UC := by
          intro w hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hWU (Finset.mem_filter.mp hw).2⟩
        have hWCdisj : Disjoint WC SC := by
          apply Finset.disjoint_left.mpr
          intro w hw hwS
          exact Finset.disjoint_left.mp hWS (Finset.mem_filter.mp hw).2
            (Finset.mem_image.mpr ⟨w,hwS,rfl⟩)
        have hWCconn : (C.toSimpleGraph.induce (WC : Set C.supp)).Preconnected := by
          let g : G.induce (W : Set V) →g C.toSimpleGraph.induce (WC : Set C.supp) := {
            toFun := fun w => ⟨⟨w.val,hall w.val w.property⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.property⟩⟩
            map_rel' := fun h => h }
          apply hc.map g
          intro w
          exact ⟨⟨w.val.val,(Finset.mem_filter.mp w.property).2⟩,Subtype.ext (Subtype.ext rfl)⟩
        have hh := hSCsep WC hWCU hWCdisj hWCconn
        rw [hWCcard] at hh
        exact hh.trans hUCle
      · have hdisj : Disjoint W (U.filter (fun v => G.connectedComponentMk v = C)) := by
          apply Finset.disjoint_left.mpr
          intro v hv hvC
          exact hmeet ⟨v,hv,(Finset.mem_filter.mp hvC).2⟩
        have hsub : W ∪ U.filter (fun v => G.connectedComponentMk v = C) ⊆ U :=
          Finset.union_subset hWU (Finset.filter_subset _ _)
        have hh := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hh
        omega
  · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
    intro W hWU _ hc
    by_cases he : W.Nonempty
    · obtain ⟨v,hv⟩ := he
      have hsub : W ⊆ U.filter (fun w => G.connectedComponentMk w = G.connectedComponentMk v) := by
        intro w hw
        exact Finset.mem_filter.mpr ⟨hWU hw,hcolor W hc w hw v hv⟩
      have hh := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
      have hn := not_lt.mp (fun h => hbig ⟨G.connectedComponentMk v,h⟩)
      exact hh.trans hn
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/GraphSeparatorTransfer.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V W : Type*} [DecidableEq W]

lemma preconnected_image (G : SimpleGraph V) (H : SimpleGraph W) (f : G →g H)
    (U : Finset V) (hc : (G.induce (U : Set V)).Preconnected) :
    (H.induce (U.image f : Set W)).Preconnected := by
  let g : G.induce (U : Set V) →g H.induce (U.image f : Set W) := {
    toFun := fun v => ⟨f v,Finset.mem_image.mpr ⟨v,v.property,rfl⟩⟩
    map_rel' := fun h => f.map_adj h }
  apply hc.map g
  intro w
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp w.property
  exact ⟨⟨v,hv⟩,Subtype.ext he⟩

/-- Stability of the actual component-separator conclusion under an
injective graph homomorphism; separator vertices outside the given carrier
are not charged. -/
theorem component_separator_pullback (G : SimpleGraph V) (H : SimpleGraph W)
    (f : G →g H) (hinj : Function.Injective f) (c : ℕ)
    (hH : ∀ U : Finset W, ∃ S : Finset W, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ A : Finset W, A ⊆ U → Disjoint A S →
        (H.induce (A : Set W)).Preconnected → 2*A.card ≤ U.card)
    (U : Finset V) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ A : Finset V, A ⊆ U → Disjoint A S →
        (G.induce (A : Set V)).Preconnected → 2*A.card ≤ U.card := by
  classical
  obtain ⟨S,hSU,hSc,hsep⟩ := hH (U.image f)
  let S' := U.filter (fun v => f v ∈ S)
  have he : S'.image f = S := by
    apply Finset.Subset.antisymm
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hv).2
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hSU hw)
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hw⟩,rfl⟩
  have hcS : S'.card = S.card := (Finset.card_image_of_injective S' hinj).symm.trans (congrArg Finset.card he)
  have hcU := Finset.card_image_of_injective U hinj
  refine ⟨S',Finset.filter_subset _ _,?_,?_⟩
  · rw [hcS]
    simpa only [hcU] using hSc
  · intro A hAU hAS hconn
    have hh := hsep (A.image f) (Finset.image_mono f hAU) (by
      apply Finset.disjoint_left.mpr
      intro w hw hwS
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.disjoint_left.mp hAS hv (Finset.mem_filter.mpr ⟨hAU hv,hwS⟩))
      (preconnected_image G H f A hconn)
    simpa only [Finset.card_image_of_injective _ hinj] using hh

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/TreeCentroid.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open Finset
variable {V : Type*} [Fintype V]

/-- The side of an oriented tree edge towards its second endpoint. -/
def treeBranch (G : SimpleGraph V) (v w : V) : Finset V :=
  Finset.univ.filter (fun x => G.dist x w < G.dist x v)

/-- A finite weighted tree has a centroid: each branch at the selected vertex
has at most half the total weight. This is a genuine weighted-tree theorem,
not a planar-separator assumption. -/
theorem weighted_tree_centroid (G : SimpleGraph V) (hG : G.IsTree) (weight : V → ℝ) :
    ∃ v : V, ∀ w : V, G.Adj v w →
      2 * ∑ x ∈ treeBranch G v w, weight x ≤ ∑ x : V, weight x := by
  let potential : V → ℝ := fun v => ∑ x : V, weight x * G.dist x v
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨v, _, hmin⟩ := Finset.exists_min_image Finset.univ potential Finset.univ_nonempty
  refine ⟨v,?_⟩
  intro w hadj
  have hid : potential w + 2 * ∑ x ∈ treeBranch G v w, weight x =
      potential v + ∑ x : V, weight x := by
    unfold potential treeBranch
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases hG.dist_eq_dist_add_one_of_adj x hadj with h | h
    · have hx : G.dist x w < G.dist x v := by omega
      rw [ite_eq_left hx,h,Nat.cast_add,Nat.cast_one]
      ring
    · have hx : ¬G.dist x w < G.dist x v := by omega
      rw [ite_eq_right hx,h,Nat.cast_add,Nat.cast_one]
      ring
  have hle := hmin w (Finset.mem_univ w)
  linarith

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/TreeCentroidCut.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open Finset SimpleGraph
variable {V : Type*}

lemma tree_path_length_eq_dist {G : SimpleGraph V} (hG : G.IsTree) {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) : p.length = G.dist x y := by
  obtain ⟨q,hq,hql⟩ := hG.connected.exists_path_of_dist x y
  have heq := hG.isAcyclic.subsingleton_path x y |>.elim ⟨p,hp⟩ ⟨q,hq⟩
  have hwalk : p = q := congrArg Subtype.val heq
  rwa [hwalk]

variable [Fintype V] [DecidableEq V]

lemma treeBranch_of_avoiding_walk {G : SimpleGraph V} (hG : G.IsTree) {v w x : V}
    (hadj : G.Adj v w) (p : G.Walk x w) (havoid : v ∉ p.support) :
    x ∈ treeBranch G v w := by
  let q := p.bypass
  have hq : q.IsPath := p.bypass_isPath
  have hv : v ∉ q.support := fun h => havoid (p.support_bypass_subset_support h)
  obtain ⟨r,hr,hrl⟩ := hG.connected.exists_path_of_dist x v
  have hw : w ∈ r.support :=
    hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hr hq hadj hv
  have hid := hG.isAcyclic.path_concat hq hr hadj.symm hw
  have hql := tree_path_length_eq_dist hG q hq
  rw [hid,Walk.length_concat,hql] at hrl
  simp only [treeBranch,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

/-- The weighted centroid really separates the tree: every connected set
remaining after removing it has at most half the total weight. All weights
are on actual vertices and no combinatorial separation is hypothesized. -/
theorem weighted_tree_vertex_separator (G : SimpleGraph V) (hG : G.IsTree)
    (weight : V → ℝ) (hw : ∀ x, 0 ≤ weight x) :
    ∃ v : V, ∀ S : Finset V, v ∉ S → (G.induce (S : Set V)).Preconnected →
      2 * ∑ x ∈ S, weight x ≤ ∑ x : V, weight x := by
  obtain ⟨v,hv⟩ := weighted_tree_centroid G hG weight
  refine ⟨v,?_⟩
  intro S hvS hconn
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    obtain ⟨p,hp,_⟩ := hG.connected.exists_path_of_dist v x
    cases p with
    | nil => exact (hvS hx).elim
    | @cons v w x hadj q =>
      have havoid : v ∉ q.support := by
        have hnodup := hp.support_nodup
        exact (List.nodup_cons.mp (by simpa only [Walk.support_cons] using hnodup)).1
      have hsub : S ⊆ treeBranch G v w := by
        intro y hy
        obtain ⟨r⟩ := hconn ⟨y,hy⟩ ⟨x,hx⟩
        let r' := r.map (SimpleGraph.Embedding.induce (S : Set V)).toHom
        have hr' : v ∉ r'.support := by
          intro h
          rw [Walk.support_map] at h
          obtain ⟨z,_,hz⟩ := List.mem_map.mp h
          exact hvS (hz ▸ z.property)
        apply treeBranch_of_avoiding_walk hG hadj (r'.append q.reverse)
        intro h
        have hh := (Walk.mem_support_append_iff r' q.reverse).mp h
        rcases hh with hh | hh
        · exact hr' hh
        · exact havoid (by simpa using hh)
      exact le_trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x)) (by norm_num)) (hv w hadj)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.sum_empty,mul_zero]
    exact Finset.sum_nonneg (fun x _ => hw x)

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/TreeHull.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*} [DecidableEq V]

lemma tree_closer_neighbor_mem_path {G : SimpleGraph V} (hG : G.IsTree)
    {r v w : V} (p : G.Walk r v) (hp : p.IsPath) (hadj : G.Adj v w)
    (hd : G.dist r w < G.dist r v) : w ∈ p.support := by
  by_contra hw
  obtain ⟨q,hq,hql⟩ := hG.connected.exists_path_of_dist r w
  have hv := hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp hadj.symm hw
  have heq := hG.isAcyclic.path_concat hp hq hadj hv
  have hpl := tree_path_length_eq_dist hG p hp
  rw [heq,Walk.length_concat,hpl] at hql
  omega

lemma tree_closer_neighbor_unique {G : SimpleGraph V} (hG : G.IsTree)
    {r v a b : V} (ha : G.Adj v a) (hb : G.Adj v b)
    (hda : G.dist r a < G.dist r v) (hdb : G.dist r b < G.dist r v) : a = b := by
  obtain ⟨p,hp,_⟩ := hG.connected.exists_path_of_dist r v
  exact (hG.isAcyclic.eq_penultimate_of_adj_end hp ha
    (tree_closer_neighbor_mem_path hG p hp ha hda)).trans
      (hG.isAcyclic.eq_penultimate_of_adj_end hp hb
        (tree_closer_neighbor_mem_path hG p hp hb hdb)).symm

/-- Root closure is the exact property satisfied by a union of root paths.
It says every predecessor of a protected vertex is protected. -/
def RootClosed (G : SimpleGraph V) (root : V) (S : Set V) : Prop :=
  ∀ v ∈ S, ∀ w, G.Adj v w → G.dist root w < G.dist root v → w ∈ S

variable [Fintype V]

/-- Any finite boundary supported on a tree must lie in a root-closed hull
of its possible ends. The hypothesis outside the hull asks for two DISTINCT
boundary neighbors; the proof uses a furthest unprotected boundary vertex.
This is a tree theorem, not a planar separator assumed by an interface. -/
theorem tree_boundary_in_hull {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) (S : Set V) (hS : RootClosed G root S) (B : V → Prop)
    (hB : ∀ v, B v → v ∉ S → ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ B a ∧ B b) :
    ∀ v, B v → v ∈ S := by
  classical
  by_contra h
  push Not at h
  obtain ⟨v,hv,hvS⟩ := h
  let U := Finset.univ.filter (fun x => B x ∧ x ∉ S)
  have hU : U.Nonempty := ⟨v,by simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨hv,hvS⟩⟩
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image U (G.dist root) hU
  have hxB : B x ∧ x ∉ S := by simpa only [U,Finset.mem_filter,Finset.mem_univ,true_and] using hx
  obtain ⟨a,b,hab,ha,hb,haB,hbB⟩ := hB x hxB.1 hxB.2
  have hdown : ∀ y, G.Adj x y → B y → G.dist root y < G.dist root x := by
    intro y hxy hyB
    rcases hG.dist_eq_dist_add_one_of_adj root hxy with hd | hd
    · omega
    · have hyS : y ∉ S := by
        intro hy
        exact hxB.2 (hS y hy x hxy.symm (by omega))
      have hyU : y ∈ U := by
        simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨hyB,hyS⟩
      have hm := hmax y hyU
      omega
  exact hab (tree_closer_neighbor_unique hG ha hb (hdown a ha haB) (hdown b hb hbB))

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/TreePathHull.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*}

/-- The unique actual tree path; uniqueness is proved, not assumed by a
surrogate tree structure. The distance-minimizing library witness fixes it. -/
def rootedTreePath (G : SimpleGraph V) (hG : G.IsTree) (r a : V) : G.Walk r a :=
  (hG.connected.exists_path_of_dist r a).choose

lemma rootedTreePath_isPath (G : SimpleGraph V) (hG : G.IsTree) (r a : V) :
    (rootedTreePath G hG r a).IsPath :=
  (hG.connected.exists_path_of_dist r a).choose_spec.1

lemma rootedTreePath_length (G : SimpleGraph V) (hG : G.IsTree) (r a : V) :
    (rootedTreePath G hG r a).length = G.dist r a :=
  (hG.connected.exists_path_of_dist r a).choose_spec.2

variable [DecidableEq V]

/-- Union of the root paths to a finite collection of terminals. -/
def treePathHull (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V) : Finset V :=
  A.biUnion (fun a => (rootedTreePath G hG r a).support.toFinset)

lemma mem_treePathHull {G : SimpleGraph V} {hG : G.IsTree} {r v : V} {A : Finset V} :
    v ∈ treePathHull G hG r A ↔ ∃ a ∈ A, v ∈ (rootedTreePath G hG r a).support := by
  simp only [treePathHull,Finset.mem_biUnion,List.mem_toFinset]

lemma subset_treePathHull (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V) :
    A ⊆ treePathHull G hG r A := by
  intro a ha
  exact mem_treePathHull.mpr ⟨a,ha,(rootedTreePath G hG r a).end_mem_support⟩

lemma treePathHull_rootClosed (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V) :
    RootClosed G r (treePathHull G hG r A : Set V) := by
  intro v hv w hvw hd
  obtain ⟨a,ha,hva⟩ := mem_treePathHull.mp hv
  let p := rootedTreePath G hG r a
  have hp : p.IsPath := rootedTreePath_isPath G hG r a
  have hw : w ∈ (p.takeUntil v hva).support :=
    tree_closer_neighbor_mem_path hG (p.takeUntil v hva) (hp.takeUntil hva) hvw hd
  exact mem_treePathHull.mpr ⟨a,ha,p.support_takeUntil_subset_support hva hw⟩

/-- The bounded-radius part of the planar-separator size estimate. A face
with at most three distinct corners contributes at most 3*(radius+1)
vertices to its rooted path hull. No bound on the number of other vertices
or on the tree's valence is imposed. -/
theorem treePathHull_card_le (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V)
    (R : ℕ) (hR : ∀ a ∈ A, G.dist r a ≤ R) :
    (treePathHull G hG r A).card ≤ A.card * (R+1) := by
  calc
    (treePathHull G hG r A).card ≤ ∑ a ∈ A, (rootedTreePath G hG r a).support.toFinset.card :=
      Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, (R+1) := by
      apply Finset.sum_le_sum
      intro a ha
      have hh := (rootedTreePath G hG r a).support.toFinset_card_le
      rw [Walk.length_support,rootedTreePath_length] at hh
      exact hh.trans (Nat.add_le_add_right (hR a ha) 1)
    _ = A.card * (R+1) := by simp

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/TreePathIntDepth.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*} [DecidableEq V]

lemma rootedTreePath_depth_injOn (G : SimpleGraph V) (hG : G.IsTree) (r a : V) :
    Set.InjOn (fun v => G.dist r v) ((rootedTreePath G hG r a).support.toFinset : Set V) := by
  intro v hv w hw he
  have hv' := List.mem_toFinset.mp hv
  have hw' := List.mem_toFinset.mp hw
  have hvget := (rootedTreePath G hG r a).getVert_length_takeUntil hv'
  have hwget := (rootedTreePath G hG r a).getVert_length_takeUntil hw'
  rw [tree_path_length_eq_dist hG _ ((rootedTreePath_isPath G hG r a).takeUntil hv')] at hvget
  rw [tree_path_length_eq_dist hG _ ((rootedTreePath_isPath G hG r a).takeUntil hw')] at hwget
  exact hvget.symm.trans ((congrArg (rootedTreePath G hG r a).getVert he).trans hwget)

lemma tree_path_intBand_card_le (G : SimpleGraph V) (hG : G.IsTree) (r a : V) (L H : ℤ) :
    ((rootedTreePath G hG r a).support.toFinset.filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)).card ≤ (H-L+1).toNat := by
  classical
  calc
    _ ≤ (Finset.Icc L H).card := by
      apply Finset.card_le_card_of_injOn (fun v => (G.dist r v : ℤ))
      · intro v hv
        exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hv).2
      · intro v hv w hw he
        apply rootedTreePath_depth_injOn G hG r a
          (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1
        change (G.dist r v : ℤ) = (G.dist r w : ℤ) at he
        exact_mod_cast he
    _ = (H-L+1).toNat := by rw [Int.card_Icc]; congr 1; omega

/-- Integer-level version including empty negative BFS levels. -/
theorem treePathHull_intBand_card_le (G : SimpleGraph V) (hG : G.IsTree)
    (r : V) (A : Finset V) (L H : ℤ) :
    ((treePathHull G hG r A).filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)).card ≤ A.card*(H-L+1).toNat := by
  classical
  have he : (treePathHull G hG r A).filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H) =
      A.biUnion (fun a => (rootedTreePath G hG r a).support.toFinset.filter
        (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)) := by
    ext v
    simp only [Finset.mem_filter,mem_treePathHull,Finset.mem_biUnion,List.mem_toFinset]
    aesop
  rw [he]
  calc
    _ ≤ ∑ a ∈ A, ((rootedTreePath G hG r a).support.toFinset.filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, (H-L+1).toNat :=
      Finset.sum_le_sum (fun a _ => tree_path_intBand_card_le G hG r a L H)
    _ = A.card*(H-L+1).toNat := by simp

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/TreeCentroidComponents.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
open SimpleGraph
variable {V : Type*}

lemma deleteIncidence_reachable_center_iff (G : SimpleGraph V) (v w : V) :
    (G.deleteIncidenceSet v).Reachable v w ↔ v = w := by
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => rfl
    | cons h p => exact ((deleteIncidenceSet_adj.mp h).2.1 rfl).elim
  · rintro rfl; exact .rfl

lemma deleteIncidence_center_component_iff (G : SimpleGraph V) (v w : V) :
    (G.deleteIncidenceSet v).connectedComponentMk w =
      (G.deleteIncidenceSet v).connectedComponentMk v ↔ w = v := by
  constructor
  · intro h
    exact ((deleteIncidence_reachable_center_iff G v w).mp
      (ConnectedComponent.exact h.symm)).symm
  · rintro rfl; rfl

variable [Fintype V] [DecidableEq V]

/-- Actual components after deleting a weighted tree centroid carry at most
half the total mass. The isolated centroid component is explicitly excluded. -/
theorem weighted_tree_component_separator (G : SimpleGraph V) (hG : G.IsTree)
    (weight : V → ℝ) (hw : ∀ x, 0 ≤ weight x) :
    ∃ v : V, ∀ C : (G.deleteIncidenceSet v).ConnectedComponent,
      C ≠ (G.deleteIncidenceSet v).connectedComponentMk v →
      2 * ∑ x ∈ C.supp.toFinset, weight x ≤ ∑ x : V, weight x := by
  classical
  obtain ⟨v,hv⟩ := weighted_tree_vertex_separator G hG weight hw
  refine ⟨v,?_⟩
  intro C hC
  have hnot : v ∉ C.supp := fun h => hC h.symm
  apply hv C.supp.toFinset
  · simpa only [Set.mem_toFinset] using hnot
  · have hc := C.connected_toSimpleGraph.preconnected
    change ((G.deleteIncidenceSet v).induce C.supp).Preconnected at hc
    rw [G.induce_deleteIncidenceSet_of_notMem hnot] at hc
    have he : (C.supp.toFinset : Set V) = C.supp := Set.coe_toFinset C.supp
    rw [he]
    exact hc

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BFSLevels.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {V : Type*}

/-- A median BFS level, with both strict exterior sides at most half.
This applies to any specified vertex subset, not just the full graph. -/
theorem median_level (U : Finset V) (depth : V → ℕ) :
    ∃ m : ℕ, 2*(U.filter (fun v => depth v < m)).card ≤ U.card ∧
      2*(U.filter (fun v => m < depth v)).card ≤ U.card := by
  have hex : ∃ m : ℕ, U.card ≤ 2*(U.filter (fun v => depth v ≤ m)).card := by
    refine ⟨U.sup depth,?_⟩
    have he : U.filter (fun v => depth v ≤ U.sup depth) = U :=
      Finset.filter_eq_self.mpr (fun v hv => Finset.le_sup hv)
    rw [he]; omega
  let m := Nat.find hex
  have hm : U.card ≤ 2*(U.filter (fun v => depth v ≤ m)).card := Nat.find_spec hex
  refine ⟨m,?_,?_⟩
  · by_cases hz : m = 0
    · simp [hz]
    · have hmin := Nat.find_min hex (show m-1 < m by omega)
      have he : U.filter (fun v => depth v ≤ m-1) = U.filter (fun v => depth v < m) := by
        ext v
        simp only [Finset.mem_filter]
        have hmpos : 0 < m := Nat.pos_of_ne_zero hz
        rw [Nat.le_sub_one_iff_lt hmpos]
      rw [he] at hmin
      omega
  · have hh := U.card_filter_add_card_filter_not (fun v => depth v ≤ m)
    simp only [not_le] at hh
    omega

lemma sparse_level_in_interval (U : Finset V) (depth : V → ℤ) (l h : ℤ) (hlh : l ≤ h) :
    ∃ t ∈ Finset.Icc l h, (Finset.Icc l h).card * (U.filter (fun v => depth v = t)).card ≤ U.card := by
  classical
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image (Finset.Icc l h)
    (fun t => (U.filter (fun v => depth v = t)).card) ⟨l,Finset.mem_Icc.mpr ⟨le_rfl,hlh⟩⟩
  refine ⟨t,ht,?_⟩
  calc
    _ = ∑ s ∈ Finset.Icc l h, (U.filter (fun v => depth v = t)).card := by simp
    _ ≤ ∑ s ∈ Finset.Icc l h, (U.filter (fun v => depth v = s)).card :=
      Finset.sum_le_sum (fun s hs => hmin s hs)
    _ = (U.filter (fun v => depth v ∈ Finset.Icc l h)).card :=
      Finset.sum_card_fiberwise_eq_card_filter U _ depth
    _ ≤ U.card := Finset.card_filter_le _ _

/-- Two sparse integer levels bracketing an arbitrary median. Negative
levels are permitted (their fibers are empty for graph distances), avoiding
an endpoint exception at the root. -/
theorem two_sparse_levels (U : Finset V) (depth : V → ℤ) (m : ℤ) (a : ℕ) :
    ∃ L H : ℤ, L ≤ m ∧ m ≤ H ∧ H-L ≤ 2*a ∧
      (a+1)*(U.filter (fun v => depth v = L)).card ≤ U.card ∧
      (a+1)*(U.filter (fun v => depth v = H)).card ≤ U.card := by
  have ha : (0 : ℤ) ≤ a := by positivity
  obtain ⟨L,hL,hLc⟩ := sparse_level_in_interval U depth (m-a) m (by omega)
  obtain ⟨H,hH,hHc⟩ := sparse_level_in_interval U depth m (m+a) (by omega)
  have hcardL : (Finset.Icc (m-(a : ℤ)) m).card = a+1 := by rw [Int.card_Icc]; omega
  have hcardH : (Finset.Icc m (m+(a : ℤ))).card = a+1 := by rw [Int.card_Icc]; omega
  rw [hcardL] at hLc
  rw [hcardH] at hHc
  have hLd := Finset.mem_Icc.mp hL
  have hHd := Finset.mem_Icc.mp hH
  exact ⟨L,H,hLd.2,hHd.1,by omega,hLc,hHc⟩

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/AnnularSeparator.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V]

/-- Truncate a root-path separator between two sparse BFS levels.  No
contraction, new embedding, or connectedness of the specified set is needed. -/
theorem annular_separator (G : SimpleGraph V) (U B : Finset V) (depth : V → ℤ)
    (hd : ∀ v w, G.Adj v w → depth v ≤ depth w+1 ∧ depth w ≤ depth v+1)
    (m L H : ℤ) (hLm : L ≤ m) (hmH : m ≤ H)
    (hbelow : 2*(U.filter (fun v => depth v < m)).card ≤ U.card)
    (habove : 2*(U.filter (fun v => m < depth v)).card ≤ U.card)
    (hB : ∀ W : Finset V, W ⊆ U → Disjoint W B →
      (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    ∃ S : Finset V, S ⊆ U ∧
      S.card ≤ (U.filter (fun v => depth v = L)).card +
        (U.filter (fun v => depth v = H)).card +
        (B.filter (fun v => L ≤ depth v ∧ depth v ≤ H)).card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card := by
  classical
  let A := U.filter (fun v => depth v = L)
  let C := U.filter (fun v => depth v = H)
  let I := B.filter (fun v => L ≤ depth v ∧ depth v ≤ H)
  let S := (A ∪ C) ∪ (U ∩ I)
  have hSU : S ⊆ U := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact (Finset.mem_filter.mp hv).1
      · exact (Finset.mem_filter.mp hv).1
    · exact (Finset.mem_inter.mp hv).1
  refine ⟨S,hSU,?_,?_⟩
  · calc
      S.card ≤ (A ∪ C).card + (U ∩ I).card := Finset.card_union_le _ _
      _ ≤ A.card+C.card+I.card := Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_le_card Finset.inter_subset_right)
  · intro W hWU hWS hc
    have hWL : ∀ v ∈ (W : Set V), depth v ≠ L := by
      intro v hv he
      apply Finset.disjoint_left.mp hWS hv
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hWU hv,he⟩))
    have hWH : ∀ v ∈ (W : Set V), depth v ≠ H := by
      intro v hv he
      apply Finset.disjoint_left.mp hWS hv
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hWU hv,he⟩))
    have hcl := connected_avoids_level G depth hd (W : Set V) hc L hWL
    have hch := connected_avoids_level G depth hd (W : Set V) hc H hWH
    by_cases he : W.Nonempty
    · obtain ⟨v,hv⟩ := he
      by_cases hvl : depth v < L
      · have hsub : W ⊆ U.filter (fun w => depth w < m) := by
          intro w hw
          have hwl := (hcl v hv w hw).mp hvl
          exact Finset.mem_filter.mpr ⟨hWU hw,lt_of_lt_of_le hwl hLm⟩
        exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hbelow
      · by_cases hvh : H < depth v
        · have hsub : W ⊆ U.filter (fun w => m < depth w) := by
            intro w hw
            have hwne := hWH w hw
            have hiff := hch v hv w hw
            exact Finset.mem_filter.mpr ⟨hWU hw,by omega⟩
          exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans habove
        · apply hB W hWU _ hc
          apply Finset.disjoint_left.mpr
          intro w hw hwB
          have hwL := hWL w hw
          have hwH := hWH w hw
          have hvL := hWL v hv
          have hvH := hWH v hv
          have hliff := hcl v hv w hw
          have hhiff := hch v hv w hw
          have hband : L ≤ depth w ∧ depth w ≤ H := by omega
          apply Finset.disjoint_left.mp hWS hw
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hWU hw,
            Finset.mem_filter.mpr ⟨hwB,hband⟩⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp

/-- Uniform sqrt-cardinality bound from one balanced root-path hull; the
hull may be arbitrarily large, provided each integer depth strip has k
vertices per level. -/
theorem sqrt_separator_of_banded_hull (G : SimpleGraph V) (U B : Finset V)
    (depth : V → ℕ) (k : ℕ)
    (hd : ∀ v w, G.Adj v w → (depth v : ℤ) ≤ (depth w : ℤ)+1 ∧
      (depth w : ℤ) ≤ (depth v : ℤ)+1)
    (hband : ∀ L H : ℤ, (B.filter (fun v => L ≤ (depth v : ℤ) ∧ (depth v : ℤ) ≤ H)).card ≤
      k*(H-L+1).toNat)
    (hB : ∀ W : Finset V, W ⊆ U → Disjoint W B →
      (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ (3*k+2)*Nat.sqrt U.card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card := by
  classical
  by_cases hU : U = ∅
  · subst U
    refine ⟨∅,Finset.Subset.refl _,by simp,?_⟩
    intro W hW _ _
    have : W = ∅ := Finset.subset_empty.mp hW
    simp [this]
  let a := Nat.sqrt U.card
  obtain ⟨m,hml,hmh⟩ := median_level U depth
  obtain ⟨L,H,hLm,hmH,hwidth,hLc,hHc⟩ := two_sparse_levels U (fun v => (depth v : ℤ)) m a
  have hml' : 2*(U.filter (fun v => (depth v : ℤ) < (m : ℤ))).card ≤ U.card := by
    simpa only [Nat.cast_lt] using hml
  have hmh' : 2*(U.filter (fun v => (m : ℤ) < (depth v : ℤ))).card ≤ U.card := by
    simpa only [Nat.cast_lt] using hmh
  obtain ⟨S,hSU,hSc,hsep⟩ := annular_separator G U B (fun v => (depth v : ℤ)) hd m L H hLm hmH hml' hmh' hB
  refine ⟨S,hSU,?_,hsep⟩
  have hroot : U.card < (a+1)*(a+1) := Nat.lt_succ_sqrt U.card
  have hLsmall : (U.filter (fun v => (depth v : ℤ) = L)).card ≤ a := by nlinarith
  have hHsmall : (U.filter (fun v => (depth v : ℤ) = H)).card ≤ a := by nlinarith
  have ha : 1 ≤ a := Nat.sqrt_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU))
  have hwidth' : (H-L+1).toNat ≤ 2*a+1 := by omega
  have hh := (hband L H).trans (Nat.mul_le_mul_left k hwidth')
  nlinarith

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BFSTree.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*}

lemma exists_distance_parent (G : SimpleGraph V) (hG : G.Connected)
    (root v : V) (hv : v ≠ root) :
    ∃ w, G.Adj v w ∧ G.dist root w + 1 = G.dist root v := by
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact (hv rfl).elim
  | @cons v w root h p =>
    refine ⟨w,h,?_⟩
    have hh := dist_le p
    have hd := h.diff_dist_adj (u := root)
    rw [G.dist_comm (u := w) (v := root)] at hh
    rw [G.dist_comm (u := v) (v := root)] at hp
    simp only [Walk.length_cons] at hp
    omega

variable [Fintype V]

/-- A literal shortest-path spanning tree of a finite connected graph.
Root distances are preserved exactly, not merely bounded by the number of
vertices. This is the radius-control input for the planar separator. -/
theorem exists_bfs_tree (G : SimpleGraph V) (hG : G.Connected) (root : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, T.dist root v = G.dist root v := by
  classical
  have : Nonempty V := ⟨root⟩
  let parent : V → V := fun v => if h : v = root then root else
    (exists_distance_parent G hG root v h).choose
  have hp : ∀ v, v ≠ root → G.Adj v (parent v) ∧
      G.dist root (parent v)+1 = G.dist root v := by
    intro v hv
    dsimp only [parent]
    rw [dite_eq_right hv]
    exact (exists_distance_parent G hG root v hv).choose_spec
  let T : SimpleGraph V := {
    Adj := fun v w => (v ≠ root ∧ parent v = w) ∨ (w ≠ root ∧ parent w = v)
    symm := ⟨by intro v w h; exact h.elim Or.inr Or.inl⟩
    loopless := ⟨by
      intro v h
      rcases h with ⟨hv,he⟩ | ⟨hv,he⟩ <;>
        exact (hp v hv).1.ne he.symm⟩ }
  have hle : T ≤ G := by
    intro v w h
    rcases h with ⟨hv,rfl⟩ | ⟨hw,rfl⟩
    · exact (hp v hv).1
    · exact (hp w hw).1.symm
  have hpaths : ∀ v, ∃ p : T.Walk v root, p.length = G.dist root v := by
    intro v
    generalize hn : G.dist root v = n
    induction n using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hv : v = root
      · subst v
        exact ⟨.nil,by simpa only [Walk.length_nil,SimpleGraph.dist_self] using hn⟩
      · have hd := (hp v hv).2
        obtain ⟨p,hp'⟩ := ih (G.dist root (parent v)) (by omega) (parent v) rfl
        exact ⟨p.cons (Or.inl ⟨hv,rfl⟩),by simp only [Walk.length_cons,hp']; omega⟩
  have hconn : T.Connected := by
    apply Connected.mk
    intro v w
    exact (show T.Reachable v root from ⟨(hpaths v).choose⟩).trans
      (show T.Reachable w root from ⟨(hpaths w).choose⟩).symm
  have hcard : Nat.card T.edgeSet + 1 ≤ Nat.card V := by
    let E := (Finset.univ.erase root).image (fun v => s(v,parent v))
    have hsub : T.edgeFinset ⊆ E := by
      intro e he
      induction e using Sym2.inductionOn with
      | hf v w =>
        have hadj : T.Adj v w := by simpa using he
        rcases hadj with ⟨hv,rfl⟩ | ⟨hw,rfl⟩
        · exact Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩,rfl⟩
        · exact Finset.mem_image.mpr ⟨w,Finset.mem_erase.mpr ⟨hw,Finset.mem_univ _⟩,Sym2.eq_swap⟩
    have hh := (Finset.card_le_card hsub).trans (Finset.card_image_le (s := Finset.univ.erase root)
      (f := fun v => s(v,parent v)))
    have he : (Finset.univ.erase root).card + 1 = Fintype.card V := by
      have hh : 0 < Fintype.card V := Fintype.card_pos
      simp only [Finset.card_erase_of_mem (Finset.mem_univ root),Finset.card_univ]
      omega
    rw [edgeFinset_card] at hh
    simp only [Nat.card_eq_fintype_card]
    omega
  have hT : T.IsTree := by
    apply isTree_iff_connected_and_card.mpr
    exact ⟨hconn,Nat.le_antisymm hcard hconn.card_vert_le_card_edgeSet_add_one⟩
  refine ⟨T,hle,hT,?_⟩
  intro v
  apply le_antisymm
  · obtain ⟨p,hp'⟩ := hpaths v
    simpa only [T.dist_comm (u := v) (v := root),hp'] using dist_le p
  · exact (hconn root v).dist_anti hle

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/FiniteMassTransfer.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {A B : Type*} [Fintype A]

/-- Push a nonnegative mass along an actual finite map. -/
def pushMass (f : A → B) (weight : A → ℝ) (b : B) : ℝ :=
  ∑ a : A, if f a = b then weight a else 0

lemma pushMass_nonneg (f : A → B) (weight : A → ℝ) (hw : ∀ a, 0 ≤ weight a) :
    ∀ b, 0 ≤ pushMass f weight b := by
  classical
  intro b
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact hw a
  · exact le_rfl

lemma pushMass_total [Fintype B] (f : A → B) (weight : A → ℝ) :
    ∑ b : B, pushMass f weight b = ∑ a : A, weight a := by
  classical
  unfold pushMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [eq_comm]

lemma pushMass_sum (f : A → B) (weight : A → ℝ) (C : Finset B) :
    ∑ b ∈ C, pushMass f weight b =
      ∑ a ∈ Finset.univ.filter (fun a => f a ∈ C), weight a := by
  classical
  unfold pushMass
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp [eq_comm]

/-- If the image of a set lies in one dual component, its primal mass is
bounded by that component's pushed-forward mass, with no injectivity of
the assignment assumed or needed. -/
theorem mass_le_pushMass (f : A → B) (weight : A → ℝ) (hw : ∀ a, 0 ≤ weight a)
    (U : Finset A) (C : Finset B) (hUC : ∀ a ∈ U, f a ∈ C) :
    ∑ a ∈ U, weight a ≤ ∑ b ∈ C, pushMass f weight b := by
  classical
  rw [pushMass_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUC a ha⟩
  · exact fun a _ _ => hw a

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/GraphWordFilling.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.GraphWordFilling
open SimpleGraph WordPictures
variable {V A : Type*} {G : SimpleGraph V}

def word (r : G.Dart → A × Bool) {u v : V} (p : G.Walk u v) : Word A := p.darts.map r
@[simp] lemma word_nil (r : G.Dart → A × Bool) (v : V) : word r (.nil : G.Walk v v) = [] := rfl
@[simp] lemma word_cons (r : G.Dart → A × Bool) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    word r (.cons h p) = r ⟨(u,v),h⟩ :: word r p := rfl
@[simp] lemma word_append (r : G.Dart → A × Bool) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : word r (p.append q) = word r p ++ word r q := by
  simp [word]
@[simp] lemma word_length (r : G.Dart → A × Bool) {u v : V} (p : G.Walk u v) :
    (word r p).length = p.length := by simp [word]

lemma short_filling (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) (R : Set (Word A))
    {u v : V} (h : G.Adj u v) (p : G.Walk v u) (hp : p.length + 1 < 3) :
    Homotopy R (word r (.cons h p)) [] 0 := by
  apply Homotopy.free
  have hv : ∀ e : G.Dart, FreeGroup.mk [r e.symm] = (FreeGroup.mk [r e])⁻¹ := by
    intro e
    rw [hr]
    rfl
  have hh := GraphGroupWalk.short_loop_eval (fun e => FreeGroup.mk [r e]) hv h p hp
  have he {a b : V} (q : G.Walk a b) :
      FreeGroup.mk (word r q) = GraphGroupWalk.eval (fun e => FreeGroup.mk [r e]) q := by
    induction q with
    | nil => rfl
    | cons h q ih =>
      change FreeGroup.mk ([r ⟨_,h⟩] ++ word r q) = _
      rw [← FreeGroup.mul_mk,ih]
      rfl
  exact (he _).trans hh

/-- Quantitative noncommutative loop erasure. Each deleted elementary cycle
costs one, and each backtrack costs zero. The residual path pays for its own
length; no relator injection or distinct-letter assumption is needed. -/
theorem path_filling (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) (R : Set (Word A))
    (hR : ∀ (u : V) (p : G.Walk u u), p.IsCycle → word r p ∈ R)
    {u v : V} (p : G.Walk u v) :
    ∃ (q : G.Walk u v) (a : ℕ), q.IsPath ∧
      Homotopy R (word r p) (word r q) a ∧ a + q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨.nil,0,Walk.IsPath.nil,WordPictures.Homotopy.refl _,by simp⟩
  | @cons u v w h p ih =>
    obtain ⟨q,a,hq,he,ha⟩ := ih
    have he' : Homotopy R (word r (.cons h p)) (word r (.cons h q)) a := by
      simpa only [List.nil_append,List.append_nil,List.singleton_append,word_cons] using
        he.contextual [r ⟨(u,v),h⟩] []
    by_cases hu : u ∈ q.support
    · let s := q.takeUntil u hu
      let t := q.dropUntil u hu
      have hst : s.append t = q := q.take_spec hu
      have hs : s.IsPath := hq.takeUntil hu
      have ht : t.IsPath := hq.dropUntil hu
      have hlen : s.length + t.length = q.length := by rw [← Walk.length_append,hst]
      obtain ⟨k,hk,hklen⟩ : ∃ k, Homotopy R (word r (.cons h s)) [] k ∧ k ≤ s.length + 1 := by
        by_cases hl : 3 ≤ s.length + 1
        · have hc : (Walk.cons h s).IsCycle :=
            Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hs,hl⟩
          refine ⟨1,?_,by omega⟩
          simpa only [List.nil_append,List.append_nil] using
            (Homotopy.move (Move.face [] [] _ (hR _ _ hc)))
        · exact ⟨0,short_filling r hr R h s (by omega),by omega⟩
      have hkt : Homotopy R (word r (.cons h q)) (word r t) k := by
        have hh := hk.contextual [] (word r t)
        simpa only [List.nil_append,← word_append,Walk.cons_append,hst] using hh
      refine ⟨t,a+k,ht,he'.trans hkt,?_⟩
      simp only [Walk.length_cons]
      omega
    · refine ⟨.cons h q,a,hq.cons hu,he',?_⟩
      simp only [Walk.length_cons]
      omega

/-- A closed graph walk of length L
has a disk derivation over its simple cycles using at most L relator disks. -/
theorem closed_filling (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) (R : Set (Word A))
    (hR : ∀ (u : V) (p : G.Walk u u), p.IsCycle → word r p ∈ R)
    {u : V} (p : G.Walk u u) :
    ∃ a ≤ p.length, Homotopy R (word r p) [] a := by
  obtain ⟨q,a,hq,hh,ha⟩ := path_filling r hr R hR p
  have hn := Walk.isPath_iff_nil.mp hq
  cases hn
  exact ⟨a,by simpa using ha,hh⟩

end HyperbolicObstruction.GraphWordFilling
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/GraphSubstitution.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.GraphWordFilling
open SimpleGraph
variable {V W A : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

lemma word_reverse (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) {u v : V} (p : G.Walk u v) :
    word r p.reverse = FreeGroup.invRev (word r p) := by
  simp only [word,Walk.darts_reverse,List.map_reverse,List.map_map,FreeGroup.invRev]
  congr 1
  apply List.map_congr_left
  intro e he
  exact hr e

/-- Replace each oriented edge by a prescribed genuine edge-path. Endpoints
are enforced in the type, thereby preserving closedness exactly. -/
def expand (f : V → W) (r : ∀ {u v}, G.Adj u v → H.Walk (f u) (f v)) :
    {u v : V} → G.Walk u v → H.Walk (f u) (f v)
  | _,_,.nil => .nil
  | _,_,.cons h p => (r h).append (expand f r p)

lemma expand_length (f : V → W) (r : ∀ {u v}, G.Adj u v → H.Walk (f u) (f v))
    (L : ℕ) (hr : ∀ {u v} (h : G.Adj u v), (r h).length ≤ L)
    {u v : V} (p : G.Walk u v) : (expand f r p).length ≤ L * p.length := by
  induction p with
  | nil => simp [expand]
  | cons h p ih =>
    simp only [expand,Walk.length_append,Walk.length_cons,Nat.mul_add,Nat.mul_one]
    exact (Nat.add_le_add (hr h) ih).trans_eq (Nat.add_comm _ _)

lemma expand_word (f : V → W) (r : ∀ {u v}, G.Adj u v → H.Walk (f u) (f v))
    (l : H.Dart → A × Bool) {u v : V} (p : G.Walk u v) :
    word l (expand f r p) = p.darts.flatMap (fun e => word l (r e.adj)) := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [expand,word_append,ih,Walk.darts_cons,List.flatMap_cons]

end HyperbolicObstruction.GraphWordFilling
end
end

section

end
end

end OAI

end

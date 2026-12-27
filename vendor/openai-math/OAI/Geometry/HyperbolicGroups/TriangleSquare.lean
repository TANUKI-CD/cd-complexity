-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.ClosedCoverGluing

-- OAI/Geometry/HyperbolicGroups/FinitePolyhedronMonodromy.lean
section

namespace OAI

/-! Actual path-homotopy invariance of edge voltages, obtained from the
constructed covering and its literal charts. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def inChart (a : V) (x : Carrier K) (g : G) : v.TotalSpace :=
  (v.core.localTriv a).toOpenPartialHomeomorph.symm (x,g)

@[simp] lemma inChart_proj (a : V) (x : Carrier K) (g : G) :
    v.proj (v.inChart a x g) = x := rfl

@[simp] lemma inChart_coordinate (a : V) (x : Carrier K) (g : G) :
    v.coordinate (v.inChart a x g) = g * v.value a (v.core.indexAt x) := rfl

def chartFiber (a : V) (x : Carrier K) (g : G) : v.proj ⁻¹' {x} :=
  ⟨v.inChart a x g,rfl⟩

def vertexFiber (a : V) (g : G) : v.proj ⁻¹' {vertex K a} :=
  ⟨⟨vertex K a,g⟩,rfl⟩

lemma indexAt_vertex (a : V) : v.core.indexAt (vertex K a) = a :=
  (vertex_in_openStar K (v.core.mem_baseSet_at (vertex K a))).symm

@[simp] lemma chartFiber_vertex (a : V) (g : G) :
    v.chartFiber a (vertex K a) g = v.vertexFiber a g := by
  apply Subtype.ext
  apply v.totalSpace_ext
  · rfl
  · change g * v.value a (v.core.indexAt (vertex K a)) = g
    rw [indexAt_vertex,v.self,mul_one]

lemma chartFiber_change (x : Carrier K) {a b : V}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) (g : G) :
    v.chartFiber b x (g * v.value a b) = v.chartFiber a x g := by
  apply Subtype.ext
  apply v.totalSpace_ext
  · rfl
  change (g * v.value a b) * v.value b (v.core.indexAt x) = g * v.value a (v.core.indexAt x)
  rw [mul_assoc,v.triangle a b _ (triangle_of_positive K x ha hb (v.core.mem_baseSet_at x))]

def liftInChart {x y : Carrier K} (a : V) (p : Path x y)
    (hp : ∀ t, p t ∈ openStar K a) (g : G) :
    Path (v.inChart a x g) (v.inChart a y g) where
  toFun t := v.inChart a (p t) g
  continuous_toFun := (v.core.localTriv a).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    (p.continuous.prodMk continuous_const) (fun t => (v.core.localTriv a).mem_target.mpr (hp t))
  source' := by rw [p.source]
  target' := by rw [p.target]

lemma monodromy_inChart {x y : Carrier K} (a : V) (p : Path x y)
    (hp : ∀ t, p t ∈ openStar K a) (g : G) :
    v.isCoveringMap.monodromy (.mk p) (v.chartFiber a x g) = v.chartFiber a y g := by
  apply v.isCoveringMap.monodromy_eq_of_map_eq (.mk (v.liftInChart a p hp g))
  rfl

lemma monodromy_starPath (a : V) (x : Carrier K) (hx : x ∈ openStar K a) (g : G) :
    v.isCoveringMap.monodromy (.mk (starPath K a x hx)) (v.vertexFiber a g) =
      v.chartFiber a x g := by
  simpa only [chartFiber_vertex] using v.monodromy_inChart a (starPath K a x hx)
    (starPath_mem K a x hx) g

lemma monodromy_symm {x y : Carrier K} (p : Path.Homotopic.Quotient x y)
    (e : v.proj ⁻¹' {x}) :
    v.isCoveringMap.monodromy p.symm (v.isCoveringMap.monodromy p e) = e := by
  rw [←v.isCoveringMap.monodromy_trans_apply,Path.Homotopic.Quotient.trans_symm,
    v.isCoveringMap.monodromy_refl]
  rfl

/-- The midpoint lies in both endpoint stars, even for a collapsed edge. -/
def edgeMid {a b : V} (h : {a,b} ∈ K.faces) : Carrier K :=
  edgePath K h ⟨1/2,by norm_num,by norm_num⟩

lemma edgeMid_left {a b : V} (h : {a,b} ∈ K.faces) :
    edgeMid h ∈ openStar K a := by
  change 0 < (AffineMap.lineMap (vertex K a).val (vertex K b).val (1/2 : ℝ)) a
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have ha : (vertex K a).val a = 1 := by simp [vertex]
  rw [ha]
  have hb := (vertex K b).property.1 a
  linarith

lemma edgeMid_right {a b : V} (h : {a,b} ∈ K.faces) :
    edgeMid h ∈ openStar K b := by
  change 0 < (AffineMap.lineMap (vertex K a).val (vertex K b).val (1/2 : ℝ)) b
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hb : (vertex K b).val b = 1 := by simp [vertex]
  rw [hb]
  have ha := (vertex K a).property.1 b
  linarith

lemma monodromy_edge {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    v.isCoveringMap.monodromy (.mk (edgePath K h)) (v.vertexFiber a g) =
      v.vertexFiber b (g * v.value a b) := by
  let x : Carrier K := edgeMid h
  have ha : x ∈ openStar K a := edgeMid_left h
  have hb : x ∈ openStar K b := edgeMid_right h
  have hh := Path.Homotopic.Quotient.eq.mpr (radial_bridge K x ha hb)
  rw [←hh,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    v.isCoveringMap.monodromy_trans_apply,v.monodromy_starPath]
  rw [←v.chartFiber_change x ha hb g]
  rw [←v.monodromy_starPath b x hb (g * v.value a b),v.monodromy_symm]

namespace EdgeChain
variable {v} {a b : V}
def eval (v : Voltage K G) {a b : V} (p : FinitePolyhedron.EdgeChain K a b) : G := by
  induction p with
  | nil _ => exact 1
  | @cons a b c h q ih => exact v.value a b * ih

omit [Fintype V] [TopologicalSpace G] [DiscreteTopology G] in
@[simp] lemma eval_nil (a : V) : eval v (.nil a) = 1 := rfl
omit [Fintype V] [TopologicalSpace G] [DiscreteTopology G] in
@[simp] lemma eval_cons {a b c : V} (h : {a,b} ∈ K.faces) (q : FinitePolyhedron.EdgeChain K b c) :
    eval v (.cons h q) = v.value a b * eval v q := rfl

lemma monodromy (q : FinitePolyhedron.EdgeChain K a b) (g : G) :
    v.isCoveringMap.monodromy q.pathClass (v.vertexFiber a g) =
      v.vertexFiber b (g * eval v q) := by
  induction q generalizing g with
  | nil a => simp [FinitePolyhedron.EdgeChain.pathClass_nil,v.isCoveringMap.monodromy_refl]
  | cons h q ih =>
    rw [FinitePolyhedron.EdgeChain.pathClass_cons,v.isCoveringMap.monodromy_trans_apply,
      v.monodromy_edge,ih,eval_cons,mul_assoc]
end EdgeChain

/-- Every literal triangular cocycle is invariant under actual continuous
relative-endpoint path homotopies, not just formal triangle moves. -/
theorem eval_eq_of_homotopic {a b : V} (p q : FinitePolyhedron.EdgeChain K a b)
    (h : p.path.Homotopic q.path) : EdgeChain.eval v p = EdgeChain.eval v q := by
  have hh := congrArg (fun z => v.isCoveringMap.monodromy z (v.vertexFiber a 1))
    (Path.Homotopic.Quotient.eq.mpr h)
  rw [EdgeChain.monodromy,EdgeChain.monodromy] at hh
  have he := congrArg (fun z : v.proj ⁻¹' {vertex K b} => v.coordinate z.val) hh
  simpa only [vertexFiber,coordinate,one_mul] using he

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/VoltageClosedCells.lean
section

namespace OAI

/-! Closed simplices in the actual voltage cover. The extended chart formula is
continuous even when its anchor coordinate is zero, by the triangle cocycle. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

instance totalSpace_t2 : T2Space v.TotalSpace := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro e f hne
  by_cases hp : v.proj e = v.proj f
  · let j := v.core.indexAt e.proj
    let t := v.core.localTriv j
    have he : e ∈ t.source := t.mem_source.mpr (v.core.mem_baseSet_at e.proj)
    have hf : f ∈ t.source := t.mem_source.mpr (by
      change v.proj f ∈ openStar K j
      rw [←hp]
      exact v.core.mem_baseSet_at e.proj)
    have hn : t e ≠ t f := fun h => hne (t.injOn he hf h)
    exact (t.continuousAt he).disjoint (disjoint_nhds_nhds.mpr hn) (t.continuousAt hf)
  · exact v.core.continuous_proj.continuousAt.disjoint
      (disjoint_nhds_nhds.mpr hp) v.core.continuous_proj.continuousAt

def closedFace (s : Finset V) : Set (Carrier K) := {x | x.val ∈ simplex s}
omit [DecidableEq V] in
lemma closedFace_isClosed (s : Finset V) : IsClosed (closedFace (K := K) s) :=
  (simplex_closed s).preimage continuous_subtype_val
instance closedFace_compact (s : Finset V) : CompactSpace (closedFace (K := K) s) :=
  isCompact_iff_compactSpace.mp (closedFace_isClosed s).isCompact

lemma member_of_positive {s : Finset V} (x : closedFace (K := K) s) {a : V}
    (ha : 0 < x.val.val a) : a ∈ s := by
  by_contra hn
  have hz := x.property.2.2 a hn
  exact (ne_of_gt ha) hz

lemma inChart_change_face {s : Finset V} (hs : s ∈ K.faces)
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (x : closedFace (K := K) s) (g : G) :
    v.inChart b x.val (g * v.value a b) = v.inChart a x.val g := by
  apply v.totalSpace_ext
  · rfl
  simp only [inChart_coordinate,mul_assoc]
  congr 1
  apply v.triangle
  apply (K.isRelLowerSet_faces hs).2 _ (by simp)
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact member_of_positive x (v.core.mem_baseSet_at x.val)

lemma inChart_continuous_face {s : Finset V} (hs : s ∈ K.faces)
    {a : V} (ha : a ∈ s) (g : G) :
    Continuous (fun x : closedFace (K := K) s => v.inChart a x.val g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let j := v.core.indexAt x.val
  have hx : x.val ∈ openStar K j := v.core.mem_baseSet_at x.val
  have hj : j ∈ s := member_of_positive x hx
  have he : (fun z : closedFace (K := K) s => v.inChart a z.val g) =
      fun z => v.inChart j z.val (g * v.value a j) := by
    funext z
    exact (v.inChart_change_face hs ha hj z g).symm
  rw [he]
  apply ((v.core.localTriv j).toOpenPartialHomeomorph.continuousAt_symm ?_).comp
    (continuousAt_subtype_val.prodMk continuousAt_const)
  exact (v.core.localTriv j).mem_target.mpr hx

def faceLift {s : Finset V} (hs : s ∈ K.faces) {a : V} (ha : a ∈ s) (g : G) :
    C(closedFace (K := K) s,v.TotalSpace) :=
  ⟨fun x => v.inChart a x.val g,v.inChart_continuous_face hs ha g⟩

@[simp] lemma faceLift_proj {s : Finset V} (hs : s ∈ K.faces) {a : V}
    (ha : a ∈ s) (g : G) (x : closedFace (K := K) s) :
    v.proj (v.faceLift hs ha g x) = x.val := rfl

lemma faceLift_injective {s : Finset V} (hs : s ∈ K.faces) {a : V}
    (ha : a ∈ s) (g : G) : Function.Injective (v.faceLift hs ha g) := by
  intro x y h
  exact Subtype.ext (congrArg v.proj h)

lemma faceLift_closedEmbedding {s : Finset V} (hs : s ∈ K.faces) {a : V}
    (ha : a ∈ s) (g : G) : Topology.IsClosedEmbedding (v.faceLift hs ha g) :=
  (v.faceLift hs ha g).continuous.isClosedEmbedding (v.faceLift_injective hs ha g)

lemma faceLift_chart {s : Finset V} (hs : s ∈ K.faces) {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) (g : G) (x : closedFace (K := K) s) :
    v.core.localTriv b (v.faceLift hs ha g x) = (x.val,g * v.value a b) := by
  apply Prod.ext
  · rfl
  change (g * v.value a (v.core.indexAt x.val)) * v.value (v.core.indexAt x.val) b = _
  rw [mul_assoc]
  congr 1
  apply v.triangle
  apply (K.isRelLowerSet_faces hs).2 _ (by simp)
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact ha
  · exact member_of_positive x (v.core.mem_baseSet_at x.val)
  · exact hb

/-- Anchor is finite data; no choice of deck coordinate is lost. -/
abbrev FaceAnchor := {sa : Finset V × V // sa.1 ∈ K.faces ∧ sa.2 ∈ sa.1}

def liftedClosedFace (q : FaceAnchor (K := K) × G) : Set v.TotalSpace :=
  Set.range (v.faceLift q.1.property.1 q.1.property.2 q.2)

lemma liftedClosedFace_closed (q : FaceAnchor (K := K) × G) :
    IsClosed (v.liftedClosedFace q) :=
  (v.faceLift_closedEmbedding q.1.property.1 q.1.property.2 q.2).isClosed_range

lemma liftedClosedFace_cover : ⋃ q, v.liftedClosedFace q = Set.univ := by
  apply Set.eq_univ_of_forall
  intro e
  obtain ⟨s,hs,hx⟩ := e.proj.property.2.2
  have hxs : e.proj ∈ closedFace s := ⟨e.proj.property.1,e.proj.property.2.1,hx⟩
  let a := v.core.indexAt e.proj
  have ha : a ∈ s := member_of_positive ⟨e.proj,hxs⟩ (v.core.mem_baseSet_at e.proj)
  apply Set.mem_iUnion.mpr
  refine ⟨(⟨(s,a),hs,ha⟩,v.coordinate e),⟨e.proj,hxs⟩,?_⟩
  apply v.totalSpace_ext
  · rfl
  change v.coordinate e * v.value a a = v.coordinate e
  rw [v.self,mul_one]

/-- The original covering topology has a locally finite closed simplex cover.
There are only finitely many base faces/anchors and at most one deck label per
anchored face in a fixed small chart neighborhood. -/
lemma liftedClosedFace_locallyFinite : LocallyFinite v.liftedClosedFace := by
  intro e
  let j := v.core.indexAt e.proj
  let t := v.core.localTriv j
  have he : e ∈ t.source := t.mem_source.mpr (v.core.mem_baseSet_at e.proj)
  let U : Set v.TotalSpace := t.source ∩ (fun z => (t z).2) ⁻¹' {(t e).2}
  have hopen : IsOpen U := t.continuousOn.snd.isOpen_inter_preimage t.open_source (isOpen_discrete _)
  refine ⟨U,hopen.mem_nhds ⟨he,rfl⟩,?_⟩
  apply Set.Finite.of_injOn (f := Prod.fst) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_
    (Set.toFinite _)
  rintro ⟨q,g⟩ hq ⟨q',g'⟩ hq' hqq
  change q = q' at hqq
  subst q'
  obtain ⟨x,⟨z,rfl⟩,hx⟩ := hq
  obtain ⟨x',⟨z',rfl⟩,hx'⟩ := hq'
  have hj : j ∈ q.val.1 := member_of_positive z (t.mem_source.mp hx.1)
  have h1 := congrArg Prod.snd (v.faceLift_chart q.property.1 q.property.2 hj g z)
  have h2 := congrArg Prod.snd (v.faceLift_chart q.property.1 q.property.2 hj g' z')
  have hx0 : (t (v.faceLift q.property.1 q.property.2 g z)).2 = (t e).2 := hx.2
  have hx1 : (t (v.faceLift q.property.1 q.property.2 g' z')).2 = (t e).2 := hx'.2
  apply Prod.ext
  · rfl
  exact mul_right_cancel (h1.symm.trans (hx0.trans (hx1.symm.trans h2)))

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/FinitePolyhedronPathAlgebra.lean
section

namespace OAI

/-! The triangle relations and rooted path groupoid calculations in the
actual realization. -/
noncomputable section

open Set
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

omit [Fintype V] in
lemma edge_of_subset {s : Finset V} (hs : s ∈ K.faces) {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) : {a,b} ∈ K.faces := by
  apply (K.isRelLowerSet_faces hs).2 _ (by simp)
  simpa using (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)

omit [Fintype V] in
lemma edge_self (a : V) : {a,a} ∈ K.faces := by simpa using K.singleton_mem a

@[simp] lemma edgePath_self (a : V) (h : {a,a} ∈ K.faces) :
    edgePath K h = Path.refl (vertex K a) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  exact AffineMap.lineMap_same_apply _ _

lemma edgePath_triangle {a b c : V} (hs : {a,b,c} ∈ K.faces)
    (hab : {a,b} ∈ K.faces) (hbc : {b,c} ∈ K.faces) (hac : {a,c} ∈ K.faces) :
    ((edgePath K hab).trans (edgePath K hbc)).Homotopic (edgePath K hac) := by
  apply homotopic_in_face K hs
  · intro t
    have ht := mem_range_self (f := (edgePath K hab).trans (edgePath K hbc)) t
    rw [Path.trans_range] at ht
    rcases ht with ⟨u,hu⟩|⟨u,hu⟩ <;> rw [←hu]
    · unfold edgePath facePath
      exact straight_mem_face K _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp)) u
    · unfold edgePath facePath
      exact straight_mem_face K _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp)) u
  · intro t
    unfold edgePath facePath
    exact straight_mem_face K _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp)) t

namespace RootedPaths
variable {K} (o : V) (R : ∀ a : V, Path.Homotopic.Quotient (vertex K o) (vertex K a))

abbrev PiOne := (FundamentalGroup (Carrier K) (vertex K o))ᵐᵒᵖ

def based {a b : V} (p : Path.Homotopic.Quotient (vertex K a) (vertex K b)) : PiOne (K := K) o :=
  MulOpposite.op (FundamentalGroup.fromPath ((R a).trans (p.trans (R b).symm)))

omit [DecidableEq V] in
lemma based_refl (a : V) : based o R (.refl (vertex K a)) = 1 := by
  apply MulOpposite.unop_injective
  apply CategoryTheory.End.ext
  change (R a).trans ((Path.Homotopic.Quotient.refl _).trans (R a).symm) = .refl _
  simp

omit [DecidableEq V] in
lemma based_trans {a b c : V} (p : Path.Homotopic.Quotient (vertex K a) (vertex K b))
    (q : Path.Homotopic.Quotient (vertex K b) (vertex K c)) :
    based o R (p.trans q) = based o R p * based o R q := by
  apply MulOpposite.unop_injective
  apply CategoryTheory.End.ext
  change (R a).trans ((p.trans q).trans (R c).symm) =
    ((R a).trans (p.trans (R b).symm)).trans ((R b).trans (q.trans (R c).symm))
  simp only [Path.Homotopic.Quotient.trans_assoc]
  have hc : (R b).symm.trans ((R b).trans (q.trans (R c).symm)) = q.trans (R c).symm := by
    rw [←Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  rw [hc]

omit [DecidableEq V] in
lemma based_route (hR : R o = .refl _) (a : V) : based o R (R a) = 1 := by
  apply MulOpposite.unop_injective
  apply CategoryTheory.End.ext
  change (R o).trans ((R a).trans (R a).symm) = .refl _
  rw [hR,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]

omit [DecidableEq V] in
lemma based_loop (hR : R o = .refl _) (p : Path.Homotopic.Quotient (vertex K o) (vertex K o)) :
    based o R p = MulOpposite.op (FundamentalGroup.fromPath p) := by
  apply MulOpposite.unop_injective
  apply CategoryTheory.End.ext
  change (R o).trans (p.trans (R o).symm) = p
  rw [hR]
  have hr : (Path.Homotopic.Quotient.refl (vertex K o)).symm = .refl _ := rfl
  rw [hr,Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.refl_trans]

/-- Every edge yields the actual loop obtained by the fixed endpoint routes. -/
def edgeLoop (a b : V) : PiOne (K := K) o :=
  if h : {a,b} ∈ K.faces then based o R (.mk (edgePath K h)) else 1

lemma edgeLoop_of_edge {a b : V} (h : {a,b} ∈ K.faces) :
    edgeLoop o R a b = based o R (.mk (edgePath K h)) := dite_eq_left h

/-- The actual triangle disks imply a group-valued flat cocycle. -/
def voltage : Voltage K (PiOne (K := K) o) where
  value := edgeLoop o R
  self a := by rw [edgeLoop_of_edge o R (edge_self K a),edgePath_self]; exact based_refl o R a
  triangle a b c h := by
    have hab := edge_of_subset K h (a := a) (b := b) (by simp) (by simp)
    have hbc := edge_of_subset K h (a := b) (b := c) (by simp) (by simp)
    have hac := edge_of_subset K h (a := a) (b := c) (by simp) (by simp)
    rw [edgeLoop_of_edge o R hab,edgeLoop_of_edge o R hbc,edgeLoop_of_edge o R hac,
      ←based_trans]
    congr 1
    exact Path.Homotopic.Quotient.eq.mpr (edgePath_triangle K h hab hbc hac)

lemma eval_chain {a b : V} (p : EdgeChain K a b) :
    Voltage.EdgeChain.eval (voltage o R) p = based o R p.pathClass := by
  induction p with
  | nil a => exact (based_refl o R a).symm
  | @cons a b c h p ih =>
    rw [Voltage.EdgeChain.eval_cons,ih,EdgeChain.pathClass_cons,based_trans]
    congr 1
    exact edgeLoop_of_edge o R h
end RootedPaths

/-- Actual edge-chain routes exist in every path-connected finite realization. -/
def edgeRoutes [PathConnectedSpace (Carrier K)] (o : V) (a : V) : EdgeChain K o a :=
  if h : a = o then h.symm ▸ .nil o else
    (edgePath_representative K (PathConnectedSpace.somePath (vertex K o) (vertex K a))).choose

@[simp] lemma edgeRoutes_self [PathConnectedSpace (Carrier K)] (o : V) :
    edgeRoutes K o o = .nil o := by simp [edgeRoutes]

end HyperbolicObstruction.FinitePolyhedron
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/VoltageEdges.lean
section

namespace OAI

/-! Literal oriented edges and triangles of the genuine voltage cover. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def vertexLift (a : V) (g : G) : v.TotalSpace := (v.vertexFiber a g).val
@[simp] lemma vertexLift_proj (a : V) (g : G) : v.proj (v.vertexLift a g) = vertex K a := rfl
@[simp] lemma vertexLift_coordinate (a : V) (g : G) : v.coordinate (v.vertexLift a g) = g := rfl
lemma inChart_vertex (a b : V) (g : G) :
    v.inChart a (vertex K b) g = v.vertexLift b (g * v.value a b) := by
  apply v.totalSpace_ext
  · rfl
  · simp [indexAt_vertex]

variable {v}
def edgePoint {a b : V} (h : {a,b} ∈ K.faces) : C(I,closedFace (K := K) {a,b}) where
  toFun t := ⟨edgePath K h t,
    straight_mem_face K (straight_in_face K h _ _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp))) (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp)) t⟩
  continuous_toFun := (edgePath K h).continuous.subtype_mk _
variable (v)

def edgeLift {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    Path (v.vertexLift a g) (v.vertexLift b (g * v.value a b)) where
  toFun t := v.faceLift h (a:=a) (by simp) g (edgePoint h t)
  continuous_toFun := (v.faceLift h (a:=a) (by simp) g).continuous.comp (edgePoint h).continuous
  source' := by
    change v.inChart a (edgePath K h 0) g = _
    rw [Path.source,inChart_vertex,v.self,mul_one]
  target' := by
    change v.inChart a (edgePath K h 1) g = _
    rw [Path.target,inChart_vertex]

@[simp] lemma edgeLift_proj {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.proj (v.edgeLift h g t) = edgePath K h t := rfl
@[simp] lemma edgeLift_apply {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeLift h g t = v.inChart a (edgePath K h t) g := rfl

lemma edgePath_reverse {a b : V} (h : {a,b} ∈ K.faces) (t : I) :
    edgePath K (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h) t =
      edgePath K h (unitInterval.symm t) := by
  apply Subtype.ext
  change AffineMap.lineMap (vertex K b).val (vertex K a).val (t : ℝ) =
    AffineMap.lineMap (vertex K a).val (vertex K b).val (1-(t:ℝ))
  exact AffineMap.lineMap_apply_one_sub _ _ _ |>.symm

lemma edgeLift_reverse {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeLift (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
      (g * v.value a b) t = v.edgeLift h g (unitInterval.symm t) := by
  rw [edgeLift_apply,edgeLift_apply,edgePath_reverse]
  exact v.inChart_change_face h (a:=a) (b:=b) (by simp) (by simp) (edgePoint h (unitInterval.symm t)) g

lemma edgeLift_self (a : V) (g : G) (t : I) :
    v.edgeLift (edge_self K a) g t = v.vertexLift a g := by
  rw [edgeLift_apply,edgePath_self]
  change v.inChart a (vertex K a) g = _
  rw [inChart_vertex,v.self,mul_one]

lemma edgeLift_deck {a b : V} (h : {a,b} ∈ K.faces) (g d : G) (t : I) :
    v.edgeLift h (d*g) t = d • v.edgeLift h g t := by
  apply v.totalSpace_ext
  · rfl
  · simp [edgeLift_apply,mul_assoc]

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SmallSimplexCoordinates.lean
section

namespace OAI

/-! Low-dimensional shared-face coordinates, in the actual barycentric carrier. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}

omit [DecidableEq V] in
lemma coordinate_le_one (x : Carrier K) (a : V) : x.val a ≤ 1 := by
  rw [←x.property.2.1]
  exact Finset.single_le_sum (fun i hi => x.property.1 i) (Finset.mem_univ a)

omit [Fintype V] in
lemma nonempty_pair_of_card_le_two {s : Finset V} (hs : s.Nonempty) (hc : s.card ≤ 2) :
    ∃ a b, s = {a,b} := by
  by_cases h2 : s.card = 2
  · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp h2
    exact ⟨a,b,he⟩
  · obtain ⟨a,ha⟩ := hs
    refine ⟨a,a,?_⟩
    have h1 : s.card ≤ 1 := by omega
    ext j
    simp only [Finset.mem_insert,Finset.mem_singleton,or_self]
    exact ⟨fun hj => Finset.card_le_one.mp h1 j hj a ha,fun h => h.symm ▸ ha⟩

lemma simplex_sum_pair {a b : V} (hab : a ≠ b) (x : Voltage.closedFace (K := K) {a,b}) :
    x.val.val a + x.val.val b = 1 := by
  have hh := Finset.sum_subset (Finset.subset_univ ({a,b} : Finset V))
    (fun j hj hj' => x.property.2.2 j hj')
  simpa [Finset.sum_pair hab] using hh.trans x.property.2.1

namespace Voltage

def edgeParameter {a b : V} (x : closedFace (K := K) {a,b}) : I :=
  if a = b then 0 else ⟨x.val.val b,x.property.1 b,coordinate_le_one x.val b⟩

lemma edgeParameter_continuous (a b : V) :
    Continuous (edgeParameter (K := K) (a:=a) (b:=b)) := by
  unfold edgeParameter
  split_ifs
  · fun_prop
  · apply Continuous.subtype_mk
    exact (continuous_apply b).comp (continuous_subtype_val.comp continuous_subtype_val)

lemma edgePoint_parameter {a b : V} (h : {a,b} ∈ K.faces)
    (x : closedFace (K := K) {a,b}) : edgePoint h (edgeParameter x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change (edgePath K h (edgeParameter x)).val j = x.val.val j
  rw [edgePath_coordinate]
  by_cases hab : a = b
  · subst b
    have hh : x.val.val a = 1 := by
      have hh := Finset.sum_subset (Finset.subset_univ ({a} : Finset V))
        (fun j hj hj' => x.property.2.2 j (by simpa using hj'))
      simpa using hh.trans x.property.2.1
    by_cases hj : j = a
    · subst j; simp [edgeParameter,hh]
    · simp [hj,x.property.2.2 j (by simp [hj])]
  · have hsum := simplex_sum_pair hab x
    by_cases hj : j = a
    · subst j; simp [edgeParameter,hab]; linarith
    · by_cases hjb : j = b
      · subst j; simp [edgeParameter,hab,hj]
      · simp [hj,hjb,x.property.2.2 j (by simp [hj,hjb])]

lemma closedFace_inter {s t : Finset V} (x : Carrier K)
    (hs : x ∈ closedFace s) (ht : x ∈ closedFace t) : x ∈ closedFace (s ∩ t) := by
  refine ⟨hs.1,hs.2.1,?_⟩
  intro a ha
  by_cases hsa : a ∈ s
  · exact ht.2.2 a (fun hta => ha (Finset.mem_inter.mpr ⟨hsa,hta⟩))
  · exact hs.2.2 a hsa

omit [DecidableEq V] in
lemma closedFace_nonempty {s : Finset V} (x : closedFace (K := K) s) : s.Nonempty := by
  by_contra hn
  have hz : ∀ a, x.val.val a = 0 := fun a => x.property.2.2 a (fun ha => hn ⟨a,ha⟩)
  have hh := x.property.2.1
  simp [hz] at hh

omit [Fintype V] in
lemma inter_card_le_two {s t : Finset V} (hs : s.card ≤ 3) (ht : t.card ≤ 3) (hne : s ≠ t) :
    (s ∩ t).card ≤ 2 := by
  by_contra hn
  have h1 := Finset.card_le_card (Finset.inter_subset_left (s₁:=s) (s₂:=t))
  have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁:=s) (s₂:=t))
  have h3 : s = s ∩ t := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm
  have h4 : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (h3.trans h4)

end Voltage
end HyperbolicObstruction.FinitePolyhedron
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/VoltageCellGluing.lean
section

namespace OAI

/-! Genuine homotopy gluing on the locally finite family of closed lifted
simplices, with no alteration of the voltage-cover topology. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  {X : Type*} [TopologicalSpace X]

def faceLiftHomeomorph (q : FaceAnchor (K := K) × G) :
    closedFace (K := K) q.1.val.1 ≃ₜ v.liftedClosedFace q :=
  (v.faceLift_closedEmbedding q.1.property.1 q.1.property.2 q.2).isEmbedding.toHomeomorph

variable (H : ∀ q : FaceAnchor (K := K) × G, C(I × closedFace (K := K) q.1.val.1,X))
  (ha : ∀ i j t x y,
    v.faceLift i.1.property.1 i.1.property.2 i.2 x = v.faceLift j.1.property.1 j.1.property.2 j.2 y →
      H i (t,x) = H j (t,y))

def homotopyOnRange (q : FaceAnchor (K := K) × G) : C(I × v.liftedClosedFace q,X) :=
  (H q).comp ((ContinuousMap.id I).prodMap
    ⟨(v.faceLiftHomeomorph q).symm,(v.faceLiftHomeomorph q).symm.continuous⟩)

include ha in
lemma homotopyOnRange_agree (i j : FaceAnchor (K := K) × G) (t : I) x
    (hi : x ∈ v.liftedClosedFace i) (hj : x ∈ v.liftedClosedFace j) :
    v.homotopyOnRange H i (t,⟨x,hi⟩) = v.homotopyOnRange H j (t,⟨x,hj⟩) := by
  apply ha
  have h1 := congrArg Subtype.val ((v.faceLiftHomeomorph i).apply_symm_apply ⟨x,hi⟩)
  have h2 := congrArg Subtype.val ((v.faceLiftHomeomorph j).apply_symm_apply ⟨x,hj⟩)
  exact h1.trans h2.symm

/-- The actual global continuous prism. -/
def glueFaceHomotopies : C(I × v.TotalSpace,X) :=
  ClosedCoverGluing.gluePrism v.liftedClosedFace v.liftedClosedFace_cover
    v.liftedClosedFace_closed v.liftedClosedFace_locallyFinite
    (v.homotopyOnRange H) (v.homotopyOnRange_agree H ha)

lemma glueFaceHomotopies_apply (q : FaceAnchor (K := K) × G) (t : I)
    (x : closedFace (K := K) q.1.val.1) :
    v.glueFaceHomotopies H ha (t,v.faceLift q.1.property.1 q.1.property.2 q.2 x) = H q (t,x) := by
  rw [glueFaceHomotopies,ClosedCoverGluing.gluePrism_apply _ _ _ _ _ _ q t
    ⟨_,Set.mem_range_self x⟩]
  change H q (t,(v.faceLiftHomeomorph q).symm ((v.faceLiftHomeomorph q) x)) = _
  rw [(v.faceLiftHomeomorph q).symm_apply_apply]

lemma glueFaceHomotopies_endpoint (f : v.TotalSpace → X) (t : I)
    (hf : ∀ q x, H q (t,x) = f (v.faceLift q.1.property.1 q.1.property.2 q.2 x))
    (e : v.TotalSpace) : v.glueFaceHomotopies H ha (t,e) = f e := by
  obtain ⟨q,hq⟩ := Set.iUnion_eq_univ_iff.mp v.liftedClosedFace_cover e
  obtain ⟨x,rfl⟩ := hq
  rw [glueFaceHomotopies_apply,hf]

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/VoltagePrismGluing.lean
section

namespace OAI

/-! A genuine dimension-two contraction gluing theorem. Its local input is a
continuous prism for each face, compatible with the SAME edge prisms. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}
  {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (v : Voltage K G)

lemma faceLift_sheet_injective {s : Finset V} (hs : s ∈ K.faces) {a : V} (ha : a ∈ s)
    (g k : G) (x y : closedFace (K := K) s)
    (he : v.faceLift hs ha g x = v.faceLift hs ha k y) : g = k ∧ x = y := by
  have hxy : x = y := Subtype.ext (congrArg v.proj he)
  subst y
  have h1 := congrArg Prod.snd (v.faceLift_chart hs ha ha g x)
  have h2 := congrArg Prod.snd (v.faceLift_chart hs ha ha k x)
  rw [he] at h1
  exact ⟨by simpa [v.self] using h1.symm.trans h2,rfl⟩

lemma edgeLift_exists {a b : V} (h : {a,b} ∈ K.faces) (e : v.TotalSpace)
    (he : v.proj e ∈ closedFace {a,b}) : ∃ g r, v.edgeLift h g r = e := by
  let x : closedFace (K := K) {a,b} := ⟨v.proj e,he⟩
  let g := v.coordinate e * (v.value a (v.core.indexAt (v.proj e)))⁻¹
  refine ⟨g,edgeParameter x,?_⟩
  have hp : edgePath K h (edgeParameter x) = v.proj e :=
    congrArg Subtype.val (edgePoint_parameter h x)
  rw [v.edgeLift_apply,hp]
  apply v.totalSpace_ext
  · rfl
  · simp [inChart_coordinate,g,mul_assoc]

lemma intersection_edge {s t : Finset V} (hs : s ∈ K.faces) (_ : t ∈ K.faces)
    (hsc : s.card ≤ 3) (htc : t.card ≤ 3) (hne : s ≠ t) (e : v.TotalSpace)
    (hx : v.proj e ∈ closedFace s) (hy : v.proj e ∈ closedFace t) :
    ∃ (a b : V) (h : {a,b} ∈ K.faces) (g : G) (r : I), v.edgeLift h g r = e := by
  have hxy := closedFace_inter (v.proj e) hx hy
  obtain ⟨a,b,hab⟩ := nonempty_pair_of_card_le_two
    (closedFace_nonempty (⟨v.proj e,hxy⟩ : closedFace (K := K) (s ∩ t)))
    (inter_card_le_two hsc htc hne)
  have he : {a,b} ∈ K.faces :=
    (K.isRelLowerSet_faces hs).2 (by rw [←hab]; exact Finset.inter_subset_left) (by simp)
  rw [hab] at hxy
  obtain ⟨g,r,hr⟩ := v.edgeLift_exists he e hxy
  exact ⟨a,b,he,g,r,hr⟩

variable (z : v.TotalSpace)
structure EdgePrisms where
  H : ∀ {a b : V}, {a,b} ∈ K.faces → G → C(I × I,v.TotalSpace)
  initial : ∀ {a b} (h : {a,b} ∈ K.faces) g r, H h g (0,r) = v.edgeLift h g r
  final : ∀ {a b} (h : {a,b} ∈ K.faces) g r, H h g (1,r) = z
  agree : ∀ {a b c d} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces) g k t r s,
    v.edgeLift h g r = v.edgeLift h' k s → H h g (t,r) = H h' k (t,s)

variable (E : v.EdgePrisms z)
structure FacePrism (s : Finset V) (hs : s ∈ K.faces) where
  anchor : V
  mem_anchor : anchor ∈ s
  H : G → C(I × closedFace (K := K) s,v.TotalSpace)
  initial : ∀ g x, H g (0,x) = v.faceLift hs mem_anchor g x
  final : ∀ g x, H g (1,x) = z
  edge : ∀ {a b} (he : {a,b} ∈ K.faces) g k t r x,
    v.faceLift hs mem_anchor g x = v.edgeLift he k r → H g (t,x) = E.H he k (t,r)

variable (F : ∀ (s : Finset V) (hs : s ∈ K.faces), v.FacePrism z E s hs)

def anchoredFacePrism (q : FaceAnchor (K := K) × G) :
    C(I × closedFace (K := K) q.1.val.1,v.TotalSpace) :=
  (F q.1.val.1 q.1.property.1).H
    (q.2 * v.value q.1.val.2 (F q.1.val.1 q.1.property.1).anchor)

lemma anchoredFacePrism_lift (q : FaceAnchor (K := K) × G)
    (x : closedFace (K := K) q.1.val.1) :
    v.faceLift q.1.property.1 (F q.1.val.1 q.1.property.1).mem_anchor
      (q.2 * v.value q.1.val.2 (F q.1.val.1 q.1.property.1).anchor) x =
      v.faceLift q.1.property.1 q.1.property.2 q.2 x :=
  v.inChart_change_face q.1.property.1 q.1.property.2
    (F q.1.val.1 q.1.property.1).mem_anchor x q.2

variable (hd : ∀ s ∈ K.faces, s.card ≤ 3)
include hd in
lemma anchoredFacePrism_agree (i j : FaceAnchor (K := K) × G) (t : I)
    (x : closedFace (K := K) i.1.val.1) (y : closedFace (K := K) j.1.val.1)
    (he : v.faceLift i.1.property.1 i.1.property.2 i.2 x =
      v.faceLift j.1.property.1 j.1.property.2 j.2 y) :
    v.anchoredFacePrism z E F i (t,x) = v.anchoredFacePrism z E F j (t,y) := by
  have hh := (v.anchoredFacePrism_lift z E F i x).trans
    (he.trans (v.anchoredFacePrism_lift z E F j y).symm)
  by_cases hst : i.1.val.1 = j.1.val.1
  · rcases i with ⟨⟨⟨s,a⟩,hs,ha⟩,g⟩
    rcases j with ⟨⟨⟨s',b⟩,hs',hb⟩,k⟩
    dsimp at hst
    subst s'
    obtain ⟨hg,hxy⟩ := v.faceLift_sheet_injective hs (F s hs).mem_anchor _ _ x y hh
    change (F s hs).H _ (t,x) = (F s hs).H _ (t,y)
    rw [hg,hxy]
  · let e := v.faceLift i.1.property.1 i.1.property.2 i.2 x
    have hy : v.proj e ∈ closedFace j.1.val.1 := by
      change v.proj (v.faceLift i.1.property.1 i.1.property.2 i.2 x) ∈ _
      rw [he]; exact y.property
    obtain ⟨a,b,h,g,r,hr⟩ := v.intersection_edge i.1.property.1 j.1.property.1
      (hd _ i.1.property.1) (hd _ j.1.property.1) hst e x.property hy
    change (F _ _).H _ (t,x) = (F _ _).H _ (t,y)
    rw [(F _ _).edge h _ g t r x ((v.anchoredFacePrism_lift z E F i x).trans hr.symm),
      (F _ _).edge h _ g t r y ((v.anchoredFacePrism_lift z E F j y).trans (he.symm.trans hr.symm))]

def contraction : C(I × v.TotalSpace,v.TotalSpace) :=
  v.glueFaceHomotopies (v.anchoredFacePrism z E F) (v.anchoredFacePrism_agree z E F hd)

lemma contraction_initial (e : v.TotalSpace) : v.contraction z E F hd (0,e) = e := by
  apply v.glueFaceHomotopies_endpoint
  intro q x
  exact ((F _ _).initial _ x).trans (v.anchoredFacePrism_lift z E F q x)
lemma contraction_final (e : v.TotalSpace) : v.contraction z E F hd (1,e) = z := by
  apply v.glueFaceHomotopies_endpoint (f := fun _ => z)
  intro q x
  exact (F _ _).final _ x

lemma contraction_edge {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t r : I) :
    v.contraction z E F hd (t,v.edgeLift h g r) = E.H h g (t,r) := by
  let q : FaceAnchor (K := K) × G := (⟨({a,b},a),h,by simp⟩,g)
  change v.glueFaceHomotopies _ _ (t,v.faceLift h (a := a) (by simp) g (edgePoint h r)) = _
  rw [v.glueFaceHomotopies_apply (q := q)]
  exact (F _ _).edge h _ g t r (edgePoint h r)
    (v.anchoredFacePrism_lift z E F q (edgePoint h r))

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/HSpaceFundamental.lean
section

namespace OAI

/-! The actual fundamental group of an H-space is abelian. The proof uses the
relative unit homotopies, not an assumed pi-2 comparison theorem. -/
noncomputable section

open scoped Topology unitInterval
/-- Induction on a representative of the wrapped endomorphism in Mathlib 4.35. -/
lemma HyperbolicObstruction.loop_ind {X : Type*} [TopologicalSpace X] {x : X}
    {motive : FundamentalGroup X x → Prop} (g : FundamentalGroup X x)
    (mk : ∀ p : Path x x, motive (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) :
    motive g := by
  change motive (FundamentalGroup.fromPath (FundamentalGroup.toPath g))
  generalize FundamentalGroup.toPath g = q
  induction q using Path.Homotopic.Quotient.ind with
  | mk p => exact mk p

namespace HyperbolicObstruction.HSpaceFundamental
open Path.Homotopic
variable {X : Type*} [TopologicalSpace X] [HSpace X]
local notation "e" => (HSpace.e : X)
local notation "m" => (HSpace.hmul : C(X × X,X))

def combine (p q : FundamentalGroup X e) : FundamentalGroup X e :=
  FundamentalGroup.fromPath (((Path.Homotopic.prod
    (FundamentalGroup.toPath p) (FundamentalGroup.toPath q)).map m).cast
      HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm)

def combinePath (p q : Path e e) : Path e e :=
  ((p.prod q).map (HSpace.hmul : C(X × X,X)).continuous).cast HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm
lemma combine_mk (p q : Path e e) :
    combine (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (combinePath p q)) := rfl

lemma combine_refl_right (p : Path e e) :
    (combinePath p (Path.refl e)).Homotopic p := by
  refine ⟨{ toFun := fun tx => HSpace.hmulE (tx.1,p tx.2)
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    exact HSpace.hmulE.map_zero_left (p t)
  · intro t
    exact HSpace.hmulE.map_one_left (p t)
  · intro t s hs
    rcases hs with hs|hs
    · subst s
      exact ((congrArg (fun x => HSpace.hmulE (t, x)) p.source).trans
        ((HSpace.hmulE.prop t e (Set.mem_singleton e)).trans HSpace.hmul_e_e)).trans
        (combinePath p (Path.refl e)).source.symm
    · simp only [Set.mem_singleton_iff] at hs
      subst s
      exact ((congrArg (fun x => HSpace.hmulE (t, x)) p.target).trans
        ((HSpace.hmulE.prop t e (Set.mem_singleton e)).trans HSpace.hmul_e_e)).trans
        (combinePath p (Path.refl e)).target.symm

lemma combine_refl_left (p : Path e e) :
    (combinePath (Path.refl e) p).Homotopic p := by
  refine ⟨{ toFun := fun tx => HSpace.eHmul (tx.1,p tx.2)
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    exact HSpace.eHmul.map_zero_left (p t)
  · intro t
    exact HSpace.eHmul.map_one_left (p t)
  · intro t s hs
    rcases hs with hs|hs
    · subst s
      exact ((congrArg (fun x => HSpace.eHmul (t, x)) p.source).trans
        ((HSpace.eHmul.prop t e (Set.mem_singleton e)).trans HSpace.hmul_e_e)).trans
        (combinePath (Path.refl e) p).source.symm
    · simp only [Set.mem_singleton_iff] at hs
      subst s
      exact ((congrArg (fun x => HSpace.eHmul (t, x)) p.target).trans
        ((HSpace.eHmul.prop t e (Set.mem_singleton e)).trans HSpace.hmul_e_e)).trans
        (combinePath (Path.refl e) p).target.symm

lemma combine_one_right (p : FundamentalGroup X e) : combine p 1 = p := by
  induction p using loop_ind with | mk p =>
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.eq.mpr (combine_refl_right p)
lemma combine_one_left (p : FundamentalGroup X e) : combine 1 p = p := by
  induction p using loop_ind with | mk p =>
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.eq.mpr (combine_refl_left p)

lemma combine_interchange (a b c d : FundamentalGroup X e) :
    combine (a * b) (c * d) = combine a c * combine b d := by
  induction a using loop_ind with | mk a =>
  induction b using loop_ind with | mk b =>
  induction c using loop_ind with | mk c =>
  induction d using loop_ind with | mk d =>
  apply CategoryTheory.End.ext
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  simp only [Path.cast_coe,Path.map_coe,Function.comp_apply,
    Path.prod_coe,Path.trans_apply]
  split_ifs <;> rfl

/-- The group multiplication is the original fundamental-group multiplication. -/
@[instance_reducible] def commGroup : CommGroup (FundamentalGroup X e) :=
  EckmannHilton.commGroup
    (show EckmannHilton.IsUnital (@combine X _ _) 1 from
      { left_id := combine_one_left, right_id := combine_one_right }) combine_interchange

lemma combine_eq_mul (p q : FundamentalGroup X e) : combine p q = p * q := by
  have hh := combine_interchange p 1 1 q
  simpa only [mul_one,one_mul,combine_one_left,combine_one_right] using hh

end HyperbolicObstruction.HSpaceFundamental
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/HSpacePathObstruction.lean
section

namespace OAI

/-! The cellular obstruction and its exact change under edge corrections. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.HSpacePathObstruction
open Path.Homotopic
variable {Y : Type*} [TopologicalSpace Y] [HSpace Y]
local notation "e" => (HSpace.e : Y)
local notation "Q" => Path.Homotopic.Quotient.mk
local notation "m" => (HSpace.hmul : C(Y × Y,Y))

def pairToUnit {a b : Y} (p : Path a e) (q : Path b e) : Path (m (a,b)) e :=
  ((p.prod q).map (HSpace.hmul : C(Y × Y,Y)).continuous).cast rfl HSpace.hmul_e_e.symm

lemma pairToUnit_trans {a b : Y} (p : Path a e) (q : Path b e)
    (u v : Path e e) :
    pairToUnit (p.trans u) (q.trans v) =
      (pairToUnit p q).trans (HSpaceFundamental.combinePath u v) := by
  ext t
  simp only [pairToUnit,HSpaceFundamental.combinePath,Path.cast_coe,Path.map_coe,
    Function.comp_apply,Path.prod_coe,Path.trans_apply]
  split_ifs <;> rfl

def loopClass (p : Path e e) : FundamentalGroup Y e := FundamentalGroup.fromPath (Q p)

lemma loopClass_combine (u v : Path e e) :
    loopClass (HSpaceFundamental.combinePath u v) = loopClass u * loopClass v :=
  (HSpaceFundamental.combine_mk u v).symm.trans
    (HSpaceFundamental.combine_eq_mul (loopClass u) (loopClass v))

/-- Difference of two paths ending at the same basepoint. -/
def difference {a : Y} (p q : Path a e) : FundamentalGroup Y e := FundamentalGroup.fromPath (Q (p.symm.trans q))

lemma difference_eq_one_iff {a : Y} (p q : Path a e) :
    difference p q = 1 ↔ p.Homotopic q := by
  constructor
  · intro h
    have hh := congrArg (fun z => (Q p).trans (FundamentalGroup.toPath z)) h
    change (Q p).trans ((Q p).symm.trans (Q q)) = (Q p).trans (.refl e) at hh
    rw [←Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl] at hh
    exact Path.Homotopic.symm (Path.Homotopic.Quotient.eq.mp hh)
  · intro h
    apply CategoryTheory.End.ext
    change (Q p).symm.trans (Q q) = .refl e
    rw [←Path.Homotopic.Quotient.eq.mpr h,Path.Homotopic.Quotient.symm_trans]

lemma difference_trans {a : Y} (p q : Path a e) (u v : Path e e) :
    difference (p.trans u) (q.trans v) =
      loopClass v * difference p q * (loopClass u)⁻¹ := by
  apply CategoryTheory.End.ext
  change Q ((p.trans u).symm.trans (q.trans v)) =
    (Q u).symm.trans ((Q (p.symm.trans q)).trans (Q v))
  rw [Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

variable {a b c d : Y}
/-- Obstruction for a face joining the products of its opposite pairs. -/
def obstruction (F : Path (m (a,b)) (m (c,d)))
    (pa : Path a e) (pb : Path b e) (pc : Path c e) (pd : Path d e) :
    FundamentalGroup Y e := difference (pairToUnit pa pb) (F.trans (pairToUnit pc pd))

lemma correction (F : Path (m (a,b)) (m (c,d)))
    (pa : Path a e) (pb : Path b e) (pc : Path c e) (pd : Path d e)
    (ua ub uc ud : Path e e) :
    obstruction F (pa.trans ua) (pb.trans ub) (pc.trans uc) (pd.trans ud) =
      (loopClass uc * loopClass ud) * obstruction F pa pb pc pd *
        (loopClass ua * loopClass ub)⁻¹ := by
  unfold obstruction
  rw [pairToUnit_trans,pairToUnit_trans]
  have ha : Q (F.trans ((pairToUnit pc pd).trans (HSpaceFundamental.combinePath uc ud))) =
      Q ((F.trans (pairToUnit pc pd)).trans (HSpaceFundamental.combinePath uc ud)) := by
    simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.trans_assoc]
  have congr_right {x : Y} (p : Path x e) {q r : Path x e} (h : Q q = Q r) :
      difference p q = difference p r := by
    unfold difference
    rw [Path.Homotopic.Quotient.mk_trans, h, Path.Homotopic.Quotient.mk_trans]
  rw [congr_right _ ha, difference_trans,loopClass_combine,loopClass_combine]

/-- The face extends once the corrected obstruction is killed, with the actual
prescribed boundary paths retained. -/
lemma obstruction_vanishes_iff (F : Path (m (a,b)) (m (c,d)))
    (pa : Path a e) (pb : Path b e) (pc : Path c e) (pd : Path d e) :
    obstruction F pa pb pc pd = 1 ↔
      ((pairToUnit pa pb).trans (Path.refl e)).Homotopic (F.trans (pairToUnit pc pd)) := by
  rw [obstruction,difference_eq_one_iff]
  constructor
  · intro h
    exact (Path.Homotopic.trans_refl _).trans h
  · intro h
    exact (Path.Homotopic.trans_refl _).symm.trans h

end HyperbolicObstruction.HSpacePathObstruction
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/LoopSpaceReversal.lean
section

namespace OAI

/-! Reversing the spatial coordinate of an actual two-loop negates its genuine
fundamental class in the compact-open loop space. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.LoopSpaceReversal
variable {X : Type*} [TopologicalSpace X] (b : X)
local notation "e" => (Path.refl b)
local notation "Q" => Path.Homotopic.Quotient.mk

def reverse (u : Path e e) : Path e e :=
  (u.map Path.continuous_symm).cast Path.refl_symm.symm Path.refl_symm.symm

@[simp] lemma reverse_apply (u : Path e e) (t s : I) : reverse b u t s = u t (unitInterval.symm s) := rfl

/-- The cancellation homotopy is continuous jointly in both parameters and
in the loop itself. -/
def cancel (u : Path e e) : (Path.refl e).Homotopy
    (HSpaceFundamental.combinePath u (reverse b u)) where
  toFun tx := (Path.Homotopy.reflTransSymm (u tx.2)).eval tx.1
  continuous_toFun := Path.continuous_uncurry_iff.mp (by
    change Continuous (fun z : (I × I) × I =>
      u z.1.2 ⟨Path.Homotopy.reflTransSymmAux (z.1.1,z.2),
        Path.Homotopy.reflTransSymmAux_mem_I (z.1.1,z.2)⟩)
    exact (Path.continuous_uncurry_iff.mpr u.continuous).comp
      ((continuous_snd.comp continuous_fst).prodMk
        ((Path.Homotopy.continuous_reflTransSymmAux.comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).subtype_mk _)))
  map_zero_left := by intro t; ext s; simp [Path.Homotopy.reflTransSymm]
  map_one_left := by
    intro t
    change (Path.Homotopy.reflTransSymm (u t)).eval 1 = _
    rw [Path.Homotopy.eval_one]
    rfl
  prop' := by
    intro t s hs
    rcases hs with hs|hs
    · subst s; ext r; simp [Path.Homotopy.reflTransSymm]; rfl
    · simp only [Set.mem_singleton_iff] at hs
      subst s; ext r; simp [Path.Homotopy.reflTransSymm]; rfl

lemma reverse_class (u : Path e e) :
    HSpacePathObstruction.loopClass (reverse b u) = (HSpacePathObstruction.loopClass u)⁻¹ := by
  have hh := Path.Homotopic.Quotient.eq.mpr (Nonempty.intro (cancel b u))
  have hz : HSpacePathObstruction.loopClass u * HSpacePathObstruction.loopClass (reverse b u) = 1 := by
    rw [←HSpacePathObstruction.loopClass_combine]
    exact congrArg FundamentalGroup.fromPath hh.symm
  exact eq_inv_of_mul_eq_one_right hz

end HyperbolicObstruction.LoopSpaceReversal
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/IntegralCellularBoundary.lean
section

namespace OAI

section


/-!
Integral chains for a polygon incidence system, with all lifted edges independent.
This is the algebraic cellular boundary needed for the source's cycle producer.
It does not identify these chains with a topological homology theory.
-/
noncomputable section
namespace HyperbolicObstruction
namespace IntegralIncidence

variable {E V G C : Type*} [Group G]

/-- Formal dart reversal. Loop edges and parallel indexed edges remain distinct. -/
def reverse (e : E × Bool) : E × Bool := (e.1, !e.2)

@[simp] theorem reverse_reverse (e : E × Bool) : reverse (reverse e) = e := by
  rcases e with ⟨e,b⟩; cases b <;> rfl

variable (start : E × Bool → V) (voltage : E × Bool → G)

def liftedStart (e : G × (E × Bool)) : G × V := (e.1, start e.2)
def liftedReverse (e : G × (E × Bool)) : G × (E × Bool) :=
  (e.1 * voltage e.2, reverse e.2)

variable (hv : ∀ e, voltage (reverse e) = (voltage e)⁻¹)

include hv in
@[simp] theorem liftedReverse_reverse (e : G × (E × Bool)) :
    liftedReverse voltage (liftedReverse voltage e) = e := by
  apply Prod.ext
  · simp [liftedReverse, hv]
  · exact reverse_reverse e.2

/-- Signed contribution of a lifted dart to the free integral edge module.
A negative dart is indexed at the start of its *positive* reverse. -/
def edgeChain (e : G × (E × Bool)) : (G × E) →₀ ℤ :=
  if e.2.2 then Finsupp.single (e.1,e.2.1) 1
  else -Finsupp.single (e.1 * voltage e.2,e.2.1) 1

include hv in
@[simp] theorem edgeChain_reverse (e : G × (E × Bool)) :
    edgeChain voltage (liftedReverse voltage e) = -edgeChain voltage e := by
  rcases e with ⟨g,e,b⟩
  have ht : voltage (e,false) = (voltage (e,true))⁻¹ := hv (e,true)
  cases b <;> simp [edgeChain,liftedReverse,reverse,ht]

/-- The boundary of a positive lifted edge. -/
def edgeBoundary (e : G × E) : (G × V) →₀ ℤ :=
  Finsupp.single (e.1 * voltage (e.2,true),start (e.2,false)) 1 -
    Finsupp.single (e.1,start (e.2,true)) 1

def d₁ : ((G × E) →₀ ℤ) →ₗ[ℤ] ((G × V) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (edgeBoundary start voltage)

include hv in
lemma boundary_edgeChain (e : G × (E × Bool)) :
    d₁ start voltage (edgeChain voltage e) =
      Finsupp.single (liftedStart start (liftedReverse voltage e)) 1 -
        Finsupp.single (liftedStart start e) 1 := by
  rcases e with ⟨g,e,b⟩
  have hf : voltage (e,true) = (voltage (e,false))⁻¹ := hv (e,false)
  cases b <;>
    simp [d₁,edgeChain,edgeBoundary,liftedStart,liftedReverse,reverse,hf]

/-- An indexed polygonal attaching system, before topological realization. -/
structure Polygons (E V C : Type*) where
  start : E × Bool → V
  size : C → ℕ
  positive : ∀ c, 0 < size c
  side : (c : C) → Fin (size c) → E × Bool
  closed : ∀ c i, start (side c (finRotate _ i)) = start (reverse (side c i))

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


end IntegralIncidence
end HyperbolicObstruction
end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Polygons.lean
section

namespace OAI

section
noncomputable section
namespace HyperbolicObstruction
namespace IntegralIncidence
variable {E V G C : Type*} [Group G]
variable (start : E × Bool → V) (voltage : E × Bool → G)
variable (hv : ∀ e, voltage (reverse e) = (voltage e)⁻¹)

namespace Polygons
variable (B : Polygons E V C)

/-- Basing a lift at the first boundary vertex fixes every corner lift. -/
def offset (c : C) (i : Fin (B.size c)) : G :=
  ((List.ofFn (fun j => voltage (B.side c j))).take i.val).prod

def liftedSide (c : G × C) (i : Fin (B.size c.2)) : G × (E × Bool) :=
  (c.1 * B.offset voltage c.2 i, B.side c.2 i)

def faceBoundary (c : G × C) : (G × E) →₀ ℤ :=
  ∑ i, edgeChain voltage (B.liftedSide voltage c i)

def d₂ : ((G × C) →₀ ℤ) →ₗ[ℤ] ((G × E) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (B.faceBoundary voltage)

variable (hc : ∀ c, (List.ofFn (fun i => voltage (B.side c i))).prod = 1)

include hc in
lemma offset_next (c : C) (i : Fin (B.size c)) :
    B.offset voltage c (finRotate _ i) = B.offset voltage c i * voltage (B.side c i) :=
  group_prefix_rotate _ (hc c) i

include hc in
lemma liftedSide_closed (c : G × C) (i : Fin (B.size c.2)) :
    liftedStart B.start (B.liftedSide voltage c (finRotate _ i)) =
      liftedStart B.start (liftedReverse voltage (B.liftedSide voltage c i)) := by
  apply Prod.ext
  · exact (congrArg (c.1 * ·) (B.offset_next voltage hc c.2 i)).trans
      (mul_assoc _ _ _).symm
  · exact B.closed c.2 i

include hv hc in
lemma boundary_faceBoundary (c : G × C) :
    d₁ B.start voltage (B.faceBoundary voltage c) = 0 := by
  simp only [faceBoundary,map_sum,boundary_edgeChain _ _ hv]
  have he (i : Fin (B.size c.2)) := B.liftedSide_closed voltage hc c i
  simp_rw [← he]
  rw [Finset.sum_sub_distrib]
  have hsum := Equiv.sum_comp (finRotate (B.size c.2))
    (fun i => Finsupp.single (liftedStart B.start (B.liftedSide voltage c i)) (1 : ℤ))
  rw [hsum,sub_self]

include hv hc in
/-- The independently indexed lifted integral incidence is a chain complex. -/
theorem boundary_boundary (z : (G × C) →₀ ℤ) :
    d₁ B.start voltage (B.d₂ voltage z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single c a =>
      simp only [d₂,Finsupp.linearCombination_single,map_smul]
      rw [B.boundary_faceBoundary voltage hv hc,smul_zero]

include hv hc in
lemma d₁_comp_d₂ : (d₁ B.start voltage).comp (B.d₂ voltage) = 0 := by
  apply LinearMap.ext
  intro z
  exact B.boundary_boundary voltage hv hc z

end Polygons
end IntegralIncidence
end HyperbolicObstruction
end
end

section

end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/TriangleSquare.lean
section

namespace OAI

section


/-! A literal closed triangle is the compact quotient of a square collapsing
only its upper edge. Continuous face homotopies therefore descend with their
three prescribed edge tracks. -/
noncomputable section
open scoped Topology unitInterval
open Topology
namespace HyperbolicObstruction.TriangleSquare
abbrev Triangle := { coords : Fin 3 → ℝ | (∀ index, 0 ≤ coords index) ∧ ∑ index, coords index = 1 }

lemma sum_coords (z : Triangle) : z.val 0 + z.val 1 + z.val 2 = 1 := by
  simpa [Fin.sum_univ_succ,add_assoc] using z.property.2
lemma coord_le_one (z : Triangle) (i : Fin 3) : z.val i ≤ 1 := by
  have h := sum_coords z
  have h0 := z.property.1 0
  have h1 := z.property.1 1
  have h2 := z.property.1 2
  fin_cases i <;> dsimp <;> linarith

instance : CompactSpace Triangle := by
  refine isCompact_iff_compactSpace.mp
    (IsCompact.of_isClosed_subset
      (isCompact_Icc : IsCompact (Set.Icc (0 : Fin 3 → ℝ) 1)) ?_ ?_)
  · change IsClosed ({ coords : Fin 3 → ℝ | ∀ index, 0 ≤ coords index } ∩
      { coords | ∑ index, coords index = 1 })
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      exact isClosed_iInter (fun index => isClosed_le continuous_const (continuous_apply index))
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro coords property
    exact ⟨property.1, fun index => coord_le_one ⟨coords, property⟩ index⟩

def quotient : C(I × I,Triangle) where
  toFun z := ⟨![(1-(z.2:ℝ))*(1-(z.1:ℝ)),(1-(z.2:ℝ))*(z.1:ℝ),(z.2:ℝ)],by
    constructor
    · intro i; fin_cases i <;> dsimp
      · exact mul_nonneg (sub_nonneg.mpr z.2.property.2) (sub_nonneg.mpr z.1.property.2)
      · exact mul_nonneg (sub_nonneg.mpr z.2.property.2) z.1.property.1
      · exact z.2.property.1
    · simp [Fin.sum_univ_succ]; ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

@[simp] lemma quotient_zero (x : I) : (quotient (x,0)).val = ![1-(x:ℝ),(x:ℝ),0] := by
  ext i; fin_cases i <;> simp [quotient]
@[simp] lemma quotient_left (y : I) : (quotient (0,y)).val = ![1-(y:ℝ),0,(y:ℝ)] := by
  ext i; fin_cases i <;> simp [quotient]
@[simp] lemma quotient_right (y : I) : (quotient (1,y)).val = ![0,1-(y:ℝ),(y:ℝ)] := by
  ext i; fin_cases i <;> simp [quotient]
@[simp] lemma quotient_one (x : I) : quotient (x,1) = quotient (0,1) := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [quotient]

lemma quotient_surjective : Function.Surjective quotient := by
  intro z
  let y : I := ⟨z.val 2,z.property.1 2,coord_le_one z 2⟩
  have hs := sum_coords z
  by_cases hy : z.val 2 = 1
  · have hz0 : z.val 0 = 0 := by linarith [z.property.1 0,z.property.1 1]
    have hz1 : z.val 1 = 0 := by linarith [z.property.1 0,z.property.1 1]
    refine ⟨(0,1),?_⟩
    apply Subtype.ext; ext i; fin_cases i <;> simp [quotient,hz0,hz1,hy]
  · have hp : 0 < 1-z.val 2 := sub_pos.mpr (lt_of_le_of_ne (coord_le_one z 2) hy)
    let x : I := ⟨z.val 1/(1-z.val 2),div_nonneg (z.property.1 1) hp.le,
      (div_le_one hp).mpr (by linarith [z.property.1 0])⟩
    have hx : (1-z.val 2)*(x:ℝ) = z.val 1 := by
      dsimp [x]; field_simp
    refine ⟨(x,y),?_⟩
    apply Subtype.ext
    ext i; fin_cases i <;> dsimp [quotient,y]
    · nlinarith
    · exact hx

lemma quotient_fiber {z z' : I × I} (h : quotient z = quotient z') :
    z.2 = z'.2 ∧ (z.1 = z'.1 ∨ z.2 = 1) := by
  have hy : z.2 = z'.2 := Subtype.ext (congrArg (fun p : Triangle => p.val 2) h)
  refine ⟨hy,?_⟩
  by_cases h1 : z.2 = 1
  · exact Or.inr h1
  left
  have hh := congrArg (fun p : Triangle => p.val 1) h
  change (1-(z.2:ℝ))*(z.1:ℝ) = (1-(z'.2:ℝ))*(z'.1:ℝ) at hh
  rw [←hy] at hh
  apply Subtype.ext
  exact (mul_left_cancel₀ (by intro he; exact h1 (Subtype.ext (by change (z.2:ℝ) = 1; linarith)))) hh

lemma quotient_isQuotientMap : IsQuotientMap quotient :=
  quotient.continuous.isClosedMap.isQuotientMap quotient.continuous quotient_surjective

variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
def paramQuotient : C(T × (I × I),T × Triangle) := (ContinuousMap.id T).prodMap quotient
lemma paramQuotient_surjective : Function.Surjective (paramQuotient (T := T)) := by
  rintro ⟨t,z⟩
  obtain ⟨w,rfl⟩ := quotient_surjective z
  exact ⟨(t,w),rfl⟩
lemma paramQuotient_isQuotientMap [CompactSpace T] [T2Space T] :
    IsQuotientMap (paramQuotient (T := T)) :=
  paramQuotient.continuous.isClosedMap.isQuotientMap paramQuotient.continuous paramQuotient_surjective

variable (F : C(T × (I × I),X)) (ht : ∀ t x, F (t,(x,1)) = F (t,(0,1)))
include ht in
lemma fiber_constant (t : T) {z z' : I × I} (h : quotient z = quotient z') : F (t,z) = F (t,z') := by
  obtain ⟨hy,hx|h1⟩ := quotient_fiber h
  · exact congrArg F (Prod.ext rfl (Prod.ext hx hy))
  · have h1' : z'.2 = 1 := hy.symm.trans h1
    calc F (t,z) = F (t,(z.1,1)) := by rw [←h1]
         _ = F (t,(0,1)) := ht _ _
         _ = F (t,(z'.1,1)) := (ht _ _).symm
         _ = F (t,z') := by rw [←h1']

variable [CompactSpace T] [T2Space T]

def descend : C(T × Triangle,X) where
  toFun tz := F (tz.1,(quotient_surjective tz.2).choose)
  continuous_toFun := by
    apply paramQuotient_isQuotientMap.continuous_iff.mpr
    convert F.continuous using 1
    funext tz
    exact fiber_constant F ht tz.1 (quotient_surjective (quotient tz.2)).choose_spec

@[simp] lemma descend_quotient (t : T) (z : I × I) : descend F ht (t,quotient z) = F (t,z) :=
  fiber_constant F ht t (quotient_surjective (quotient z)).choose_spec

end HyperbolicObstruction.TriangleSquare
end
end

section

end

end OAI

end

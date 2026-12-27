-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.ClosedCoverGluing
import OAI.Geometry.HyperbolicGroups.TriangleSquare
import OAI.Geometry.HyperbolicGroups.TriangleSquareFurther

-- OAI/Geometry/HyperbolicGroups/VoltageTriangles.lean
section

namespace OAI

/-! Exact triangular coordinates in the independent lifted cells. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

omit [Fintype V] in
lemma triangle_image (a b c : V) : Finset.univ.image ![a,b,c] = {a,b,c} := by
  ext j
  simp [Fin.exists_fin_succ,eq_comm]

variable {v}
def trianglePoint {a b c : V} (h : {a,b,c} ∈ K.faces) : C(Triangle,closedFace (K := K) {a,b,c}) := by
  let f : C(Triangle,simplex {a,b,c}) :=
    ⟨fun z => ⟨barycentric ![a,b,c] z, by
      have hz := barycentric_mem ![a,b,c] z
      rw [triangle_image] at hz
      exact hz⟩, by
      apply Continuous.subtype_mk
      exact (barycentric_continuous ![a,b,c]).comp continuous_subtype_val⟩
  exact (⟨closedSimplexHomeomorph K h,(closedSimplexHomeomorph K h).continuous⟩ : C(simplex {a,b,c},closedFace (K := K) {a,b,c})).comp f

lemma trianglePoint_bottom {a b c : V} (h : {a,b,c} ∈ K.faces) (s : I) :
    (trianglePoint h (quotient (s,0))).val =
      edgePath K (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) s := by
  apply Subtype.ext
  funext j
  change barycentric ![a,b,c] (quotient (s,0)).val j =
    (AffineMap.lineMap (vertex K a).val (vertex K b).val (s:ℝ)) j
  rw [quotient_zero]
  simp [barycentric,Fin.sum_univ_succ,AffineMap.lineMap_apply_module,vertex,Pi.single_apply,eq_comm]

lemma trianglePoint_left {a b c : V} (h : {a,b,c} ∈ K.faces) (s : I) :
    (trianglePoint h (quotient (0,s))).val =
      edgePath K (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) s := by
  apply Subtype.ext
  funext j
  change barycentric ![a,b,c] (quotient (0,s)).val j =
    (AffineMap.lineMap (vertex K a).val (vertex K c).val (s:ℝ)) j
  rw [quotient_left]
  simp [barycentric,Fin.sum_univ_succ,AffineMap.lineMap_apply_module,vertex,Pi.single_apply,eq_comm]

lemma trianglePoint_right {a b c : V} (h : {a,b,c} ∈ K.faces) (s : I) :
    (trianglePoint h (quotient (1,s))).val =
      edgePath K (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) s := by
  apply Subtype.ext
  funext j
  change barycentric ![a,b,c] (quotient (1,s)).val j =
    (AffineMap.lineMap (vertex K b).val (vertex K c).val (s:ℝ)) j
  rw [quotient_right]
  simp [barycentric,Fin.sum_univ_succ,AffineMap.lineMap_apply_module,vertex,Pi.single_apply,eq_comm]

variable (v)
def triangleLift {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) : C(Triangle,v.TotalSpace) :=
  (v.faceLift h (a:=a) (by simp) g).comp (trianglePoint h)

lemma triangleLift_bottom {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) (s : I) :
    v.triangleLift h g (quotient (s,0)) =
      v.edgeLift (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g s := by
  change v.inChart a _ g = v.inChart a _ g
  rw [trianglePoint_bottom]
  rfl
lemma triangleLift_left {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) (s : I) :
    v.triangleLift h g (quotient (0,s)) =
      v.edgeLift (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g s := by
  change v.inChart a _ g = v.inChart a _ g
  rw [trianglePoint_left]
  rfl
lemma triangleLift_right {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) (s : I) :
    v.triangleLift h g (quotient (1,s)) =
      v.edgeLift (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) s := by
  rw [edgeLift_apply,←trianglePoint_right h]
  exact (v.inChart_change_face h (a:=a) (b:=b) (by simp) (by simp) (trianglePoint h (quotient (1,s))) g).symm

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/TriangleCoordinates.lean
section

namespace OAI

/-! Actual simplex coordinates and exact boundary decomposition. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}

omit [Fintype V] [DecidableEq V] in
lemma three_injective {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a,b,c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

def triangleCoordinates {a b c : V} (h : {a,b,c} ∈ K.faces)
    (he : Function.Injective ![a,b,c]) : Triangle ≃ₜ closedFace (K := K) {a,b,c} :=
  (simplexCoordinates he).trans
    ((Homeomorph.setCongr (congrArg simplex (triangle_image a b c))).trans
      (closedSimplexHomeomorph K h))

lemma triangleCoordinates_apply {a b c : V} (h : {a,b,c} ∈ K.faces)
    (he : Function.Injective ![a,b,c]) (z : Triangle) :
    triangleCoordinates h he z = trianglePoint h z := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

lemma trianglePoint_surjective {a b c : V} (h : {a,b,c} ∈ K.faces)
    (he : Function.Injective ![a,b,c]) : Function.Surjective (trianglePoint h) := by
  intro x
  obtain ⟨z,hz⟩ := (triangleCoordinates h he).surjective x
  exact ⟨z,(triangleCoordinates_apply h he z).symm.trans hz⟩

lemma trianglePoint_coordinate {a b c : V} (h : {a,b,c} ∈ K.faces)
    (he : Function.Injective ![a,b,c]) (z : Triangle) (i : Fin 3) :
    (trianglePoint h z).val.val (![a,b,c] i) = z.val i :=
  barycentric_at he z i

end HyperbolicObstruction.FinitePolyhedron.Voltage

end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/TriangleEdgeIntersection.lean
section

namespace OAI

/-! A nondegenerate triangular simplex meets every edge in its boundary. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}

lemma triangle_boundary_of_edge {a b c d e : V} (h : {a,b,c} ∈ K.faces)
    (hi : Function.Injective ![a,b,c]) (h' : {d,e} ∈ K.faces)
    (z : Triangle) (r : I) (he : (trianglePoint h z).val = edgePath K h' r) :
    (∃ s, z = quotient (s,0)) ∨ (∃ s, z = quotient (0,s)) ∨ (∃ s, z = quotient (1,s)) := by
  have hab : a ≠ b := by intro hh; have := hi (a₁:=0) (a₂:=1) hh; exact (by decide : (0:Fin 3) ≠ 1) this
  have hac : a ≠ c := by intro hh; have := hi (a₁:=0) (a₂:=2) hh; exact (by decide : (0:Fin 3) ≠ 2) this
  have hbc : b ≠ c := by intro hh; have := hi (a₁:=1) (a₂:=2) hh; exact (by decide : (1:Fin 3) ≠ 2) this
  have hn : ¬ ({a,b,c} : Finset V) ⊆ {d,e} := by
    intro hs
    have hc := Finset.card_le_card hs
    have hc' := Finset.card_le_two (a:=d) (b:=e)
    have h3 : ({a,b,c} : Finset V).card = 3 := by simp [hab,hac,hbc]
    omega
  obtain ⟨j,hj,hjn⟩ := Finset.not_subset.mp hn
  have hz (i : Fin 3) (hij : ![a,b,c] i = j) : z.val i = 0 := by
    rw [←trianglePoint_coordinate h hi z i,hij]
    have hh := congrArg (fun x : Carrier K => x.val j) he
    rw [edgePath_coordinate] at hh
    have hd : j ≠ d := fun h => hjn (by simp [h])
    have he : j ≠ e := fun h => hjn (by simp [h])
    simpa [hd,he] using hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · exact Or.inr (Or.inr ⟨_,eq_right_of_zero z (hz 0 rfl)⟩)
  · exact Or.inr (Or.inl ⟨_,eq_left_of_zero z (hz 1 rfl)⟩)
  · exact Or.inl ⟨_,eq_bottom_of_zero z (hz 2 rfl)⟩

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/VoltageFacePrisms.lean
section

namespace OAI

/-! Constructions of the actual face-prism input: every edge, and every
nondegenerate triangle with a literal three-sided contracting prism. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}
  {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (v : Voltage K G) (z : v.TotalSpace) (E : v.EdgePrisms z)

variable {a b : V} (h : {a,b} ∈ K.faces)
def edgeFacePrism : v.FacePrism z E {a,b} h where
  anchor := a
  mem_anchor := by simp
  H g := (E.H h g).comp ⟨fun tx => (tx.1,edgeParameter tx.2),
    continuous_fst.prodMk ((edgeParameter_continuous a b).comp continuous_snd)⟩
  initial g x := by
    change E.H h g (0,edgeParameter x) = _
    rw [E.initial]
    change v.faceLift h (a := a) (by simp) g (edgePoint h (edgeParameter x)) = _
    rw [edgePoint_parameter]
  final g x := E.final h g (edgeParameter x)
  edge h' g k t r x he := by
    apply E.agree
    change v.faceLift h (a := a) (by simp) g (edgePoint h (edgeParameter x)) = _
    rw [edgePoint_parameter]
    exact he

variable {c : V} (ht : {a,b,c} ∈ K.faces) (hi : Function.Injective ![a,b,c])
variable (H : G → C(I × Triangle,v.TotalSpace))
  (h0 : ∀ g p, H g (0,p) = v.triangleLift ht g p)
  (h1 : ∀ g p, H g (1,p) = z)
  (hb : ∀ g t r, H g (t,quotient (r,0)) = E.H (edge_of_subset K ht (by simp) (by simp) : {a,b} ∈ K.faces) g (t,r))
  (hl : ∀ g t r, H g (t,quotient (0,r)) = E.H (edge_of_subset K ht (by simp) (by simp) : {a,c} ∈ K.faces) g (t,r))
  (hr : ∀ g t r, H g (t,quotient (1,r)) = E.H (edge_of_subset K ht (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) (t,r))

lemma triangleCoordinates_symm_point (x : closedFace (K := K) {a,b,c}) :
    trianglePoint ht ((triangleCoordinates ht hi).symm x) = x := by
  rw [←triangleCoordinates_apply ht hi,(triangleCoordinates ht hi).apply_symm_apply]

include hi hb hl hr in
lemma trianglePrism_edge_agree {d e : V} (h' : {d,e} ∈ K.faces) (g k : G) (t r : I)
    (p : Triangle) (he : v.triangleLift ht g p = v.edgeLift h' k r) :
    H g (t,p) = E.H h' k (t,r) := by
  have hp : (trianglePoint ht p).val = edgePath K h' r := congrArg v.proj he
  rcases triangle_boundary_of_edge ht hi h' p r hp with ⟨s,rfl⟩|⟨s,rfl⟩|⟨s,rfl⟩
  · rw [hb]
    apply E.agree
    exact (v.triangleLift_bottom ht g s).symm.trans he
  · rw [hl]
    apply E.agree
    exact (v.triangleLift_left ht g s).symm.trans he
  · rw [hr]
    apply E.agree
    exact (v.triangleLift_right ht g s).symm.trans he

def triangleFacePrism : v.FacePrism z E {a,b,c} ht where
  anchor := a
  mem_anchor := by simp
  H g := (H g).comp ((ContinuousMap.id I).prodMap
    ⟨(triangleCoordinates ht hi).symm,(triangleCoordinates ht hi).symm.continuous⟩)
  initial g x := by
    change H g (0,(triangleCoordinates ht hi).symm x) = _
    rw [h0]
    change v.faceLift ht (a := a) (by simp) g (trianglePoint ht ((triangleCoordinates ht hi).symm x)) = _
    rw [triangleCoordinates_symm_point ht hi]
  final g x := h1 g ((triangleCoordinates ht hi).symm x)
  edge h' g k t r x he := by
    apply v.trianglePrism_edge_agree z E ht hi H hb hl hr
    change v.faceLift ht (a := a) (by simp) g (trianglePoint ht ((triangleCoordinates ht hi).symm x)) = _
    rw [triangleCoordinates_symm_point ht hi]
    exact he

variable (hd : ∀ s ∈ K.faces, s.card ≤ 3)
  (hf : ∀ s (hs : s ∈ K.faces), s.card = 3 → Nonempty (v.FacePrism z E s hs))
include hd hf in
lemma facePrism_exists (s : Finset V) (hs : s ∈ K.faces) : Nonempty (v.FacePrism z E s hs) := by
  by_cases hc : s.card ≤ 2
  · obtain ⟨a,b,rfl⟩ := nonempty_pair_of_card_le_two (K.isRelLowerSet_faces hs).1 hc
    exact ⟨v.edgeFacePrism z E hs⟩
  · exact hf s hs (by have := hd s hs; omega)

def fromTrianglePrisms : C(I × v.TotalSpace,v.TotalSpace) :=
  v.contraction z E (fun s hs => Classical.choice (v.facePrism_exists z E hd hf s hs)) hd

lemma fromTrianglePrisms_initial (e : v.TotalSpace) : v.fromTrianglePrisms z E hd hf (0,e) = e :=
  v.contraction_initial z E _ hd e
lemma fromTrianglePrisms_final (e : v.TotalSpace) : v.fromTrianglePrisms z E hd hf (1,e) = z :=
  v.contraction_final z E _ hd e

lemma fromTrianglePrisms_edge {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t r : I) :
    v.fromTrianglePrisms z E hd hf (t,v.edgeLift h g r) = E.H h g (t,r) :=
  v.contraction_edge z E _ hd h g t r

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PolygonTriangles.lean
section

namespace OAI

/-! Literal ordered collar triangles and exhaustivity of their two-dimensional
faces. No uniqueness of polygon vertices is presumed. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
open FinitePolyhedron FinitePolyhedron.Voltage
variable {V E C : Type*}
  [DecidableEq V] [DecidableEq E] [DecidableEq C] (P : Data V E C)

def collarB (q : P.Position) (j : Fin 3) : P.Vertex :=
  if j.val = 0 then P.base q else P.outer (P.next q)
def collarC (q : P.Position) (j : Fin 3) : P.Vertex :=
  if j.val = 2 then P.apex q.1 else P.base (P.next q)
lemma collarFace_eq (q : P.Position) (j : Fin 3) :
    P.collarFace q j = {P.outer q,P.collarB q j,P.collarC q j} := by
  fin_cases j <;> simp [collarFace,collarB,collarC]
lemma collar_mem (q : P.Position) (j : Fin 3) :
    {P.outer q,P.collarB q j,P.collarC q j} ∈ P.complex.faces := by
  rw [←P.collarFace_eq]
  exact P.facet_face (.inr (q,j))
omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
lemma collar_injective (q : P.Position) (j : Fin 3) :
    Function.Injective ![P.outer q,P.collarB q j,P.collarC q j] := by
  obtain ⟨a,ha⟩ := P.base_graph q
  obtain ⟨b,hb⟩ := P.base_graph (P.next q)
  have hn := P.base_ne_next q
  have hq := P.next_ne q
  fin_cases j <;> simp only [collarB,collarC]
  all_goals apply three_injective
  all_goals first
    | assumption
    | solve | simp [ha,hb,outer,apex,graph]
    | simpa [outer,eq_comm] using hq

lemma three_face_collar {s : Finset P.Vertex} (hs : s ∈ P.complex.faces) (hc : s.card = 3) :
    ∃ q j, s = P.collarFace q j := by
  rcases hs.2 with hh|⟨f,hf⟩
  · omega
  · cases f with
    | inl e =>
      have hh := Finset.card_le_card hf
      have he : (P.facet (.inl e)).card ≤ 2 := by
        dsimp [facet,graphFace]; split_ifs <;> exact Finset.card_le_two
      omega
    | inr q =>
      refine ⟨q.1,q.2,Finset.eq_of_subset_of_card_le hf ?_⟩
      exact (P.simplex_card_le_three (P.facet_face (.inr q))).trans (by omega)

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/CubicalHomotopyExtension.lean
section

namespace OAI

section


/-! Explicit prism retraction proving the cubical homotopy extension geometry.
All maps use the actual interval and product/subspace topologies. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.CubicalHomotopyExtension
attribute [local instance] Classical.propDecidable
variable {N : Type*} [Fintype N]

def radius (x : N → I) : ℝ := 2 * ‖fun i => (x i : ℝ) - 1 / 2‖

lemma radius_continuous : Continuous (radius (N := N)) := by
  unfold radius
  fun_prop

lemma radius_nonneg (x : N → I) : 0 ≤ radius x := by
  unfold radius; positivity

lemma radius_le_one (x : N → I) : radius x ≤ 1 := by
  have hn : ‖fun i => (x i : ℝ) - 1 / 2‖ ≤ (1 / 2 : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(x i).property.1,(x i).property.2]
  unfold radius
  linarith

lemma coord_le_radius (x : N → I) (i : N) : |(x i : ℝ) - 1/2| ≤ radius x / 2 := by
  have := norm_le_pi_norm (fun j => (x j : ℝ) - 1/2) i
  simpa [Real.norm_eq_abs,radius] using this

lemma radius_eq_one_iff (x : N → I) : radius x = 1 ↔ x ∈ Cube.boundary N := by
  constructor
  · intro h
    by_contra hx
    have hi : ∀ i, (0 : ℝ) < x i ∧ (x i : ℝ) < 1 := by
      intro i
      have h0 : x i ≠ 0 := fun h0 => hx ⟨i,Or.inl h0⟩
      have h1 : x i ≠ 1 := fun h1 => hx ⟨i,Or.inr h1⟩
      exact ⟨lt_of_le_of_ne (x i).property.1 (fun he => h0 (Subtype.ext he.symm)),
        lt_of_le_of_ne (x i).property.2 (fun he => h1 (Subtype.ext he))⟩
    have hn : ‖fun i => (x i : ℝ) - 1/2‖ < (1/2 : ℝ) := by
      rw [pi_norm_lt_iff (by norm_num)]
      intro i
      rw [Real.norm_eq_abs,abs_lt]
      constructor <;> linarith [(hi i).1,(hi i).2]
    unfold radius at h
    linarith
  · rintro ⟨i,hi|hi⟩
    · have hc := coord_le_radius x i
      rw [hi] at hc
      norm_num at hc
      exact le_antisymm (radius_le_one x) (by linarith)
    · have hc := coord_le_radius x i
      rw [hi] at hc
      norm_num at hc
      exact le_antisymm (radius_le_one x) (by linarith)

def denominator (tx : I × (N → I)) : ℝ := max (1 - (tx.1 : ℝ) / 2) (radius tx.2)

lemma denominator_ge_half (tx : I × (N → I)) : (1/2 : ℝ) ≤ denominator tx := by
  have := le_max_left (1 - (tx.1 : ℝ) / 2) (radius tx.2)
  unfold denominator
  linarith [tx.1.property.2]

lemma denominator_pos (tx : I × (N → I)) : 0 < denominator tx :=
  (by norm_num : (0 : ℝ) < 1/2).trans_le (denominator_ge_half tx)

lemma denominator_le_one (tx : I × (N → I)) : denominator tx ≤ 1 := by
  apply max_le
  · linarith [tx.1.property.1]
  · exact radius_le_one tx.2

lemma denominator_continuous : Continuous (denominator (N := N)) := by
  unfold denominator
  exact (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)).max
    (radius_continuous.comp continuous_snd)

def retractTime (tx : I × (N → I)) : I :=
  ⟨2 - (2 - (tx.1 : ℝ)) / denominator tx, by
    have hp := denominator_pos tx
    have hl := le_max_left (1 - (tx.1 : ℝ) / 2) (radius tx.2)
    have hu := denominator_le_one tx
    have hdiv0 : (2 - (tx.1 : ℝ)) / denominator tx ≤ 2 :=
      (div_le_iff₀ hp).mpr (by dsimp [denominator]; linarith)
    have hdiv1 : 1 ≤ (2 - (tx.1 : ℝ)) / denominator tx :=
      (le_div_iff₀ hp).mpr (by linarith [tx.1.property.2])
    constructor <;> linarith⟩

def retractCube (tx : I × (N → I)) : N → I := fun i =>
  ⟨1/2 + ((tx.2 i : ℝ) - 1/2) / denominator tx, by
    have hp := denominator_pos tx
    have hc := coord_le_radius tx.2 i
    have hd : radius tx.2 ≤ denominator tx := le_max_right _ _
    have hi := abs_le.mp hc
    have hdiv0 : -(1/2 : ℝ) ≤ ((tx.2 i : ℝ) - 1/2) / denominator tx :=
      (le_div_iff₀ hp).mpr (by linarith [hi.1])
    have hdiv1 : ((tx.2 i : ℝ) - 1/2) / denominator tx ≤ (1/2 : ℝ) :=
      (div_le_iff₀ hp).mpr (by linarith [hi.2])
    constructor <;> linarith⟩

lemma retractTime_continuous : Continuous (retractTime (N := N)) := by
  apply Continuous.subtype_mk
  exact continuous_const.sub ((continuous_const.sub
    (continuous_subtype_val.comp continuous_fst)).div denominator_continuous
    (fun tx => (denominator_pos tx).ne'))

lemma retractCube_continuous : Continuous (retractCube (N := N)) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  exact continuous_const.add (((continuous_subtype_val.comp
    ((continuous_apply i).comp continuous_snd)).sub continuous_const).div denominator_continuous
    (fun tx => (denominator_pos tx).ne'))

lemma radius_retractCube (tx : I × (N → I)) :
    radius (retractCube tx) = radius tx.2 / denominator tx := by
  have he : (fun i => (retractCube tx i : ℝ) - 1/2) =
      (denominator tx)⁻¹ • (fun i => (tx.2 i : ℝ) - 1/2) := by
    funext i
    dsimp [retractCube]
    ring
  rw [radius,he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (denominator_pos tx))]
  unfold radius
  ring

/-- The bottom of the prism together with all its vertical sides. -/
def bottomSides : Set (I × (N → I)) := {tx | tx.1 = 0 ∨ tx.2 ∈ Cube.boundary N}

lemma retraction_mem (tx : I × (N → I)) : (retractTime tx,retractCube tx) ∈ bottomSides := by
  by_cases h : radius tx.2 ≤ 1 - (tx.1 : ℝ) / 2
  · left
    apply Subtype.ext
    change 2 - (2 - (tx.1 : ℝ)) / denominator tx = 0
    have hd : denominator tx = 1 - (tx.1 : ℝ) / 2 := max_eq_left h
    have hn : denominator tx ≠ 0 := (denominator_pos tx).ne'
    field_simp
    rw [hd]
    ring
  · right
    apply (radius_eq_one_iff _).mp
    rw [radius_retractCube]
    have hd : denominator tx = radius tx.2 := max_eq_right (le_of_not_ge h)
    rw [←hd]
    exact div_self (denominator_pos tx).ne'

/-- Literal continuous retraction of the prism to bottom and sides. -/
def retraction : C(I × (N → I),bottomSides (N := N)) where
  toFun tx := ⟨(retractTime tx,retractCube tx),retraction_mem tx⟩
  continuous_toFun := (retractTime_continuous.prodMk retractCube_continuous).subtype_mk _

lemma denominator_eq_one {tx : I × (N → I)} (h : tx ∈ bottomSides) : denominator tx = 1 := by
  rcases h with h|h
  · unfold denominator
    rw [h]
    simpa using max_eq_left (radius_le_one tx.2)
  · unfold denominator
    rw [(radius_eq_one_iff _).mpr h]
    apply max_eq_right
    linarith [tx.1.property.1]

lemma retraction_fixed {tx : I × (N → I)} (h : tx ∈ bottomSides) : (retraction tx).val = tx := by
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - (tx.1 : ℝ)) / denominator tx = (tx.1 : ℝ)
    rw [denominator_eq_one h]
    ring
  · funext i
    apply Subtype.ext
    change 1/2 + ((tx.2 i : ℝ) - 1/2) / denominator tx = (tx.2 i : ℝ)
    rw [denominator_eq_one h]
    ring

variable {X : Type*} [TopologicalSpace X]

lemma boundary_isClosed : IsClosed (Cube.boundary N) := by
  have he : Cube.boundary N = radius ⁻¹' ({1} : Set ℝ) := by
    ext x
    exact (radius_eq_one_iff x).symm
  rw [he]
  exact isClosed_singleton.preimage radius_continuous

/-- Glue the prescribed initial map and boundary homotopy on the closed
bottom-and-sides subspace. -/
def sideGlueRaw (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (tx : I × (N → I)) : X :=
  if hx : tx.2 ∈ Cube.boundary N then H (tx.1,⟨tx.2,hx⟩) else f tx.2

omit [Fintype N] in
lemma sideGlueRaw_bottom (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (hH : ∀ x : Cube.boundary N, H (0,x) = f x) (x : N → I) :
    sideGlueRaw f H (0,x) = f x := by
  classical
  unfold sideGlueRaw
  split_ifs with hx
  · exact hH ⟨x,hx⟩
  · rfl

omit [Fintype N] in
lemma sideGlueRaw_side (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (t : I) (x : Cube.boundary N) : sideGlueRaw f H (t,x) = H (t,x) := by
  classical
  simp [sideGlueRaw,x.property]

lemma sideGlueRaw_continuousOn (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (hH : ∀ x : Cube.boundary N, H (0,x) = f x) :
    ContinuousOn (sideGlueRaw f H) (bottomSides (N := N)) := by
  classical
  have hb : ContinuousOn (sideGlueRaw f H) {tx | tx.1 = (0 : I)} := by
    apply (f.continuous.comp continuous_snd).continuousOn.congr
    intro tx htx
    rcases tx with ⟨t,x⟩
    change t = 0 at htx
    subst t
    exact sideGlueRaw_bottom f H hH x
  have hs : ContinuousOn (sideGlueRaw f H) {tx | tx.2 ∈ Cube.boundary N} := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : {tx : I × (N → I) | tx.2 ∈ Cube.boundary N} → I × Cube.boundary N :=
      fun tx => (tx.val.1,⟨tx.val.2,tx.property⟩)
    have hg : Continuous g :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    apply (H.continuous.comp hg).congr
    intro tx
    exact (sideGlueRaw_side f H tx.val.1 ⟨tx.val.2,tx.property⟩).symm
  exact hb.union_of_isClosed hs
    (isClosed_singleton.preimage continuous_fst)
    (boundary_isClosed.preimage continuous_snd)

def sideGlue (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (hH : ∀ x : Cube.boundary N, H (0,x) = f x) : C(bottomSides (N := N),X) :=
  ⟨(bottomSides (N := N)).domRestrict (sideGlueRaw f H),
    continuousOn_iff_continuous_domRestrict.mp (sideGlueRaw_continuousOn f H hH)⟩

/-- Genuine cubical homotopy extension, constructed by the explicit prism
retraction. No extension or cellular-approximation premise is used. -/
def extend (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (hH : ∀ x : Cube.boundary N, H (0,x) = f x) : C(I × (N → I),X) :=
  (sideGlue f H hH).comp retraction

lemma extend_bottom (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (hH : ∀ x : Cube.boundary N, H (0,x) = f x) (x : N → I) :
    extend f H hH (0,x) = f x := by
  change sideGlueRaw f H (retraction (0,x)).val = f x
  rw [retraction_fixed (Or.inl rfl)]
  exact sideGlueRaw_bottom f H hH x

lemma extend_side (f : C(N → I,X)) (H : C(I × Cube.boundary N,X))
    (hH : ∀ x : Cube.boundary N, H (0,x) = f x) (t : I) (x : Cube.boundary N) :
    extend f H hH (t,x) = H (t,x) := by
  change sideGlueRaw f H (retraction (t,x)).val = H (t,x)
  rw [retraction_fixed (Or.inr x.property)]
  exact sideGlueRaw_side f H t x

end HyperbolicObstruction.CubicalHomotopyExtension
end
end

section

end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SquareBoundaryExtension.lean
section

namespace OAI

/-! Four actual edge homotopies extend a square homotopy, with their literal
boundary formulas retained. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.SquareBoundaryExtension
attribute [local instance] Classical.propDecidable
variable {X : Type*} [TopologicalSpace X]

def endpoint (b : Bool) : I := if b then 1 else 0
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

def face (q : Fin 2 × Bool) : Set (I × Cube.boundary (Fin 2)) :=
  {tx | tx.2.val q.1 = endpoint q.2}

lemma face_closed (q : Fin 2 × Bool) : IsClosed (face q) :=
  isClosed_eq ((continuous_apply q.1).comp (continuous_subtype_val.comp continuous_snd))
    continuous_const
lemma face_cover : ⋃ q, face q = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨t,z⟩
  obtain ⟨i,hi|hi⟩ := z.property
  · exact Set.mem_iUnion.mpr ⟨(i,false),hi⟩
  · exact Set.mem_iUnion.mpr ⟨(i,true),hi⟩

structure Data where
  side : (Fin 2 × Bool) → C(I × I,X)
  corner : ∀ t b c, side (0,b) (t,endpoint c) = side (1,c) (t,endpoint b)

namespace Data
variable (D : Data (X := X))

def onFace (q : Fin 2 × Bool) : C(face q,X) where
  toFun tx := D.side q (tx.val.1,tx.val.2.val (other q.1))
  continuous_toFun := (D.side q).continuous.comp
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_apply (other q.1)).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))

lemma agree : ∀ i j x (hi : x ∈ face i) (hj : x ∈ face j),
    D.onFace i ⟨x,hi⟩ = D.onFace j ⟨x,hj⟩ := by
  rintro ⟨i,b⟩ ⟨j,c⟩ ⟨t,z⟩ hi hj
  change z.val i = endpoint b at hi
  change z.val j = endpoint c at hj
  change D.side (i,b) (t,z.val (other i)) = D.side (j,c) (t,z.val (other j))
  by_cases hij : i = j
  · subst j
    have hbc : b = c := by
      cases b <;> cases c <;> simp_all [endpoint]
    subst c
    rfl
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change D.side (0,b) (t,z.val 1) = D.side (1,c) (t,z.val 0)
      change z.val 0 = endpoint b at hi
      change z.val 1 = endpoint c at hj
      rw [hi,hj]
      exact D.corner t b c
    · change D.side (1,b) (t,z.val 0) = D.side (0,c) (t,z.val 1)
      change z.val 1 = endpoint b at hi
      change z.val 0 = endpoint c at hj
      rw [hi,hj]
      exact (D.corner t c b).symm
    · exact (hij rfl).elim

def boundary : C(I × Cube.boundary (Fin 2),X) :=
  ClosedCoverGluing.glue face D.onFace D.agree face_cover face_closed (locallyFinite_of_finite _)

lemma boundary_eq (q : Fin 2 × Bool) (t : I) (z : Cube.boundary (Fin 2))
    (hz : z.val q.1 = endpoint q.2) :
    D.boundary (t,z) = D.side q (t,z.val (other q.1)) :=
  ClosedCoverGluing.glue_eq _ _ _ _ _ _ q (t,z) hz

variable (f : C(Fin 2 → I,X))
  (hf : ∀ q (z : Fin 2 → I), z q.1 = endpoint q.2 →
    D.side q (0,z (other q.1)) = f z)

include hf in
lemma boundary_initial (z : Cube.boundary (Fin 2)) : D.boundary (0,z) = f z := by
  obtain ⟨i,hi|hi⟩ := z.property
  · rw [D.boundary_eq (i,false) 0 z hi]
    exact hf (i,false) z hi
  · rw [D.boundary_eq (i,true) 0 z hi]
    exact hf (i,true) z hi

/-- The complete square prism is extended, not merely its boundary class. -/
def extend : C(I × (Fin 2 → I),X) :=
  CubicalHomotopyExtension.extend f D.boundary (D.boundary_initial f hf)

lemma extend_initial (z : Fin 2 → I) : D.extend f hf (0,z) = f z :=
  CubicalHomotopyExtension.extend_bottom _ _ _ z
lemma extend_edge (q : Fin 2 × Bool) (t : I) (z : Fin 2 → I)
    (hz : z q.1 = endpoint q.2) :
    D.extend f hf (t,z) = D.side q (t,z (other q.1)) := by
  have hb : z ∈ Cube.boundary (Fin 2) := by
    refine ⟨q.1,?_⟩
    cases q.2 <;> simp_all [endpoint]
  exact (CubicalHomotopyExtension.extend_side _ _ _ t ⟨z,hb⟩).trans (D.boundary_eq q t ⟨z,hb⟩ hz)

end Data
end HyperbolicObstruction.SquareBoundaryExtension
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/TriangleHomotopyExtension.lean
section

namespace OAI

/-! Exact homotopy extension on a genuine closed triangle, retaining all
three side tracks and collapsing the fourth square side throughout. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.TriangleHomotopyExtension
open TriangleSquare SquareBoundaryExtension
variable {X : Type*} [TopologicalSpace X]

def pairCube : C((Fin 2 → I),I × I) := ⟨Homeomorph.finTwoArrow,Homeomorph.finTwoArrow.continuous⟩
def cubePair : C(I × I,(Fin 2 → I)) := ⟨Homeomorph.finTwoArrow.symm,Homeomorph.finTwoArrow.symm.continuous⟩

variable (f : C(Triangle,X)) (D : Data (X := X))
  (hf : ∀ q (z : Fin 2 → I), z q.1 = endpoint q.2 →
    D.side q (0,z (other q.1)) = f (quotient (pairCube z)))
  (ht : ∀ t s, D.side (1,true) (t,s) = D.side (1,true) (t,0))

def square : C(I × (I × I),X) :=
  (D.extend (f.comp (quotient.comp pairCube)) hf).comp
    ((ContinuousMap.id I).prodMap cubePair)

lemma square_edge (q : Fin 2 × Bool) (t : I) (z : I × I)
    (hz : cubePair z q.1 = endpoint q.2) :
    square f D hf (t,z) = D.side q (t,cubePair z (other q.1)) :=
  D.extend_edge _ hf q t (cubePair z) hz

lemma square_initial (z : I × I) : square f D hf (0,z) = f (quotient z) := by
  change D.extend _ hf (0,cubePair z) = _
  rw [D.extend_initial]
  rfl

lemma square_top (t s : I) : square f D hf (t,(s,1)) = D.side (1,true) (t,s) :=
  square_edge f D hf (1,true) t (s,1) rfl

include ht in
lemma square_top_const (t s : I) : square f D hf (t,(s,1)) = square f D hf (t,(0,1)) := by
  rw [square_top,square_top,ht]

def extend : C(I × Triangle,X) := TriangleSquare.descend (square f D hf) (square_top_const f D hf ht)

lemma extend_square (t : I) (z : I × I) : extend f D hf ht (t,quotient z) = square f D hf (t,z) :=
  TriangleSquare.descend_quotient _ _ t z

lemma extend_initial (z : Triangle) : extend f D hf ht (0,z) = f z := by
  obtain ⟨z,rfl⟩ := quotient_surjective z
  rw [extend_square,square_initial]
lemma extend_bottom (t s : I) : extend f D hf ht (t,quotient (s,0)) = D.side (1,false) (t,s) := by
  rw [extend_square]
  exact square_edge f D hf (1,false) t (s,0) rfl
lemma extend_left (t s : I) : extend f D hf ht (t,quotient (0,s)) = D.side (0,false) (t,s) := by
  rw [extend_square]
  exact square_edge f D hf (0,false) t (0,s) rfl
lemma extend_right (t s : I) : extend f D hf ht (t,quotient (1,s)) = D.side (0,true) (t,s) := by
  rw [extend_square]
  exact square_edge f D hf (0,true) t (1,s) rfl
lemma extend_top (t s : I) : extend f D hf ht (t,quotient (s,1)) = D.side (1,true) (t,s) := by
  rw [extend_square,square_top]

end HyperbolicObstruction.TriangleHomotopyExtension
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/VoltageTriangleHomotopy.lean
section

namespace OAI

/-! Extend the SAME coherent lifted graph contraction over each actual closed
triangle. Its terminal map is based along all three sides. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare SquareBoundaryExtension TriangleHomotopyExtension
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)

omit [Fintype V] [LinearOrder V] [TopologicalSpace G] [DiscreteTopology G]
    [SimplyConnectedSpace v.TotalSpace] in
lemma triangle_voltage {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) :
    (g*v.value a b)*v.value b c = g*v.value a c := by
  rw [mul_assoc,v.triangle a b c h]

variable {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G)
def triangleSides : SquareBoundaryExtension.Data (X := v.TotalSpace) where
  side q := if q.1 = 0 then
      if q.2 then v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b)
      else v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g
    else if q.2 then (v.vertexTrack z c (g*v.value a c)).toContinuousMap.comp ⟨Prod.fst,continuous_fst⟩
      else v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g
  corner t i j := by
    cases i <;> cases j <;> dsimp [endpoint]
    · rw [v.edgeHomotopy_left,v.edgeHomotopy_left]
    · rw [v.edgeHomotopy_right]
    · rw [v.edgeHomotopy_left,v.edgeHomotopy_right]
    · rw [v.edgeHomotopy_right,v.triangle_voltage h]

lemma triangleSides_initial (q : Fin 2 × Bool) (w : Fin 2 → I)
    (hw : w q.1 = endpoint q.2) :
    (v.triangleSides z h g).side q (0,w (other q.1)) = v.triangleLift h g (quotient (pairCube w)) := by
  rcases q with ⟨i,j⟩
  fin_cases i <;> cases j <;> dsimp [triangleSides,other,pairCube,endpoint] at hw ⊢
  · change v.edgeHomotopy z _ g (0,w 1) = v.triangleLift h g (quotient (w 0,w 1))
    rw [v.edgeHomotopy_initial,hw,v.triangleLift_left]
  · change v.edgeHomotopy z _ (g*v.value a b) (0,w 1) = v.triangleLift h g (quotient (w 0,w 1))
    rw [v.edgeHomotopy_initial,hw,v.triangleLift_right]
  · change v.edgeHomotopy z _ g (0,w 0) = v.triangleLift h g (quotient (w 0,w 1))
    rw [v.edgeHomotopy_initial,hw,v.triangleLift_bottom]
  · rw [Path.source]
    change v.vertexLift c (g*v.value a c) = v.triangleLift h g (quotient (w 0,w 1))
    rw [hw,quotient_one,←quotient_one (1:I),v.triangleLift_right,Path.target,v.triangle_voltage h]

lemma triangleSides_top (t s : I) :
    (v.triangleSides z h g).side (1,true) (t,s) = (v.triangleSides z h g).side (1,true) (t,0) := rfl

def triangleHomotopy : C(I × Triangle,v.TotalSpace) :=
  TriangleHomotopyExtension.extend (v.triangleLift h g) (v.triangleSides z h g)
    (v.triangleSides_initial z h g) (v.triangleSides_top z h g)

lemma triangleHomotopy_initial (w : Triangle) : v.triangleHomotopy z h g (0,w) = v.triangleLift h g w :=
  TriangleHomotopyExtension.extend_initial _ _ _ _ w
lemma triangleHomotopy_bottom (t s : I) :
    v.triangleHomotopy z h g (t,quotient (s,0)) =
    v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g (t,s) :=
  TriangleHomotopyExtension.extend_bottom _ _ _ _ t s
lemma triangleHomotopy_left (t s : I) :
    v.triangleHomotopy z h g (t,quotient (0,s)) =
    v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g (t,s) :=
  TriangleHomotopyExtension.extend_left _ _ _ _ t s
lemma triangleHomotopy_right (t s : I) :
    v.triangleHomotopy z h g (t,quotient (1,s)) =
    v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) (t,s) :=
  TriangleHomotopyExtension.extend_right _ _ _ _ t s

def basedTriangle : C(Triangle,v.TotalSpace) := (v.triangleHomotopy z h g).comp ⟨fun w => (1,w),by fun_prop⟩
lemma basedTriangle_bottom (s : I) : v.basedTriangle z h g (quotient (s,0)) = z := by
  change v.triangleHomotopy z h g (1,_) = _
  rw [v.triangleHomotopy_bottom,v.edgeHomotopy_final]
lemma basedTriangle_left (s : I) : v.basedTriangle z h g (quotient (0,s)) = z := by
  change v.triangleHomotopy z h g (1,_) = _
  rw [v.triangleHomotopy_left,v.edgeHomotopy_final]
lemma basedTriangle_right (s : I) : v.basedTriangle z h g (quotient (1,s)) = z := by
  change v.triangleHomotopy z h g (1,_) = _
  rw [v.triangleHomotopy_right,v.edgeHomotopy_final]

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/VoltageEdgeAgreement.lean
section

namespace OAI

/-! Gluing of edge data is proved from the literal lifted coordinates. No
agreement of independent choices on intersecting edges is assumed. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

lemma vertexLift_eq_iff (a b : V) (g d : G) :
    v.vertexLift a g = v.vertexLift b d ↔ a = b ∧ g = d := by
  refine ⟨fun h => ⟨vertex_injective K (congrArg v.proj h),congrArg v.coordinate h⟩,?_⟩
  rintro ⟨rfl,rfl⟩; rfl
lemma edgeLift_sheet_injective {a b : V} (h : {a,b} ∈ K.faces) (s : I) :
    Function.Injective (fun g => v.edgeLift h g s) := by
  intro g d he
  have hh := congrArg v.coordinate he
  change g*v.value a (v.core.indexAt (edgePath K h s)) = d*v.value a (v.core.indexAt (edgePath K h s)) at hh
  exact mul_right_cancel hh

variable {X : Type*}
structure EdgeData where
  vertex : V → G → I → X
  edge : ∀ {a b : V}, {a,b} ∈ K.faces → G → I → I → X
  left : ∀ {a b : V} (h : {a,b} ∈ K.faces) g t, edge h g t 0 = vertex a g t
  right : ∀ {a b : V} (h : {a,b} ∈ K.faces) g t, edge h g t 1 = vertex b (g*v.value a b) t
  collapsed : ∀ a g t s, edge (edge_self K a) g t s = vertex a g t
  reversed : ∀ {a b : V} (h : {a,b} ∈ K.faces) g t s,
    edge (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h) (g*v.value a b) t s =
      edge h g t (unitInterval.symm s)

namespace EdgeData
variable {v} (H : v.EdgeData (X := X))
lemma at_vertex {a b c : V} (h : {a,b} ∈ K.faces) (g d : G) (t s : I)
    (he : v.edgeLift h g s = v.vertexLift c d) : H.edge h g t s = H.vertex c d t := by
  by_cases hab : a = b
  · subst b
    rw [v.edgeLift_self] at he
    obtain ⟨rfl,rfl⟩ := (v.vertexLift_eq_iff a c g d).mp he
    exact H.collapsed _ _ _ _
  have hp := congrArg v.proj he
  obtain ⟨rfl,hac⟩|⟨rfl,hbc⟩ := edgePath_eq_vertex_cases K h hab s hp
  · rw [Path.source] at he
    obtain ⟨rfl,rfl⟩ := (v.vertexLift_eq_iff a c g d).mp he
    exact H.left _ _ _
  · rw [Path.target] at he
    obtain ⟨rfl,rfl⟩ := (v.vertexLift_eq_iff b c (g*v.value a b) d).mp he
    exact H.right _ _ _

lemma agree {a b c d : V} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces)
    (g k : G) (t s r : I) (he : v.edgeLift h g s = v.edgeLift h' k r) :
    H.edge h g t s = H.edge h' k t r := by
  by_cases hab : a = b
  · subst b
    rw [H.collapsed]
    exact (H.at_vertex h' k g t r (he.symm.trans (v.edgeLift_self a g s))).symm
  by_cases hcd : c = d
  · subst d
    rw [H.collapsed]
    exact H.at_vertex h g k t s (he.trans (v.edgeLift_self c k r))
  by_cases hs0 : s = 0
  · subst s
    rw [H.left]
    exact (H.at_vertex h' k g t r (he.symm.trans (Path.source _))).symm
  by_cases hs1 : s = 1
  · subst s
    rw [H.right]
    exact (H.at_vertex h' k (g*v.value a b) t r (he.symm.trans (Path.target _))).symm
  have hp := congrArg v.proj he
  obtain ⟨hac,hbd,hst⟩|⟨had,hbc,hst⟩ := edgePath_eq_edge_interior K h h' hab hcd s r hs0 hs1 hp
  · subst c; subst d; subst r
    have hg : g = k := v.edgeLift_sheet_injective h s he
    subst k; rfl
  · subst d; subst c; subst s
    rw [←v.edgeLift_reverse h g r] at he
    have hg : g*v.value a b = k := v.edgeLift_sheet_injective h' r he
    subst k
    exact (H.reversed h g t r).symm
end EdgeData

variable [LinearOrder V] [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
def graphEdgeData : v.EdgeData (X := v.TotalSpace) where
  vertex a g t := v.vertexTrack z a g t
  edge h g t s := v.edgeHomotopy z h g (t,s)
  left := v.edgeHomotopy_left z
  right := v.edgeHomotopy_right z
  collapsed a g t s := by simp only [edgeHomotopy,ite_true,eq_self]; rfl
  reversed := v.edgeHomotopy_reverse z

lemma edgeHomotopy_agree {a b c d : V} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces)
    (g k : G) (t s r : I) (he : v.edgeLift h g s = v.edgeLift h' k r) :
    v.edgeHomotopy z h g (t,s) = v.edgeHomotopy z h' k (t,r) :=
  (v.graphEdgeData z).agree h h' g k t s r he

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/VoltageEdgeCorrection.lean
section

namespace OAI

/-! Choose representatives of a directed pi2-cochain with LITERAL spatial
reversal, so corrected edge prisms agree as maps, not merely as classes. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open HSpacePathObstruction
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G) (z : v.TotalSpace)
local notation "e" => Path.refl z
abbrev LoopClass := FundamentalGroup (Path z z) e

def loopRepresentative (c : v.LoopClass z) : Path e e :=
  (Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath c)).choose
omit [LinearOrder V] in
lemma loopRepresentative_class (c : v.LoopClass z) : loopClass (v.loopRepresentative z c) = c :=
  congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath c)).choose_spec

variable (L : G → V → V → v.LoopClass z)
  (hs : ∀ g a, L g a a = 1)
  (hr : ∀ {a b}, {a,b} ∈ K.faces → ∀ g, L (g*v.value a b) b a = (L g a b)⁻¹)

def correctionLoop {a b : V} (_ : {a,b} ∈ K.faces) (g : G) : Path e e :=
  if a = b then Path.refl e else if a < b then v.loopRepresentative z (L g a b)
  else LoopSpaceReversal.reverse z (v.loopRepresentative z (L (g*v.value a b) b a))

include hs hr in
lemma correctionLoop_class {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    loopClass (v.correctionLoop z L h g) = L g a b := by
  unfold correctionLoop
  split_ifs with hab hlt
  · subst b; exact (hs g a).symm
  · exact v.loopRepresentative_class z _
  · rw [LoopSpaceReversal.reverse_class,v.loopRepresentative_class,hr h g,inv_inv]

lemma correctionLoop_reverse {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t s : I) :
    v.correctionLoop z L (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
      (g*v.value a b) t s = v.correctionLoop z L h g t (unitInterval.symm s) := by
  by_cases hab : a = b
  · subst b; simp only [correctionLoop,ite_true,eq_self]; rfl
  by_cases hlt : a < b
  · have hnl : ¬ b < a := not_lt_of_gt hlt
    simp only [correctionLoop,hab,Ne.symm hab,ite_false,hlt,hnl,ite_true]
    rw [v.value_reverse_mul h]
    rfl
  · have hgt : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)
    simp only [correctionLoop,hab,Ne.symm hab,ite_false,hlt,hgt,ite_true]
    rw [LoopSpaceReversal.reverse_apply,unitInterval.symm_symm]

def correctionSquare {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  ⟨fun ts => ((Path.refl e).trans (v.correctionLoop z L h g)) ts.1 ts.2,
    Path.continuous_uncurry_iff.mpr (Path.refl e |>.trans (v.correctionLoop z L h g)).continuous⟩

lemma correctionSquare_reverse {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t s : I) :
    v.correctionSquare z L (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
      (g*v.value a b) (t,s) = v.correctionSquare z L h g (t,unitInterval.symm s) := by
  simp only [correctionSquare,ContinuousMap.coe_mk,Path.trans_apply]
  split_ifs
  · rfl
  · exact v.correctionLoop_reverse z L h g _ s

lemma correctionSquare_initial {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.correctionSquare z L h g (0,s) = z := by simp [correctionSquare]
lemma correctionSquare_final {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.correctionSquare z L h g (1,s) = z := by simp [correctionSquare]

def correctionEdgeData : v.EdgeData (X := v.TotalSpace) where
  vertex _ _ _ := z
  edge h g t s := v.correctionSquare z L h g (t,s)
  left h g t := by change ((Path.refl e).trans (v.correctionLoop z L h g)) t 0 = z; exact Path.source _
  right h g t := by change ((Path.refl e).trans (v.correctionLoop z L h g)) t 1 = z; exact Path.target _
  collapsed a g t s := by
    change ((Path.refl e).trans (v.correctionLoop z L (edge_self K a) g)) t s = z
    simp only [correctionLoop,ite_true,eq_self,Path.refl_trans_refl]; rfl
  reversed := v.correctionSquare_reverse z L

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PrismConcat.lean
section

namespace OAI

section


/-! Continuous concatenation of literal prisms, with pointwise restriction
identities. No change in the endpoint maps is hidden by homotopy classes. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.PrismConcat
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def endpoint (F : C(I × Y,X)) (t : I) : C(Y,X) := F.comp ⟨fun y => (t,y),by fun_prop⟩
def homotopy (F : C(I × Y,X)) : (endpoint F 0).Homotopy (endpoint F 1) where
  toContinuousMap := F
  map_zero_left _ := rfl
  map_one_left _ := rfl

def continuation (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y)) :
    (endpoint F 1).Homotopy (endpoint G 1) where
  toContinuousMap := G
  map_zero_left y := (h y).symm
  map_one_left _ := rfl

def concat (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y)) : C(I × Y,X) :=
  ((homotopy F).trans (continuation F G h)).toContinuousMap

lemma initial (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y)) (y : Y) :
    concat F G h (0,y) = F (0,y) := by
  unfold concat
  exact ContinuousMap.Homotopy.map_zero_left _ y
lemma final (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y)) (y : Y) :
    concat F G h (1,y) = G (1,y) := by
  unfold concat
  exact ContinuousMap.Homotopy.map_one_left _ y

lemma agree (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y))
    (F' G' : C(I × Z,X)) (h' : ∀ y, F' (1,y) = G' (0,y))
    (y : Y) (z : Z) (hF : ∀ t, F (t,y) = F' (t,z)) (hG : ∀ t, G (t,y) = G' (t,z)) (t : I) :
    concat F G h (t,y) = concat F' G' h' (t,z) := by
  unfold concat
  simp only [ContinuousMap.Homotopy.coe_toContinuousMap,ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hF _
  · exact hG _

lemma constant_at (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y))
    (y : Y) (x : X) (hF : ∀ t, F (t,y) = x) (hG : ∀ t, G (t,y) = x) (t : I) :
    concat F G h (t,y) = x := by
  unfold concat
  simp only [ContinuousMap.Homotopy.coe_toContinuousMap,ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hF _
  · exact hG _

end HyperbolicObstruction.PrismConcat
end
end

section

end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/VoltageTriangleContraction.lean
section

namespace OAI

/-! A literal contracting prism on each lifted triangle once its genuine pi2
obstruction is the coboundary of the constructed directed cochain. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare HSpacePathObstruction
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
  (L : G → V → V → v.LoopClass z)
  (hs : ∀ g a, L g a a = 1)
  (hr : ∀ {a b}, {a,b} ∈ K.faces → ∀ g, L (g*v.value a b) b a = (L g a b)⁻¹)

def correctedEdge {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  PrismConcat.concat (v.edgeHomotopy z h g) (v.correctionSquare z L h g)
    (fun s => (v.edgeHomotopy_final z h g s).trans (v.correctionSquare_initial z L h g s).symm)

lemma correctedEdge_agree {a b c d : V} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces)
    (g k : G) (t s r : I) (he : v.edgeLift h g s = v.edgeLift h' k r) :
    v.correctedEdge z L h g (t,s) = v.correctedEdge z L h' k (t,r) :=
  PrismConcat.agree _ _ _ _ _ _ s r
    (fun t => v.edgeHomotopy_agree z h h' g k t s r he)
    (fun t => (v.correctionEdgeData z L).agree h h' g k t s r he) t
lemma correctedEdge_initial {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.correctedEdge z L h g (0,s) = v.edgeLift h g s := by
  rw [correctedEdge,PrismConcat.initial,v.edgeHomotopy_initial]
lemma correctedEdge_final {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.correctedEdge z L h g (1,s) = z := by
  rw [correctedEdge,PrismConcat.final,v.correctionSquare_final]

lemma correctedEdge_fixed (a : V) (g : G) (he : v.vertexLift a g = z) (t r : I) :
    v.correctedEdge z L (edge_self K a) g (t,r) = z := by
  apply PrismConcat.constant_at
  · intro t
    change v.edgeHomotopy z (edge_self K a) g (t,r) = z
    simp only [edgeHomotopy,ite_true,eq_self]
    exact v.vertexTrack_fixed z a g he t
  · intro t
    change ((Path.refl (Path.refl z)).trans (v.correctionLoop z L (edge_self K a) g)) t r = z
    simp only [correctionLoop,ite_true,eq_self,Path.refl_trans_refl]
    rfl

variable {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G)
abbrev triangleObstruction : v.LoopClass z :=
  BasedTriangleContraction.theta z (v.basedTriangle z h g)
    (v.basedTriangle_bottom z h g) (v.basedTriangle_left z h g) (v.basedTriangle_right z h g)
variable (hL : L g a c * v.triangleObstruction z h g = L g a b * L (g*v.value a b) b c)

include hs hr hL in
lemma triangleLoops_correct :
    loopClass (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g) *
      v.triangleObstruction z h g =
    loopClass (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g) *
    loopClass (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b)) := by
  simp only [v.correctionLoop_class z L hs hr]
  exact hL

def terminalContraction : C(I × Triangle,v.TotalSpace) :=
  BasedTriangleContraction.contraction z (v.basedTriangle z h g)
    (v.basedTriangle_bottom z h g) (v.basedTriangle_left z h g) (v.basedTriangle_right z h g)
    (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g)
    (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g)
    (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b))
    (v.triangleLoops_correct z L hs hr h g hL)
lemma terminalContraction_initial (p : Triangle) :
    v.terminalContraction z L hs hr h g hL (0,p) = v.basedTriangle z h g p :=
  BasedTriangleContraction.contraction_initial _ _ _ _ _ _ _ _ _ p
lemma terminalContraction_final (p : Triangle) : v.terminalContraction z L hs hr h g hL (1,p) = z :=
  BasedTriangleContraction.contraction_final _ _ _ _ _ _ _ _ _ p
lemma terminalContraction_bottom (t s : I) :
    v.terminalContraction z L hs hr h g hL (t,quotient (s,0)) =
      v.correctionSquare z L (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g (t,s) :=
  BasedTriangleContraction.contraction_bottom _ _ _ _ _ _ _ _ _ t s
lemma terminalContraction_left (t s : I) :
    v.terminalContraction z L hs hr h g hL (t,quotient (0,s)) =
      v.correctionSquare z L (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g (t,s) :=
  BasedTriangleContraction.contraction_left _ _ _ _ _ _ _ _ _ t s
lemma terminalContraction_right (t s : I) :
    v.terminalContraction z L hs hr h g hL (t,quotient (1,s)) =
      v.correctionSquare z L (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) (t,s) :=
  BasedTriangleContraction.contraction_right _ _ _ _ _ _ _ _ _ t s

def correctedTriangle : C(I × Triangle,v.TotalSpace) :=
  PrismConcat.concat (v.triangleHomotopy z h g) (v.terminalContraction z L hs hr h g hL)
    (fun p => (v.terminalContraction_initial z L hs hr h g hL p).symm)
lemma correctedTriangle_initial (p : Triangle) :
    v.correctedTriangle z L hs hr h g hL (0,p) = v.triangleLift h g p :=
  (PrismConcat.initial (v.triangleHomotopy z h g) (v.terminalContraction z L hs hr h g hL)
    (fun q => (v.terminalContraction_initial z L hs hr h g hL q).symm) p).trans
      (v.triangleHomotopy_initial z h g p)
lemma correctedTriangle_final (p : Triangle) : v.correctedTriangle z L hs hr h g hL (1,p) = z :=
  (PrismConcat.final (v.triangleHomotopy z h g) (v.terminalContraction z L hs hr h g hL)
    (fun q => (v.terminalContraction_initial z L hs hr h g hL q).symm) p).trans
      (v.terminalContraction_final z L hs hr h g hL p)
lemma correctedTriangle_bottom (t s : I) :
    v.correctedTriangle z L hs hr h g hL (t,quotient (s,0)) =
      v.correctedEdge z L (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g (t,s) :=
  PrismConcat.agree _ _ _ _ _ _ _ _ (fun t => v.triangleHomotopy_bottom z h g t s)
    (fun t => v.terminalContraction_bottom z L hs hr h g hL t s) t
lemma correctedTriangle_left (t s : I) :
    v.correctedTriangle z L hs hr h g hL (t,quotient (0,s)) =
      v.correctedEdge z L (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g (t,s) :=
  PrismConcat.agree _ _ _ _ _ _ _ _ (fun t => v.triangleHomotopy_left z h g t s)
    (fun t => v.terminalContraction_left z L hs hr h g hL t s) t
lemma correctedTriangle_right (t s : I) :
    v.correctedTriangle z L hs hr h g hL (t,quotient (1,s)) =
      v.correctedEdge z L (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) (t,s) :=
  PrismConcat.agree _ _ _ _ _ _ _ _ (fun t => v.triangleHomotopy_right z h g t s)
    (fun t => v.terminalContraction_right z L hs hr h g hL t s) t

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PolygonContraction.lean
section

namespace OAI

/-! A global continuous contraction of the literal polygon voltage cover,
constructed by cochain correction and locally finite closed-cell gluing. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
  (L : G → V → V → v.LoopClass z)

def correctedEdgePrisms : v.EdgePrisms z where
  H := v.correctedEdge z L
  initial := v.correctedEdge_initial z L
  final := v.correctedEdge_final z L
  agree := v.correctedEdge_agree z L

variable (hs : ∀ g a, L g a a = 1)
  (hr : ∀ {a b}, {a,b} ∈ K.faces → ∀ g, L (g*v.value a b) b a = (L g a b)⁻¹)
  {a b c : V} (h : {a,b,c} ∈ K.faces) (hi : Function.Injective ![a,b,c])
  (hL : ∀ g, L g a c * v.triangleObstruction z h g = L g a b * L (g*v.value a b) b c)

def correctedFacePrism : v.FacePrism z (v.correctedEdgePrisms z L) {a,b,c} h :=
  v.triangleFacePrism z (v.correctedEdgePrisms z L) h hi
    (fun g => v.correctedTriangle z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_initial z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_final z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_bottom z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_left z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_right z L hs hr h g (hL g))
end HyperbolicObstruction.FinitePolyhedron.Voltage

namespace HyperbolicObstruction.FinitePolygonModel.Data
open FinitePolyhedron FinitePolyhedron.Voltage
variable {V E C G : Type*} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C] [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (P : Data V E C) (ρ : E → G)
  (hc : ∀ c, (List.ofFn (fun i => signed ρ (P.side c i))).prod = 1)
  [LinearOrder P.Vertex] [SimplyConnectedSpace (P.voltage ρ hc).TotalSpace]
  (z : (P.voltage ρ hc).TotalSpace)

local instance : CommGroup ((P.voltage ρ hc).LoopClass z) := HSpaceFundamental.commGroup

def obstructionWeight (g : G) (q : P.Position) (j : Fin 3) : Additive ((P.voltage ρ hc).LoopClass z) :=
  Additive.ofMul ((P.voltage ρ hc).triangleObstruction z (P.collar_mem q j) g)

variable (w : G × E → Additive ((P.voltage ρ hc).LoopClass z))

def obstructionCochain (g : G) (a b : P.Vertex) : (P.voltage ρ hc).LoopClass z :=
  Additive.toMul (P.triangleCochain ρ w (P.obstructionWeight ρ hc z) g a b)

lemma obstructionCochain_self (g : G) (a : P.Vertex) : P.obstructionCochain ρ hc z w g a a = 1 := by
  apply Additive.ofMul.injective
  exact P.liftedCochain_self ρ w _ _ _ g a
lemma obstructionCochain_reverse {a b : P.Vertex} (_ : {a,b} ∈ P.complex.faces) (g : G) :
    P.obstructionCochain ρ hc z w (g*(P.voltage ρ hc).value a b) b a =
      (P.obstructionCochain ρ hc z w g a b)⁻¹ := by
  apply Additive.ofMul.injective
  exact P.liftedCochain_reverse ρ w _ _ _ g a b

variable (hw : ∀ d c, (∑ i : Fin (P.size c),
    signedCochain ρ w (d*((List.ofFn (fun i => signed ρ (P.side c i))).take i.val).prod) (P.side c i)) =
    ∑ i : Fin (P.size c), ∑ j : Fin 3,
      P.triangleWeight (P.obstructionWeight ρ hc z) (d*P.cornerOffset ρ ⟨c,(i,j)⟩) ⟨c,(i,j)⟩)
include hw in
lemma obstructionCochain_triangle (q : P.Position) (j : Fin 3) (g : G) :
    P.obstructionCochain ρ hc z w g (P.outer q) (P.collarC q j) *
      (P.voltage ρ hc).triangleObstruction z (P.collar_mem q j) g =
    P.obstructionCochain ρ hc z w g (P.outer q) (P.collarB q j) *
      P.obstructionCochain ρ hc z w (g*(P.voltage ρ hc).value (P.outer q) (P.collarB q j))
        (P.collarB q j) (P.collarC q j) := by
  have hh := P.triangleCochain_coboundary ρ w (P.obstructionWeight ρ hc z) hc hw g q
  apply Additive.ofMul.injective
  change P.triangleCochain ρ w (P.obstructionWeight ρ hc z) g (P.outer q) (P.collarC q j) +
      P.obstructionWeight ρ hc z g q j =
    P.triangleCochain ρ w (P.obstructionWeight ρ hc z) g (P.outer q) (P.collarB q j) +
      P.triangleCochain ρ w (P.obstructionWeight ρ hc z)
        (g*P.value ρ (P.outer q) (P.collarB q j)) (P.collarB q j) (P.collarC q j)
  fin_cases j
  · change _ + P.obstructionWeight ρ hc z g q 0 = _
    rw [add_comm _ (P.obstructionWeight ρ hc z g q 0)]
    exact (eq_add_of_sub_eq hh.1).symm
  · change _ + P.obstructionWeight ρ hc z g q 1 = _
    rw [add_comm _ (P.obstructionWeight ρ hc z g q 1)]
    exact (eq_add_of_sub_eq hh.2.1).symm
  · change _ + P.obstructionWeight ρ hc z g q 2 = _
    rw [add_comm _ (P.obstructionWeight ρ hc z g q 2)]
    exact (eq_add_of_sub_eq hh.2.2).symm

def contractionFace (q : P.Position) (j : Fin 3) :
    (P.voltage ρ hc).FacePrism z
      ((P.voltage ρ hc).correctedEdgePrisms z (P.obstructionCochain ρ hc z w))
      {P.outer q,P.collarB q j,P.collarC q j} (P.collar_mem q j) :=
  (P.voltage ρ hc).correctedFacePrism z (P.obstructionCochain ρ hc z w)
    (P.obstructionCochain_self ρ hc z w) (P.obstructionCochain_reverse ρ hc z w)
    (P.collar_mem q j) (P.collar_injective q j) (P.obstructionCochain_triangle ρ hc z w hw q j)

include hw in
lemma threeFacePrism (s : Finset P.Vertex) (hs : s ∈ P.complex.faces) (h3 : s.card = 3) :
    Nonempty ((P.voltage ρ hc).FacePrism z
      ((P.voltage ρ hc).correctedEdgePrisms z (P.obstructionCochain ρ hc z w)) s hs) := by
  obtain ⟨q,j,hq⟩ := P.three_face_collar hs h3
  rw [P.collarFace_eq] at hq
  subst s
  exact ⟨P.contractionFace ρ hc z w hw q j⟩

def coverContraction : C(I × (P.voltage ρ hc).TotalSpace,(P.voltage ρ hc).TotalSpace) :=
  (P.voltage ρ hc).fromTrianglePrisms z
    ((P.voltage ρ hc).correctedEdgePrisms z (P.obstructionCochain ρ hc z w))
    (fun _ hs => P.simplex_card_le_three hs) (P.threeFacePrism ρ hc z w hw)
lemma coverContraction_initial (e : (P.voltage ρ hc).TotalSpace) :
    P.coverContraction ρ hc z w hw (0,e) = e :=
  (P.voltage ρ hc).fromTrianglePrisms_initial _ _ _ _ e
lemma coverContraction_final (e : (P.voltage ρ hc).TotalSpace) :
    P.coverContraction ρ hc z w hw (1,e) = z :=
  (P.voltage ρ hc).fromTrianglePrisms_final _ _ _ _ e

lemma coverContraction_fixed (a : P.Vertex) (g : G)
    (he : (P.voltage ρ hc).vertexLift a g = z) (t : I) :
    P.coverContraction ρ hc z w hw (t,z) = z := by
  have hz : (P.voltage ρ hc).edgeLift (edge_self P.complex a) g 0 = z :=
    ((P.voltage ρ hc).edgeLift_self a g 0).trans he
  calc
    P.coverContraction ρ hc z w hw (t,z) =
        P.coverContraction ρ hc z w hw (t,(P.voltage ρ hc).edgeLift (edge_self P.complex a) g 0) :=
      congrArg (fun e => P.coverContraction ρ hc z w hw (t,e)) hz.symm
    _ = z := by
      rw [coverContraction,(P.voltage ρ hc).fromTrianglePrisms_edge]
      exact (P.voltage ρ hc).correctedEdge_fixed z (P.obstructionCochain ρ hc z w) a g he t 0

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI

end

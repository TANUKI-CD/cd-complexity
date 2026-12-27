-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsPatch
import OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsDecode
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTriangleTable
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedCellCircuit

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabelsTree.lean
section

/-! # Local verification of subtree sums and preorder names

At a parent, the one-based port reported by each neighbor identifies the child
slots. A prefix sum over these slots gives the preorder offset for each child.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize
open scoped Classical BigOperators

variable {N : ℕ}

/-- Read the three fields determining the named spanning tree. -/
def treeRecord {V : Type*} (b : V → BaseAlphabet N) : TreeNameRecord V where
  distance v := vertexVal (b v) .distance
  size v := vertexVal (b v) .subtreeSize
  name v := vertexVal (b v) .preorderName

def childSum (z : PortView (BaseAlphabet N) 1) (keep : ℕ → Bool) (f : VertexField) : ℕ :=
  ∑ i : Fin 4, (childAt z i).elim 0 (fun a => if keep i.val then vertexVal a f else 0)

def subtreeTest (f : VertexField) (weight : ℕ) (z : PortView (BaseAlphabet N) 1) : Prop :=
  vertexVal z.1 f = weight + childSum z (fun _ => true) f

def namesTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  (z.1.1 = true → vertexVal z.1 .preorderName = 1) ∧
  ∀ i a, childAt z i = some a →
    vertexVal a .preorderName = vertexVal z.1 .preorderName + 1 +
      childSum z (fun j => decide (j < i.val)) .subtreeSize

def treeTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  distanceParentTest z ∧ subtreeTest .subtreeSize 1 z ∧ namesTest z ∧
    (z.1.1 = true → vertexVal z.1 .subtreeSize ≤ N)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
  (b : V → BaseAlphabet N)
  (hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root (treeRecord b).distance)
  (hp : ∀ v, vertexVal (b v) .parentPort = parentCode M _ hd v)

local notation "P" => canonicalParent M.graph M.slotNat M.slotNat_injective hd
local notation "S" => canonicalSiblingSlot M.graph M.slotNat M.slotNat_injective hd

private theorem childSlot_lt {w : V} (hw : w ≠ M.root) : S w < 4 := by
  rw [canonicalSiblingSlot_eq _ _ _ hd _ hw]
  exact (M.slots _ _).isLt

include hp in
private theorem childSum_actual (v : V) (keep : ℕ → Bool) (f : VertexField) :
    childSum (PortView.actual M.slots b 1 v) keep f =
      ∑ w ∈ (treeChildren M.root P v).filter (fun w => keep (S w)), vertexVal (b w) f := by
  let kids := treeChildren M.root P v
  let value (w : V) := vertexVal (b w) f
  let z := PortView.actual M.slots b 1 v
  have oneSlot (i : Fin 4) : (childAt z i).elim 0 (fun a => if keep i.val then vertexVal a f else 0) =
      ∑ w ∈ kids, if S w = i.val then (if keep i.val then value w else 0) else 0 := by
    cases hc : childAt z i with
    | none =>
      symm
      apply Finset.sum_eq_zero
      intro w hw
      have hne : S w ≠ i.val := fun eq => by
        have := (childAt_actual_iff M b hd hp v i (b w)).mpr ⟨w,hw,eq,rfl⟩
        rw [hc] at this
        contradiction
      simp [hne]
    | some a =>
      obtain ⟨w,hw,hs,rfl⟩ := (childAt_actual_iff M b hd hp v i a).mp hc
      change S w = i.val at hs
      change w ∈ kids at hw
      rw [Finset.sum_eq_single w]
      · rw [ite_eq_left hs]
        rfl
      · intro u hu hne
        have hnu : S u ≠ i.val := by
          intro he
          obtain ⟨hu',hpu⟩ := (Finset.mem_filter.mp hu).2
          obtain ⟨hw',hpw⟩ := (Finset.mem_filter.mp hw).2
          exact hne (canonicalSiblingSlot_injective _ _ _ hd hu' hw' (hpu.trans hpw.symm) (he.trans hs.symm))
        simp [hnu]
      · exact fun h => False.elim (h hw)
  change (∑ i : Fin 4, (childAt z i).elim 0 (fun a => if keep i.val then vertexVal a f else 0)) = _
  simp_rw [oneSlot]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w hw
  let i : Fin 4 := ⟨S w,childSlot_lt M b hd (Finset.mem_filter.mp hw).2.1⟩
  rw [Finset.sum_eq_single i]
  · simp [i,value]
  · intro j _ hj
    have hn : S w ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [hn]
  · simp

include hp in
theorem subtreeTest_iff (f : VertexField) (weight : V → ℕ) :
    (∀ v, subtreeTest f (weight v) (PortView.actual M.slots b 1 v)) ↔
      SubtreeTotals M.root P weight (fun v => vertexVal (b v) f) := by
  simp only [subtreeTest, childSum_actual M b hd hp, SubtreeTotals]
  simp [PortView.actual]

include hp in
private theorem namesTest_iff (hroot : ∀ v, (b v).1 = (M.typeAt v).root) :
    (∀ v, namesTest (PortView.actual M.slots b 1 v)) ↔
      PreorderNames M.root P S (treeRecord b).size (treeRecord b).name := by
  have hr (v : V) : (b v).1 = true ↔ v = M.root := by
    rw [hroot]
    exact decide_eq_true_iff
  have he (v : V) (i : Fin 4) :
      childSum (PortView.actual M.slots b 1 v) (fun j => decide (j < i.val)) .subtreeSize =
      ∑ w ∈ (treeChildren M.root P v).filter (fun w => S w < i.val), (treeRecord b).size w := by
    rw [childSum_actual M b hd hp]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext w
    simp
  constructor
  · intro h
    refine ⟨(h _).1 ((hr _).mpr rfl),fun w hw => ?_⟩
    let i : Fin 4 := ⟨S w,childSlot_lt M b hd hw⟩
    have hc := (childAt_actual_iff M b hd hp (P w) i (b w)).mpr
      ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,rfl⟩,rfl,rfl⟩
    have hn := (h _).2 i _ hc
    rw [he] at hn
    exact hn
  · intro h v
    refine ⟨fun hv => ?_,fun i a hc => ?_⟩
    · obtain rfl := (hr _).mp hv
      exact h.1
    · obtain ⟨w,hw,hs,rfl⟩ := (childAt_actual_iff M b hd hp v i a).mp hc
      obtain ⟨hn,rfl⟩ := (Finset.mem_filter.mp hw).2
      rw [he,← hs]
      exact h.2 w hn

omit hd hp in
theorem treeTest_iff (hroot : ∀ v, (b v).1 = (M.typeAt v).root) :
    (∀ v, treeTest (PortView.actual M.slots b 1 v)) ↔
      ∃ ht : M.NameChecks (treeRecord b),
        (∀ v, vertexVal (b v) .parentPort = parentCode M _ ht.distances v) ∧
        (treeRecord b).size M.root ≤ N := by
  constructor
  · intro h
    obtain ⟨hd,hp⟩ := (distanceParentTest_iff M b hroot).mp (fun v => (h v).1)
    have hs := (subtreeTest_iff M b hd hp .subtreeSize (fun _ => 1)).mp (fun v => (h v).2.1)
    have hn := (namesTest_iff M b hd hp hroot).mp (fun v => (h v).2.2.1)
    have hr : (b M.root).1 = true := by simp [hroot,RootedMap.typeAt]
    exact ⟨⟨hd,hs,hn⟩,hp,(h M.root).2.2.2 hr⟩
  · rintro ⟨ht,hp,hcap⟩
    have hdist := (distanceParentTest_iff M b hroot).mpr ⟨ht.distances,hp⟩
    have hs := (subtreeTest_iff M b ht.distances hp .subtreeSize (fun _ => 1)).mpr ht.sizes
    have hn := (namesTest_iff M b ht.distances hp hroot).mpr ht.names
    refine fun v => ⟨hdist v,hs v,hn v,fun hv => ?_⟩
    change (b v).1 = true at hv
    obtain rfl : v = M.root := by simpa [hroot,RootedMap.typeAt] using hv
    exact hcap

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabelsStar.lean
section

/-! # The tree and Euler part of the uniform vertex table -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize
open RootedMap (Certificate)

variable {N : ℕ}

/-- Euler's integer equation, read on the root label. The one-vertex map has
one exterior face. -/
def eulerTest (x : BaseAlphabet N) : Prop :=
  x.1 = true → (vertexVal x .subtreeSize : ℤ) - vertexVal x .subtreeEdges +
    (if baseDegree x = 0 then 1 else vertexVal x .subtreeFaces : ℕ) = 2

/-- The tests which use only the centered one-step view. -/
def starTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  treeTest z ∧ faceTest z ∧ subtreeTest .subtreeEdges (tailCount z.1) z ∧
    subtreeTest .subtreeFaces (markedCount z.1) z ∧ eulerTest z.1

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable {K : ℕ} {ε : ℝ} (b : V → BaseAlphabet N)

/-- Unpack all numerical fields. Walking to a claimed minimum is defined for
any input, and the face tests ensure that it reaches the claimed coordinates. -/
def unpack : Certificate V E where
  toTreeNameRecord := treeRecord b
  face := decodeFace M.num.rotation.picture.face (atDart M b (fun x i => portVal x i .forwardDistance))
  edges v := vertexVal (b v) .subtreeEdges
  faces v := vertexVal (b v) .subtreeFaces
  patch v := (vertexVal (b v) .removalRound,vertexVal (b v) .patchName)

def TypesAgree : Prop :=
  ∀ v, (b v).1 = (M.typeAt v).root ∧ (b v).2.1 = RootedMap.paddedDirection (M.typeAt v)

/-- Decoding valid star records leaves only the bounded-neighborhood patch
predicate to complete the certificate. -/
theorem unpack_checked (ht : TypesAgree M b)
    (hs : ∀ v, starTest (PortView.actual M.slots b 1 v)) :
    ∃ hn : M.NameChecks (treeRecord b),
      ∀ K ε, RecordsValid ⟨_,hn.name_injective⟩ (candidatesOn M.graph.tail M.graph.head K ε)
        Finset.univ N (unpack M b).patch → M.CertificateChecks N K ε (unpack M b) := by
  obtain ⟨hn,hp,hcap⟩ := (treeTest_iff M b (fun v => (ht v).1)).mp (fun v => (hs v).1)
  refine ⟨hn, fun K ε patch => ?_⟩
  obtain ⟨hf,-⟩ := (faceTest_iff M b (fun v => (ht v).2)).mp (fun v => (hs v).2.1)
  let := M.graph.namedPortOrder ⟨_,hn.name_injective⟩ M.slots
  have ho := selfKey_strictMono M b hn.name_injective
  have valid := decodeFace_valid _ _ _ _ ho hf
  have he (v : V) := tailCount_eq M b (fun w => (ht w).2) v
  have hm (v : V) := markedCount_eq M b (fun w => (ht w).2) ho.injective
    (f := (unpack M b).face) (fun p => (hf.hit _ _ _ _ p).symm) v
  have hE := (subtreeTest_iff M b hn.distances hp .subtreeEdges _).mp (fun v => (hs v).2.2.1)
  have hF := (subtreeTest_iff M b hn.distances hp .subtreeFaces _).mp (fun v => (hs v).2.2.2.1)
  have hr : (b M.root).1 = true := by rw [(ht _).1]; simp [RootedMap.typeAt]
  have heu := (hs M.root).2.2.2.2 hr
  refine ⟨hn,hcap,valid,?_,?_,?_,patch⟩
  · intro v
    simpa only [PortView.actual,he,unpack] using hE v
  · intro v
    simpa only [PortView.actual,hm,unpack] using hF v
  · change (vertexVal (b M.root) .subtreeSize : ℤ) - vertexVal (b M.root) .subtreeEdges +
      (if Fintype.card (M.graph.Port M.root) = 0 then 1 else vertexVal (b M.root) .subtreeFaces : ℕ) = 2
    change (vertexVal (b M.root) .subtreeSize : ℤ) - vertexVal (b M.root) .subtreeEdges +
      (if baseDegree (b M.root) = 0 then 1 else vertexVal (b M.root) .subtreeFaces : ℕ) = 2 at heu
    rwa [baseDegree_eq _ _ (ht _).2] at heu

/-- Packing after a successful decode reproduces every field, including the
three padded zeros at each vacant slot. -/
theorem encode_unpack_eq (hN : 1 ≤ N) (ht : TypesAgree M b)
    (hs : ∀ v, starTest (PortView.actual M.slots b 1 v))
    (h : M.CertificateChecks N K ε (unpack M b)) : M.encodeBase hN h = b := by
  obtain ⟨_,hp,_⟩ := (treeTest_iff M b (fun v => (ht v).1)).mp (fun v => (hs v).1)
  obtain ⟨hf,hvac⟩ := (faceTest_iff M b (fun v => (ht v).2)).mp (fun v => (hs v).2.1)
  funext v
  apply Prod.ext (ht v).1.symm
  apply Prod.ext (ht v).2.symm
  funext f
  apply Fin.ext
  cases f with
  | inl s =>
    cases s with
    | parentPort => exact (hp v).symm
    | _ => rfl
  | inr s =>
    rcases s with ⟨i,j⟩
    change M.portField (c := unpack M b) v i j = portVal (b v) i j
    by_cases hi : ∃ p, M.slots v p = i
    · obtain ⟨p,rfl⟩ := hi
      rcases p with ⟨d,rfl⟩
      have he := hf.hit _ _ _ _ d
      cases j with
      | minimumVertex =>
        simpa [RootedMap.portField, slotFace_port, dartCode, unpack, decodeFace,
          atDart, selfKey, faceKey, treeRecord] using congrArg (fun k : FaceKey => (ofLex k).1) he
      | minimumPort =>
        simp only [RootedMap.portField, slotFace_port]
        exact congrArg (fun k : FaceKey => (ofLex k).2) he
      | forwardDistance =>
        simp only [RootedMap.portField, slotFace_port, unpack, decodeFace]
        rfl
    · cases j <;> simp [RootedMap.portField, slotFace_none _ _ _ _ _ _ hi, hvac _ _ hi]

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabelsStarEncoding.lean
section

/-! # Completeness of the tree, face, and Euler checks on encoded records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable {N K : ℕ} {ε : ℝ} {c : RootedMap.Certificate V E}

/-- A simultaneous certificate satisfies every one-step vertex test after its
named darts and tree fields have been packed in the common bounded alphabet. -/
theorem encode_starTest (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) :
    starTest (PortView.actual M.slots (M.encodeBase hN h) 1 v) := by
  let b := M.encodeBase hN h
  have ht : TypesAgree M b := fun _ => ⟨rfl,rfl⟩
  have hn : M.NameChecks (treeRecord b) := h.tree
  have hp (w : V) : vertexVal (b w) .parentPort = parentCode M _ hn.distances w := rfl
  have tree := (treeTest_iff M b (fun w => (ht w).1)).mpr ⟨hn,hp,h.cap⟩
  let := M.graph.namedPortOrder ⟨c.name,h.tree.name_injective⟩ M.slots
  have ho := selfKey_strictMono M b hn.name_injective
  have hclaim (d : E × Bool) : atDart M b faceKey d = atDart M b selfKey (c.face d).1 := by
    change toLex (M.portField (c := c) _ _ .minimumVertex, M.portField (c := c) _ _ .minimumPort) = _
    simp only [RootedMap.portField,slotFace_port]
    rfl
  have hdist (d : E × Bool) :
      atDart M b (fun x i => portVal x i .forwardDistance) d = (c.face d).2 := by
    change M.portField (c := c) _ _ .forwardDistance = _
    simp only [RootedMap.portField,slotFace_port]
  have face : ∀ w, faceTest (PortView.actual M.slots b 1 w) := by
    apply (faceTest_iff M b (fun w => (ht w).2)).mpr
    refine ⟨?_,?_⟩
    · rw [funext hclaim,funext hdist]
      exact codedFaceEquations_of_valid _ _ ho h.face
    · intro w i hi f
      change M.portField (c := c) w i f = 0
      cases f <;> simp [RootedMap.portField,slotFace_none _ _ _ _ _ _ hi]
  have edgeWeights := tailCount_eq M b (fun w => (ht w).2)
  have faceWeights := markedCount_eq M b (fun w => (ht w).2) ho.injective hclaim
  refine ⟨tree v,face v,?_,?_,?_⟩
  · change subtreeTest .subtreeEdges (tailCount (b v)) (PortView.actual M.slots b 1 v)
    rw [edgeWeights]
    exact (subtreeTest_iff M b hn.distances hp .subtreeEdges (edgeWeight M.graph)).mpr h.edges v
  · change subtreeTest .subtreeFaces (markedCount (b v)) (PortView.actual M.slots b 1 v)
    rw [faceWeights]
    exact (subtreeTest_iff M b hn.distances hp .subtreeFaces (faceWeight M.graph c.face)).mpr h.faces v
  · intro hr
    have hroot : v = M.root := decide_eq_true_iff.mp hr
    subst v
    change (c.size M.root : ℤ) - c.edges M.root +
      (if baseDegree (b M.root) = 0 then 1 else c.faces M.root : ℕ) = 2
    rw [baseDegree_eq _ _ (ht _).2]
    exact h.euler

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabels.lean
section

/-! # The unique, logarithmic-size local certificate for spherical maps

This is the map-labels lemma of the sharp planar restriction paper. The
vertex and edge predicates are fixed for the entire sum over maps. The
port positions at the two ends retain both incidences of a loop.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize PlanarPatch

universe u v

/-- Full certificate alphabet at cap `N` and patch-size cutoff `K`. -/
abbrev Label (N K : ℕ) := PortView (BaseAlphabet N) (2*K+2)

/-- The common predicate on a full view. -/
def viewTest {N : ℕ} (K : ℕ) (ε : ℝ) (z : Label N K) : Prop :=
  starTest (PortView.shorten (show 1 ≤ 2*K+2 by omega) z) ∧ patchValid K ε z

/-- The vertex predicate sees only the type and label. The edge predicate
sees the two endpoint slots and labels. -/
def tests (N K : ℕ) (ε : ℝ) : MapLabelTests (Label N K) :=
  MapLabelTests.views (2*K+1) (viewTest K ε)

def vertexName {N K : ℕ} (z : Label N K) : ℕ := vertexVal z.1 .preorderName
def patchName {N K : ℕ} (z : Label N K) : ℕ := vertexVal z.1 .patchName

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) {N K : ℕ} {ε : ℝ}

/-- A passing label assignment is exactly the full encoding of a checked
certificate. This correspondence includes all padding and suffix fields. -/
theorem pass_iff_encode (hN : 1 ≤ N) (z : V → Label N K) :
    (tests N K ε).Pass M z ↔ ∃ c : RootedMap.Certificate V E, ∃ h : M.CertificateChecks N K ε c,
      z = PortView.actual M.slots (M.encodeBase hN h) (2*K+2) := by
  rw [tests, MapLabelTests.pass_views_iff]
  constructor
  · rintro ⟨hz,hv⟩
    let b := fun v => (z v).1
    have he : z = PortView.actual M.slots b (2*K+2) := hz
    have ht : TypesAgree M b := fun v => (hv v).2
    have hs (v : V) : starTest (PortView.actual M.slots b 1 v) := by
      have h := (hv v).1.1
      rw [he, PortView.shorten_actual] at h
      exact h
    obtain ⟨hn,hcheck⟩ := unpack_checked M b ht hs
    have hp := (patchValid_actual_iff M b hn.name_injective K ε).mp
      (fun v => he ▸ (hv v).1.2)
    have hc := hcheck K ε hp
    exact ⟨unpack M b, hc, by rw [encode_unpack_eq M b hN ht hs hc]; exact he⟩
  · rintro ⟨c,h,rfl⟩
    let b := M.encodeBase hN h
    have hp := (patchValid_actual_iff M b h.tree.name_injective K ε).mpr h.patches
    refine ⟨rfl,fun v => ⟨⟨?_,hp v⟩,rfl,rfl⟩⟩
    change starTest (PortView.shorten _ (PortView.actual M.slots b (2*K+2) v))
    rw [PortView.shorten_actual]
    exact encode_starTest M hN h v

/-- The patch identifier and vertex name are visible at the center of every view. -/
theorem pass_partition (hN : 1 ≤ N) (z : V → Label N K) (hz : (tests N K ε).Pass M z)
    (hcand : M.HasCandidates K ε) :
    Function.Injective (fun v => vertexName (z v)) ∧
    (∀ v, Connected M.graph.tail M.graph.head (RootedMap.patchFiber (fun x => patchName (z x)) v) ∧
      (RootedMap.patchFiber (fun x => patchName (z x)) v).card ≤ K) ∧
    ((Finset.univ.filter (fun e : E => patchName (z (M.graph.tail e)) ≠
        patchName (z (M.graph.head e)))).card : ℝ) ≤ ε * Fintype.card V := by
  obtain ⟨c,h,rfl⟩ := (pass_iff_encode M hN z).mp hz
  exact ⟨h.tree.name_injective, h.partition M hcand⟩

variable [DecidableEq E]

/-- A passing label forces the vertex cap and the exact genus-zero condition. -/
theorem pass_member (hN : 1 ≤ N) (z : V → Label N K) (hz : (tests N K ε).Pass M z) :
    Fintype.card V ≤ N ∧ M.Spherical := by
  obtain ⟨_,h,_⟩ := (pass_iff_encode M hN z).mp hz
  exact h.member M

/-- On a member of the family, even the numerical records and their padded
views admit exactly one assignment. -/
theorem existsUnique_passing (hN : 1 ≤ N) (hs : M.Spherical) (hcap : Fintype.card V ≤ N)
    (hcand : M.HasCandidates K ε) : ∃! z : V → Label N K, (tests N K ε).Pass M z := by
  obtain ⟨c,h,hu⟩ := M.existsUnique_certificate hcap hs hcand
  refine ⟨_,(pass_iff_encode M hN _).mpr ⟨c,h,rfl⟩,fun y hy => ?_⟩
  obtain ⟨c',h',rfl⟩ := (pass_iff_encode M hN y).mp hy
  cases hu c' h'
  rfl

/-- Sharp map-labels lemma. The patch bound depends only on the positive edge
budget. The verifier is uniform over all finite connected rooted port graphs,
and the logarithmic bit bound applies to its entire label. -/
theorem map_labels (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N : ℕ, 1 ≤ N →
      Nonempty (Label N K ↪ (Fin ((80*5^(2*K+2))*Nat.clog 2 (2*N)) → Bool)) ∧
      ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (M : RootedMap V E),
        ((∃ z, (tests N K ε).Pass M z) ↔ Fintype.card V ≤ N ∧ M.Spherical) ∧
        (Fintype.card V ≤ N → M.Spherical → ∃! z, (tests N K ε).Pass M z) ∧
        ∀ z, (tests N K ε).Pass M z →
          Function.Injective (fun v => vertexName (z v)) ∧
          (∀ v, Connected M.graph.tail M.graph.head (RootedMap.patchFiber (fun x => patchName (z x)) v) ∧
            (RootedMap.patchFiber (fun x => patchName (z x)) v).card ≤ K) ∧
          ((Finset.univ.filter (fun e : E => patchName (z (M.graph.tail e)) ≠
            patchName (z (M.graph.head e)))).card : ℝ) ≤ ε * Fintype.card V := by
  obtain ⟨K,hK⟩ := uniform_spherical_candidates.{u,v} ε hε
  refine ⟨K,fun N hN => ⟨exists_full_view_encoding hN K,?_⟩⟩
  intro V E _ _ _ _ M
  have cand (hs : M.Spherical) : M.HasCandidates K ε :=
    hK V E M.graph M.num.rotation (underlying_connected_of_connectedFrom _ _ M.connected) hs M.degree
  have uniq (hcap : Fintype.card V ≤ N) (hs : M.Spherical) := existsUnique_passing M hN hs hcap (cand hs)
  exact ⟨⟨fun ⟨z,hz⟩ => pass_member M hN z hz, fun ⟨hcap,hs⟩ => (uniq hcap hs).exists⟩,uniq,
    fun z hz => pass_partition M hN z hz (cand (pass_member M hN z hz).2)⟩

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementPatchIds.lean
section

/-! # Recovering the canonical old patches after expansion

Labels in a copied old record give all its vertices one patch identifier.
Different records might initially advertise the same identifier. On the
assembled graph, every boundary edge changes identifier. A walk inside a
certified identifier class must therefore stay in one occurrence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} (C : StubPairing S) (P : ∀ j, OpenPiece (S j))
  {I : Type*} (patchId : J → I)
  (crossId : ∀ e, patchId (C.ends (e,false)).1 ≠ patchId (C.ends (e,true)).1)

include crossId in
private theorem same_occurrence_on_edge {x y : Vertex P}
    (h : (PlanarPatch.underlying (C.assemble P).tail (C.assemble P).head).Adj x y)
    (hid : patchId x.1 = patchId y.1) : x.1 = y.1 := by
  obtain ⟨_, e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · rcases e with e | ⟨j,d⟩
    · exact (crossId e hid).elim
    · rfl
  · rcases e with e | ⟨j,d⟩
    · exact (crossId e hid.symm).elim
    · rfl

variable [Fintype J]

/-- The certified class containing a given old vertex. -/
def idFiber (report : Vertex P → I) (v : Vertex P) : Finset (Vertex P) :=
  Finset.univ.filter fun w => report w = report v

/-- The vertex set of the old occurrence inserted from a single record. -/
def occurrenceBlock (j : J) : Finset (Vertex P) := Finset.univ.filter fun x => x.1 = j

variable (report : Vertex P → I) (saved : ∀ v, report v = patchId v.1)
  (connected : ∀ v, PlanarPatch.Connected (C.assemble P).tail (C.assemble P).head (idFiber P report v))

include saved crossId connected in
/-- Connectedness of an identifier class and the unequal-identifier check
on exterior edges force two vertices of that class into the same occurrence. -/
theorem same_occurrence_iff (v w : Vertex P) : report v = report w ↔ v.1 = w.1 := by
  constructor
  · intro h
    let B := idFiber P report v
    let G := (PlanarPatch.underlying (C.assemble P).tail (C.assemble P).head).induce (B : Set (Vertex P))
    have mem (x : B) : report x.val = report v := (Finset.mem_filter.mp x.property).2
    have localEq {a b : B} (edge : G.Adj a b) : a.val.1 = b.val.1 := by
      apply same_occurrence_on_edge C P patchId crossId edge
      exact ((saved a.val).symm.trans (mem a)).trans ((mem b).symm.trans (saved b.val))
    let a : B := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let b : B := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩⟩
    have walk : G.Reachable a b := (connected v).preconnected a b
    rw [SimpleGraph.reachable_eq_reflTransGen] at walk
    have same {x y : B} (p : Relation.ReflTransGen G.Adj x y) : x.val.1 = y.val.1 := by
      induction p with
      | refl => rfl
      | tail _ e ih => exact ih.trans (localEq e)
    exact same walk
  · intro h
    rw [saved, saved, h]

include saved crossId connected in
/-- An actual vertex in each old record lets us conclude global injectivity
of the occurrence identifiers. -/
theorem patchId_injective (nonempty : ∀ j, Nonempty (P j).Vertex) : Function.Injective patchId := by
  intro i j h
  let v : Vertex P := ⟨i,(nonempty i).some⟩
  let w : Vertex P := ⟨j,(nonempty j).some⟩
  exact (same_occurrence_iff C P patchId crossId report saved connected v w).mp
    ((saved v).trans (h.trans (saved w).symm))

include saved crossId connected in
/-- Every certified patch fibre equals the full advertised occurrence. -/
theorem idFiber_eq_occurrenceBlock (v : Vertex P) :
    idFiber P report v = occurrenceBlock P v.1 := by
  ext w
  simp [idFiber, occurrenceBlock, same_occurrence_iff C P patchId crossId report saved connected]

include saved crossId connected in
/-- If the certified fibres belong to the canonical partition, its entire
family is exactly the advertised old occurrences. -/
theorem blocks_eq_occurrences [DecidableEq (Vertex P)] (nonempty : ∀ j, Nonempty (P j).Vertex)
    (blocks : Finset (Finset (Vertex P)))
    (disjoint : (↑blocks : Set (Finset (Vertex P))).PairwiseDisjoint id)
    (inhabited : ∀ B ∈ blocks, B.Nonempty) (fibres : ∀ v, idFiber P report v ∈ blocks) :
    blocks = Finset.univ.image (occurrenceBlock P) := by
  have occurs (i : J) : occurrenceBlock P i ∈ blocks := by
    let v : Vertex P := ⟨i,(nonempty i).some⟩
    exact (idFiber_eq_occurrenceBlock C P patchId crossId report saved connected v) ▸ fibres v
  ext B
  constructor
  · intro hB
    obtain ⟨v,hv⟩ := inhabited B hB
    have hv' : v ∈ occurrenceBlock P v.1 := by simp [occurrenceBlock]
    refine Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint (occurs v.1) hB hne) hv' hv
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact occurs j

section Certificate
open PlanarPatch

variable [DecidableEq (Vertex P)] [DecidableEq (C.Edge P)]

/-- Applying the canonical old certificate to the expanded graph identifies
each occurrence injectively and recovers precisely its canonical vertex block.
The old patch records only have to agree locally on their identifier. -/
theorem certificate_recovers_occurrences (M : RootedMap (Vertex P) (C.Edge P))
    (assembled : M.graph = C.assemble P) {N K : ℕ} {ε : ℝ}
    {c : RootedMap.Certificate (Vertex P) (C.Edge P)} (pass : M.CertificateChecks N K ε c)
    (candidates : M.HasCandidates K ε) (name : J → ℕ)
    (boundary : ∀ e, name (C.ends (e,false)).1 ≠ name (C.ends (e,true)).1)
    (agree : ∀ v : Vertex P, (c.patch v).2 = name v.1) (nonempty : ∀ j, Nonempty (P j).Vertex) :
    Function.Injective name ∧
      canonicalBlocks ⟨c.name,pass.tree.name_injective⟩ M.graph.tail M.graph.head K ε Finset.univ N =
        Finset.univ.image (occurrenceBlock P) := by
  let n := fun v : Vertex P => (c.patch v).2
  have hf (v : Vertex P) : idFiber P n v = RootedMap.patchFiber n v := by
    ext x
    simp [idFiber, RootedMap.patchFiber]
  have hconn (v : Vertex P) : Connected (C.assemble P).tail (C.assemble P).head (idFiber P n v) := by
    rw [← assembled, hf]
    exact ((pass.partition M candidates).1 v).1
  refine ⟨patchId_injective C P name boundary n agree hconn nonempty, ?_⟩
  let key : Vertex P ↪ ℕ := ⟨c.name,pass.tree.name_injective⟩
  have cap : (Finset.univ : Finset (Vertex P)).card ≤ N := by simpa using (pass.member M).1
  obtain ⟨_, hd, hb, _⟩ := (canonical_peeling key M.graph.tail M.graph.head K ε Finset.univ
    (fun R _ => candidates R) cap).partition
  apply blocks_eq_occurrences C P name boundary n agree hconn nonempty _ hd (fun B h => (hb B h).1)
  intro v
  rw [hf]
  exact pass.patchFiber_mem M candidates v

/-- For the actual finite alphabet, the old vertex and edge tests alone
supply the decoded certificate, its spherical-map membership, and the
canonical partition asserted above. -/
theorem passing_recovers_occurrences (M : RootedMap (Vertex P) (C.Edge P))
    (assembled : M.graph = C.assemble P) {N K : ℕ} {ε : ℝ} (hN : 1 ≤ N)
    (labels : Vertex P → MapLabels.Label N K) (pass : (MapLabels.tests N K ε).Pass M labels)
    (candidates : M.HasCandidates K ε) (name : J → ℕ)
    (boundary : ∀ e, name (C.ends (e,false)).1 ≠ name (C.ends (e,true)).1)
    (agree : ∀ v : Vertex P, MapLabels.patchName (labels v) = name v.1)
    (nonempty : ∀ j, Nonempty (P j).Vertex) :
    (Fintype.card (Vertex P) ≤ N ∧ M.Spherical) ∧ Function.Injective name ∧
      canonicalBlocks ⟨fun v => MapLabels.vertexName (labels v),
        (MapLabels.pass_partition M hN labels pass candidates).1⟩
        M.graph.tail M.graph.head K ε Finset.univ N = Finset.univ.image (occurrenceBlock P) := by
  refine ⟨MapLabels.pass_member M hN labels pass,?_⟩
  obtain ⟨c,h,rfl⟩ := (MapLabels.pass_iff_encode M hN labels).mp pass
  exact certificate_recovers_occurrences C P M assembled h candidates name boundary agree nonempty

end Certificate
end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PlanarPatchRecordChecks.lean
section

/-! # Verification of the extracted patch records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {n K : ℕ} (M : RootedMap V E) (old : Fin n ↪ V)
  (z : V → A) (hn : 0 < n) (hk : n ≤ K)

/-- The wire denoted by a nonfixed outgoing dart in the old record. -/
def originalEdge (e : (ofSlots M old z hn hk).shape.Wire) : E := (actual M old e.val).1

theorem wire_darts (e : (ofSlots M old z hn hk).shape.Wire) (b : Bool) :
    actual M old ((ofSlots M old z hn hk).shape.read (.inl (e,b))) =
      (originalEdge M old z hn hk e,b) := by
  have ht : actual M old e.val = (originalEdge M old z hn hk e,false) := Prod.ext rfl e.property.2
  cases b with
  | false => exact ht
  | true => exact (actual_partner M old e.property.1).trans (congrArg cross ht)

theorem wire_incidence (e : (ofSlots M old z hn hk).shape.Wire) (b : Bool) :
    M.graph.vertex (originalEdge M old z hn hk e) b =
      old ((ofSlots M old z hn hk).toPiece.graph.vertex e b) := by
  let s := (ofSlots M old z hn hk).shape
  exact ((congrArg (fun d : E × Bool => M.graph.vertex d.1 d.2)
    (wire_darts M old z hn hk e b)).symm.trans (actual_owner M old _)).trans
    (congrArg old (s.read_internal_owner e b))

/-- Every internal wire has one record endpoint pair. This includes parallel
wires and the two differently numbered ends of a loop. -/
theorem existsUnique_wire (e : E) (ht : ∃ i, old i = M.graph.tail e)
    (hh : ∃ i, old i = M.graph.head e) :
    ∃! w, originalEdge M old z hn hk w = e := by
  obtain ⟨p,hp⟩ := (actual_range M old (e,false)).mpr ht
  obtain ⟨q,hq⟩ := (actual_range M old (e,true)).mpr hh
  have hc : actual M old q = cross (actual M old p) := by rw [hp,hq]; rfl
  have he : partner M old p ≠ p := fun h => (partner_fixed_iff M old p).1 h ⟨q,hc⟩
  refine ⟨⟨p,he,congrArg Prod.snd hp⟩,congrArg Prod.fst hp,?_⟩
  intro w hw
  exact Subtype.ext (actual_injective M old ((wire_darts M old z hn hk w false).trans
    ((congrArg (fun t => (t,false)) hw).trans hp.symm)))

/-- Read-back from the internal pair table has exactly the original oriented
edge incidences. -/
theorem exists_wire_iff (i j : Fin n) :
    (∃ w, (ofSlots M old z hn hk).toPiece.graph.tail w = i ∧
      (ofSlots M old z hn hk).toPiece.graph.head w = j) ↔
    ∃ e, M.graph.tail e = old i ∧ M.graph.head e = old j := by
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨_, wire_incidence M old z hn hk w false, wire_incidence M old z hn hk w true⟩
  · rintro ⟨e,ht,hh⟩
    obtain ⟨w,hw,_⟩ := existsUnique_wire M old z hn hk e ⟨i,ht.symm⟩ ⟨j,hh.symm⟩
    refine ⟨w,old.injective ?_,old.injective ?_⟩
    · exact (wire_incidence M old z hn hk w false).symm.trans (hw ▸ ht)
    · exact (wire_incidence M old z hn hk w true).symm.trans (hw ▸ hh)

/-- The internal graph of the record is the induced graph of the patch,
with its vertices in certified name order. -/
def inducedIso (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty) (hk : P.card ≤ K) :
    let R := extract M z P name hn hk
    PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head ≃g
      (PlanarPatch.underlying M.graph.tail M.graph.head).induce (P : Set V) where
  toEquiv := slotOrder P name
  map_rel_iff' := by
    intro i j
    let f := slots P name
    let R := extract M z P name hn hk
    change (f i ≠ f j ∧ ∃ e, (M.graph.tail e = f i ∧ M.graph.head e = f j) ∨
      (M.graph.tail e = f j ∧ M.graph.head e = f i)) ↔
      i ≠ j ∧ ∃ w, (R.toPiece.graph.tail w = i ∧ R.toPiece.graph.head w = j) ∨
        (R.toPiece.graph.tail w = j ∧ R.toPiece.graph.head w = i)
    have hij := exists_wire_iff M f z (Finset.card_pos.mpr hn) hk i j
    have hji := exists_wire_iff M f z (Finset.card_pos.mpr hn) hk j i
    simp only [ne_eq, exists_or]
    exact Iff.and (not_congr f.injective.eq_iff) (hij.symm.or hji.symm)

theorem actual_slot (p : PatchDart (fun i => M.typeAt (old i))) :
    (M.slots _ ⟨actual M old p,rfl⟩).val = p.2.val := by
  let q := (M.num _).symm p.2
  have hslot {v w : V} (p : M.graph.Port v) (q : M.graph.Port w) (h : p.val = q.val) :
      (M.slots v p).val = (M.slots w q).val := by
    rcases p with ⟨p,rfl⟩
    rcases q with ⟨q,rfl⟩
    change p = q at h
    subst q
    rfl
  refine (hslot (⟨actual M old p,rfl⟩ : M.graph.Port _) q rfl).trans ?_
  change ((M.num _) ((M.num _).symm p.2)).val = p.2.val
  exact congrArg Fin.val ((M.num (old p.1)).apply_symm_apply p.2)

/-- An actual connected patch of a passing map, sorted by its certified
names and with one common identifier, passes every test inside its record. -/
theorem extract_valid {I : Type*} (T : MapLabelTests A) (pass : T.Pass M z)
    (P : Finset V) (hconn : PlanarPatch.Connected M.graph.tail M.graph.head P)
    (hn : P.Nonempty) (hk : P.card ≤ K) (readName : A → ℕ) (name : V ↪ ℕ)
    (hnames : ∀ v, readName (z v) = name v) (patch : A → I)
    (hpatch : ∀ v ∈ P, ∀ w ∈ P, patch (z v) = patch (z w)) :
    (extract M z P name hn hk).Valid readName patch T.vertex T.edge := by
  let f := slots P name
  let R := extract M z P name hn hk
  refine ⟨?_,?_,(inducedIso M z P name hn hk).connected_iff.mpr hconn,?_,?_,?_⟩
  · change StrictMono (fun i => readName (z (f i)))
    intro i j hij
    change readName (z (f i)) < readName (z (f j))
    rw [hnames (f i), hnames (f j)]
    exact slotOrder_strict P name hij
  · exact fun i j => hpatch _ (slotOrder P name i).property _ (slotOrder P name j).property
  · intro i j hi hj
    apply f.injective
    exact (of_decide_eq_true hi).trans (of_decide_eq_true hj).symm
  · exact fun i => pass.1 _
  · intro w
    let e := originalEdge M f z (Finset.card_pos.mpr hn) hk w
    have hd (b : Bool) := wire_darts M f z (Finset.card_pos.mpr hn) hk w b
    have hv (b : Bool) := wire_incidence M f z (Finset.card_pos.mpr hn) hk w b
    have hs (b : Bool) : (M.slots _ ⟨(e,b),rfl⟩).val = (R.shape.read (.inl (w,b))).2.val :=
      (congrArg (fun d : E × Bool => (M.slots _ ⟨d,rfl⟩).val) (hd b).symm).trans (actual_slot M f _)
    have h := pass.2 e
    change T.edge _ _ (z (f (R.toPiece.graph.tail w))) (z (f (R.toPiece.graph.head w)))
    convert h using 1
    · exact Fin.ext (hs false).symm
    · exact Fin.ext (hs true).symm
    · exact congrArg z (hv false).symm
    · exact congrArg z (hv true).symm

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI

end

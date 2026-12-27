-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap
import OAI.Geometry.HyperbolicGroups.IndexedFillingValue
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTriangleTable
import OAI.LinearAlgebra.SpectralBooks.PortWiring
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramActionBits
import OAI.LinearAlgebra.SpectralBooks.PlanarBookConstruction
import Mathlib.Data.Nat.Log

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RootedMapRelabel.lean
section

/-! # Relabelling a rooted spherical map

Bijections of the vertex and edge names transport the whole map, including
the rotations induced by its ordered ports. In particular any finite spherical
map on arbitrary types has a representative in the finite sum.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PortGraph

variable {V E W D : Type*}

/-- Restrict bijective vertex and edge names to the ports incident to a vertex. -/
def incidentEquiv {G : PortGraph V E} {H : PortGraph W D} (a : V ≃ W) (b : E ≃ D)
    (inc : ∀ e t, a (G.vertex e t) = H.vertex (b e) t) (v : V) :
    G.Port v ≃ H.Port (a v) where
  toFun p := ⟨(b p.val.1, p.val.2), (inc _ _).symm.trans (congrArg a p.property)⟩
  invFun p := ⟨(b.symm p.val.1, p.val.2), a.injective (by simpa only [inc, b.apply_symm_apply] using p.property)⟩
  left_inv p := Subtype.ext (Prod.ext (b.symm_apply_apply _) rfl)
  right_inv p := Subtype.ext (Prod.ext (b.apply_symm_apply _) rfl)

namespace RootedMap

variable [Fintype V] [Fintype E] [DecidableEq V]
variable [Fintype W] [Fintype D] [DecidableEq W]

omit [Fintype W] in
private theorem slot_val_eq {G : PortGraph W D} (n : G.Numbering) {v w : W}
      (p : G.Port v) (q : G.Port w) (h : p.val = q.val) : (n v p).val = (n w q).val := by
    rcases p with ⟨p,rfl⟩
    rcases q with ⟨q,rfl⟩
    change p = q at h
    subst q
    rfl

namespace Iso

variable {M : RootedMap V E} {H : RootedMap W D} (f : M.Iso H)

abbrev portEquiv (v : V) : M.graph.Port v ≃ H.graph.Port (f.vertex v) :=
  incidentEquiv f.vertex f.edge f.incidence v

/-- A corresponding port retains its number. -/
theorem map_num (v : V) (p : M.graph.Port v) :
    (M.num v p).val = (H.num _ (f.portEquiv v p)).val := by
  rcases p with ⟨⟨e,t⟩,rfl⟩
  calc
    _ = H.portNumber (f.edge e) t := f.number e t
    _ = _ := slot_val_eq H.num ⟨_,rfl⟩ (f.portEquiv _ ⟨(e,t),rfl⟩) rfl
/-- The edge-name bijection commutes with cyclic successor on ports. -/
theorem turn (p : E × Bool) :
    (f.edge.prodCongr (Equiv.refl Bool)) (M.num.turn p) =
      H.num.turn ((f.edge.prodCongr (Equiv.refl Bool)) p) := by
  let v := M.graph.vertex p.1 p.2
  let q : M.graph.Port v := ⟨p,rfl⟩
  have hsucc : f.portEquiv v (M.num.successor v q) =
      H.num.successor _ (f.portEquiv v q) := by
    apply (H.num _).injective
    apply Fin.ext
    rw [← f.map_num, Numbering.successor, Numbering.successor]
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact rotate_eq (Fintype.card_congr (f.portEquiv v)) (f.map_num v q)
  have h := congrArg Subtype.val hsucc
  rw [M.num.turn_port q]
  exact h.trans (H.num.turn_port (f.portEquiv v q)).symm
where
  rotate_eq {n m : ℕ} (h : n = m) {i : Fin n} {j : Fin m} (hij : i.val = j.val) :
      (finRotate n i).val = (finRotate m j).val := by
    subst m
    rw [Fin.ext hij]

include f in
/-- An isomorphism intertwines both cross and turn, so it preserves genus. -/
theorem spherical_iff [DecidableEq E] [DecidableEq D] : M.Spherical ↔ H.Spherical := by
  apply HyperbolicObstruction.PictureSwitch.PictureMap.genusZero_equiv _ _
    (f.edge.prodCongr (Equiv.refl Bool))
  · intro p
    exact f.turn (cross p)
  · exact fun _ => rfl

end Iso

variable (M : RootedMap V E) (a : V ≃ W) (b : E ≃ D)

/-- Transport of the two endpoint functions along names. -/
def relabelGraph : PortGraph W D where
  tail d := a (M.graph.tail (b.symm d))
  head d := a (M.graph.head (b.symm d))

omit [Fintype W] [Fintype D] [DecidableEq W] in
theorem relabelGraph_vertex (d : D) (t : Bool) :
    (M.relabelGraph a b).vertex d t = a (M.graph.vertex (b.symm d) t) := by
  cases t <;> rfl

private def originalPorts (w : W) : (M.relabelGraph a b).Port w ≃ M.graph.Port (a.symm w) :=
  incidentEquiv a.symm b.symm (by intro d t; rw [M.relabelGraph_vertex, a.symm_apply_apply]) w

/-- Give the relabelled ports their original consecutive numbers. -/
def relabel (M : RootedMap V E) (a : V ≃ W) (b : E ≃ D) : RootedMap W D where
  graph := M.relabelGraph a b
  root := a M.root
  num w := ((M.originalPorts a b w).trans (M.num _)).trans
    (finCongr (Fintype.card_congr (M.originalPorts a b w)).symm)
  degree w := (Fintype.card_congr (M.originalPorts a b w)).trans_le (M.degree _)
  connected w := by
    rw [← a.apply_symm_apply w]
    apply Relation.ReflTransGen.lift a _ _ _ (M.connected _)
    rintro x y ⟨e,t,rfl,rfl⟩
    exact ⟨b e,t,by simp [M.relabelGraph_vertex],by simp [M.relabelGraph_vertex]⟩

/-- Relabelling is a map isomorphism. -/
def relabelIso : M.Iso (M.relabel a b) where
  vertex := a
  edge := b
  incidence e t := by
    change _ = (M.relabelGraph a b).vertex _ _
    rw [M.relabelGraph_vertex, b.symm_apply_apply]
  root := rfl
  number e t := by
    change (M.num _ ⟨(e,t),rfl⟩).val =
      (M.num _ ((M.originalPorts a b _) ⟨(b e,t),rfl⟩)).val
    exact slot_val_eq M.num _ _ (Prod.ext (b.symm_apply_apply e).symm rfl)

/-- Every finite spherical map within the vertex cap has a named representative
in the quotient. The edge cap follows by counting the two ports of each wire. -/
def toRep [DecidableEq E] {N : ℕ} (hN : Fintype.card V ≤ N) (hs : M.Spherical) : MapRep N where
  vertexCount := ⟨_, Nat.lt_succ_of_le hN⟩
  edgeCount := ⟨_, Nat.lt_succ_of_le (PlanarCertSize.card_edges_le _ hN M.degree)⟩
  map := M.relabel (Fintype.equivFin V) (Fintype.equivFin E)
  spherical := (M.relabelIso _ _).spherical_iff.mp hs

/-- The presentation on integer names is isomorphic to the original map. -/
def toRepIso [DecidableEq E] {N : ℕ} (hN : Fintype.card V ≤ N) (hs : M.Spherical) :
    M.Iso (M.toRep hN hs).map := M.relabelIso _ _

/-- The isomorphism class of an arbitrary finite spherical map. -/
def toClass [DecidableEq E] {N : ℕ} (hN : Fintype.card V ≤ N) (hs : M.Spherical) : MapClass N :=
  Quotient.mk _ (M.toRep hN hs)

variable {M}
/-- Passing to the finite set of classes identifies precisely the isomorphic
maps, even when their vertex and edge types differ. -/
theorem toClass_eq_iff [DecidableEq E] [DecidableEq D] {H : RootedMap W D} {N : ℕ}
    (hM : Fintype.card V ≤ N) (sM : M.Spherical) (hH : Fintype.card W ≤ N) (sH : H.Spherical) :
    M.toClass hM sM = H.toClass hH sH ↔ Nonempty (M.Iso H) := by
  rw [toClass, toClass, MapClass.eq_iff_iso]
  constructor
  · rintro ⟨f⟩
    exact ⟨((M.toRepIso hM sM).trans f).trans (H.toRepIso hH sH).symm⟩
  · rintro ⟨f⟩
    exact ⟨((M.toRepIso hM sM).symm.trans f).trans (H.toRepIso hH sH)⟩

end RootedMap
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPin/GridPinUniformCover.lean
section

/-! # Recognizing a numbered rooted map from local names

The vertex type checks the root mark and the number of incident ports. A wire
checks that its named endpoints and both port numbers describe a target wire.
These tests recover the unique rooted map isomorphism, including at loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace GridPin

open PortGraph
variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {M : RootedMap V E} {H : RootedMap W D}

private theorem portNumber_at (M : RootedMap V E) (v : V) (p : M.graph.Port v) :
    M.portNumber p.val.1 p.val.2 = (M.num v p).val := by
  rcases p with ⟨⟨e,b⟩,rfl⟩
  rfl

/-- Maps of vertex and edge names that match the local checks give a covering. -/
def coveringOfLocal (f : V → W) (g : E → D)
    (typeAt : ∀ v, M.typeAt v = H.typeAt (f v))
    (inc : ∀ e b, f (M.graph.vertex e b) = H.graph.vertex (g e) b)
    (num : ∀ e b, M.portNumber e b = H.portNumber (g e) b) :
    Covering M.graph H.graph where
  vertexName := f
  edgeName := g
  incidence := inc
  lift d b v hv := by
    let L (p : M.graph.Port v) : H.graph.Port (f v) :=
      ⟨(g p.val.1,p.val.2), (inc _ _).symm.trans (congrArg f p.property)⟩
    have hL (p : M.graph.Port v) : (M.num v p).val = (H.num (f v) (L p)).val :=
      (portNumber_at M v p).symm.trans ((num _ _).trans (portNumber_at H _ (L p)))
    have inj : Function.Injective L := fun p q h =>
      (M.num v).injective (Fin.ext ((hL p).trans ((congrArg (fun z => (H.num _ z).val) h).trans (hL q).symm)))
    have card : Fintype.card (M.graph.Port v) = Fintype.card (H.graph.Port (f v)) :=
      congrArg (fun θ : MapType => θ.degree.val) (typeAt v)
    have surj := ((Fintype.bijective_iff_injective_and_card L).mpr ⟨inj,card⟩).surjective
    obtain ⟨p,hp⟩ := surj ⟨(d,b),hv.symm⟩
    have hb : p.val.2 = b := congrArg (fun z : H.graph.Port (f v) => z.val.2) hp
    have he : g p.val.1 = d := congrArg (fun z : H.graph.Port (f v) => z.val.1) hp
    subst b
    refine ⟨p.val.1, ⟨p.property, he⟩, ?_⟩
    rintro e ⟨hv',he'⟩
    let q : M.graph.Port v := ⟨(e,p.val.2),hv'⟩
    have hq : L q = L p := Subtype.ext (Prod.ext (he'.trans he.symm) rfl)
    exact congrArg (fun z : M.graph.Port v => z.val.1) (inj hq)

/-- A successful local naming gives a map isomorphism with the given names. -/
def isoOfLocal (f : V → W) (g : E → D)
    (types : ∀ v, M.typeAt v = H.typeAt (f v))
    (inc : ∀ e b, f (M.graph.vertex e b) = H.graph.vertex (g e) b)
    (num : ∀ e b, M.portNumber e b = H.portNumber (g e) b) :
    M.Iso H := by
  let C := coveringOfLocal f g types inc num
  have root (v : V) : v = M.root ↔ f v = H.root := by
    have h := congrArg MapType.root (types v)
    simpa [RootedMap.typeAt] using h
  exact RootedMap.Iso.ofCovering C ((root _).mp rfl)
    ⟨M.root,(root _).mp rfl,fun v hv => (root v).mpr hv⟩ num

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementReconstruction.lean
section

/-! # The reconstructed assembly of a passing decorated map

The decoded occurrences, paired stubs, and chosen trees determine an actual
closed graph. Its vertices, edges and their numbered ends agree with the
decorated input. The same pairing can now be used to expand the occurrences
to their recorded old patches.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.ReplacementTemplate

open scoped Classical

variable {V E J I : Type} {T : J → ReplacementTemplate.{0,0,0}} {H : PortGraph V E}
    {num : H.FourPortNumbering} {slot : Numbering T} {z : V → Σ j, (T j).Role}
    {patchId : J → I} {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
    (hv : ∀ v, VertexTest T num slot z v)
    (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

/-- Occurrences carrying equal record identifiers cannot be joined by a cut
wire. Hence the decoded ends form a pairing between distinct occurrences. -/
def decodedPairing [Fintype E] : StubPairing (fun c : Copies (T := T) z ↦ (T c.1).Stub) where
  Wire := OutsideEdge hv
  ends := endsEquiv hv he
  cross e h := (stub_tests hv he e).1 (congrArg (fun c ↦ patchId c.1) h)

variable [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

/-- The prescribed component of an individual replacement occurrence. -/
def treePiece (c : Copies (T := T) z) : OpenPiece (T c.1).Stub where
  Vertex := (T c.1).Role
  Edge := (T c.1).Wire
  graph := (T c.1).graph
  attach := (T c.1).attach

variable [Fintype E]

/-- Reassemble all of the actual edges of the accepted smaller map: cut wires
are kept, and each internal edge is addressed by its occurrence and role. -/
def decodedEdge : E ≃ (decodedPairing hv he).Edge (treePiece (T := T) (z := z)) :=
  (edgePartition hv).symm.trans ((Equiv.refl _).sumCongr (wireEquiv hv he))

theorem decoded_incidence (e : E) (b : Bool) :
    vertexEquiv hv he (H.vertex e b) =
      ((decodedPairing hv he).assemble treePiece).vertex (decodedEdge hv he e) b := by
  obtain ⟨(q | q),rfl⟩ := (edgePartition hv).surjective e
  · have h : decodedEdge hv he (edgePartition hv (.inl q)) = Sum.inl q := by
      exact congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he))
        ((edgePartition hv).symm_apply_apply (.inl q))
    rw [h]
    exact (stub_incidence hv he q b).trans
      ((decodedPairing hv he).vertex_exterior treePiece q b).symm
  · have h : decodedEdge hv he (edgePartition hv (.inr q)) = Sum.inr (wireEquiv hv he q) := by
      exact congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he))
        ((edgePartition hv).symm_apply_apply (.inr q))
    rw [h]
    obtain h := wire_incidence hv he q b
    generalize hq : wireEquiv hv he q = x at *
    obtain ⟨c,d⟩ := x
    exact h.trans ((decodedPairing hv he).vertex_internal treePiece c d b).symm

/-- Expand each accepted local tree to its recorded old piece, reusing the
same external incidence at the original named stubs. No test for an old edge
depends on which internal tree role read the stub. -/
def expandedOld (old : ∀ j, OpenPiece (T j).Stub) :=
  (decodedPairing hv he).assemble (fun c ↦ old c.1)

omit [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] in
theorem all_external_old_tests (e : (decodedPairing hv he).Wire) :
    oldEdge ⟨((decodedPairing hv he).ends (e,false)).1.1,((decodedPairing hv he).ends (e,false)).2⟩
      ⟨((decodedPairing hv he).ends (e,true)).1.1,((decodedPairing hv he).ends (e,true)).2⟩ :=
  (stub_tests hv he e).2

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/UniformDecorations/UniformDecorations.lean
section

/-!
# Uniform local tables on numbered port graphs

A wire carries its tensor index and a header for each endpoint. Headers have
a fixed size independent of the graph. The local table sees only its root
flag and its ordered list of incident directions. The same collection of
tables therefore implements the decoration sum on every numbered map.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace UniformDecorations

open PortGraph

abbrev Bits (w : ℕ) := Fin (2^w)
abbrev Tag := (θ : MapType) × Fin θ.degree.val
abbrev Address (w : ℕ) := (θ : MapType) × (Fin θ.degree.val → Bits w)
abbrev Tables (K : Type*) (w : ℕ) := (θ : MapType) → (Fin θ.degree.val → Bits w) → K

/-- A table can include a zero off the allowed range at each tensor port. -/
structure Spec (K : Type*) (s h : ℕ) where
  vertexOK : MapType → Bits h → Prop
  edgeOK : (Bits h × Tag) → (Bits h × Tag) → Prop
  tensor : (θ : MapType) → Bits h → (Fin θ.degree.val → Bits s) → K

/-- Type and port information occupies a fixed number of bits at each end. -/
@[irreducible] def tagWidth := Nat.clog 2 (Fintype.card Tag)

def width (s h : ℕ) := s + 2*h + 2*tagWidth

theorem card_mapType : Fintype.card MapType = 62 := by
  let e : MapType ≃ ((n : Fin 5) × Bool × (Fin n.val → Bool)) :=
    ⟨fun t => ⟨t.degree, t.root, t.direction⟩, fun ⟨n,r,f⟩ => ⟨n,r,f⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [Fintype.card_prod, Fin.sum_univ_succ]

/-- The type and port identifiers need only eight bits per endpoint. -/
theorem tagWidth_eq : tagWidth = 8 := by
  let e : Tag ≃ ((n : Fin 5) × Bool × (Fin n.val → Bool) × Fin n.val) :=
    ⟨fun ⟨t,i⟩ => ⟨t.degree,t.root,t.direction,i⟩, fun ⟨n,r,f,i⟩ => ⟨⟨n,r,f⟩,i⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hc : Fintype.card Tag = 196 := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp [Fintype.card_prod, Fin.sum_univ_succ]
  unfold tagWidth
  rw [hc]
  decide

theorem width_eq (s h : ℕ) : width s h = s + 2*h + 16 := by
  rw [width, tagWidth_eq]

private abbrev Header (h : ℕ) := Bits h × Bits tagWidth

private def encodeTag (t : Tag) : Bits tagWidth :=
  ((Fintype.equivFin Tag) t).castLE (by unfold tagWidth; exact Nat.le_pow_clog (by decide) _)

private theorem encodeTag_injective : Function.Injective encodeTag := by
  intro t u ht
  apply (Fintype.equivFin Tag).injective
  exact Fin.castLE_injective _ ht

private instance : Nonempty Tag := ⟨⟨⟨1, false, fun _ => false⟩, ⟨0, by decide⟩⟩⟩

private def writeEnd {h : ℕ} (t : Bits h × Tag) : Header h := (t.1, encodeTag t.2)

private def readEnd {h : ℕ} (x : Header h) : Bits h × Tag :=
  (x.1, Function.invFun encodeTag x.2)

@[simp] private theorem readEnd_writeEnd {h : ℕ} (t : Bits h × Tag) :
    readEnd (writeEnd t) = t := by
  simp [readEnd, writeEnd, Function.leftInverse_invFun encodeTag_injective t.2]

private abbrev Record (s h : ℕ) := Bits s × Header h × Header h

private def pack (s h : ℕ) : Record s h ≃ Bits (width s h) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, width]
    simp only [← pow_add]
    congr 1
    omega)

private def own {α : Type*} (b : Bool) (t : α × α) := if b then t.2 else t.1

/-- Port slots in the type of a concrete vertex, in order. -/
structure View {V E : Type*} (G : PortGraph V E) where
  typeAt : V → MapType
  slot : (v : V) → G.Port v ≃ Fin (typeAt v).degree.val
  direction_slot : ∀ v (p : G.Port v), (typeAt v).direction (slot v p) = p.val.2

namespace View

variable {V E : Type*} {G : PortGraph V E} (M : View G)

def tag (e : E) (b : Bool) : Tag :=
  ⟨M.typeAt (G.vertex e b), M.slot _ ⟨(e,b),rfl⟩⟩

def endpoint {h : ℕ} (d : V → Bits h) (e : E) (b : Bool) : Bits h × Tag :=
  (d (G.vertex e b), M.tag e b)

def localize {K : Type*} {w : ℕ} (U : Tables K w) (v : V)
    (x : G.Port v → Bits w) : K :=
  U (M.typeAt v) (fun i => x ((M.slot v).symm i))

end View

namespace Spec

variable {K : Type*} {s h : ℕ} (S : Spec K s h)

private def pass (θ : MapType) (d : Bits h) (x : Fin θ.degree.val → Record s h) : Prop :=
  S.vertexOK θ d ∧ ∀ i, own (θ.direction i) (x i).2 = writeEnd (d, ⟨θ,i⟩) ∧
    (θ.direction i = false → S.edgeOK (readEnd (x i).2.1) (readEnd (x i).2.2))

/-- The compiled entry uses just its own type and the fixed-width incident words. -/
def compiled [CommSemiring K] : Tables K (width s h) := fun θ a =>
  let x i := (pack s h).symm (a i)
  ∑ d, if S.pass θ d x then S.tensor θ d (fun i => (x i).1) else 0

variable {V E : Type*} {G : PortGraph V E} (M : View G)

/-- Tests on the original decorated graph. -/
def Valid (d : V → Bits h) : Prop :=
  (∀ v, S.vertexOK (M.typeAt v) (d v)) ∧
    ∀ e, S.edgeOK (M.endpoint d e false) (M.endpoint d e true)

private def headers (d : V → Bits h) (e : E) : Header h × Header h :=
  (writeEnd (M.endpoint d e false), writeEnd (M.endpoint d e true))

private def atSlot {α : Type*} (a : E → α) (v : V) (i : Fin (M.typeAt v).degree.val) : α :=
  a ((M.slot v).symm i).val.1

private theorem atSlot_port {α : Type*} (a : E → α) {v : V} (p : G.Port v) :
    atSlot M a v (M.slot v p) = a p.val.1 := by simp [atSlot]

private theorem endpoint_port (d : V → Bits h) (v : V) (p : G.Port v) :
    M.endpoint d p.val.1 p.val.2 = (d v, ⟨M.typeAt v, M.slot v p⟩) := by
  rcases p with ⟨⟨e,b⟩, rfl⟩
  rfl

private theorem all_pass (d : V → Bits h) (a : E → Record s h) :
    (∀ v, S.pass (M.typeAt v) (d v) (atSlot M a v)) ↔
      (∀ e, (a e).2 = headers M d e) ∧ S.Valid M d := by
  constructor
  · intro ok
    have ownEnd (e : E) (b : Bool) :
        own b (a e).2 = writeEnd (M.endpoint d e b) := by
      let p : G.Port (G.vertex e b) := ⟨(e,b),rfl⟩
      have hp := ((ok _).2 (M.slot _ p)).1
      rwa [M.direction_slot, atSlot_port] at hp
    have hh (e : E) : (a e).2 = headers M d e :=
      Prod.ext (ownEnd e false) (ownEnd e true)
    refine ⟨hh, fun v => (ok v).1, fun e => ?_⟩
    let p : G.Port (G.vertex e false) := ⟨(e,false),rfl⟩
    have hp := ((ok _).2 (M.slot _ p)).2
    rw [M.direction_slot, atSlot_port] at hp
    have he := hp rfl
    change S.edgeOK (readEnd (a e).2.1) (readEnd (a e).2.2) at he
    simpa only [hh, headers, readEnd_writeEnd] using he
  · rintro ⟨hh,hv,he⟩ v
    refine ⟨hv v, fun i => ?_⟩
    obtain ⟨p, rfl⟩ := (M.slot v).surjective i
    rw [M.direction_slot, atSlot_port, hh]
    constructor
    · rw [← endpoint_port M d v p]
      cases hb : p.val.2 <;> rfl
    · intro _
      simpa only [headers, readEnd_writeEnd] using he p.val.1

variable [CommSemiring K] [Fintype V] [Fintype E]

/-- The sum over vertex decorations and original tensor indices. -/
def decoratedContraction (d : V → Bits h) : K :=
  G.contraction (A := fun _ => Bits s) (fun v x => S.tensor (M.typeAt v) (d v) (fun i => x ((M.slot v).symm i)))

/-- Every globally consistent header is forced by the two chosen vertex
decorations, even if the two ends of the edge lie at the same vertex. -/
theorem contraction_compiled :
    G.contraction (A := fun _ => Bits (width s h)) (M.localize S.compiled) =
      ∑ d : V → Bits h, if S.Valid M d then S.decoratedContraction M d else 0 := by
  unfold PortGraph.contraction View.localize compiled
  simp_rw [Fintype.prod_sum, Fintype.prod_ite_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  let unpack (a : E → Bits (width s h)) (e : E) := (pack s h).symm (a e)
  change (∑ a : E → Bits (width s h),
    if ∀ v, S.pass _ (d v) (atSlot M (unpack a) v) then
      ∏ v, S.tensor _ (d v) (fun i => (atSlot M (unpack a) v i).1) else 0) = _
  simp_rw [S.all_pass]
  by_cases hv : S.Valid M d
  · simp only [hv, and_true, ite_true]
    symm
    let encode (a : E → Bits s) (e : E) := pack s h (a e, headers M d e)
    apply Fintype.sum_of_injective encode
    · apply Function.LeftInverse.injective (g := fun a e => (unpack a e).1)
      intro a
      funext e
      simp [unpack, encode]
    · intro a ha
      apply ite_eq_right
      intro hh
      apply ha
      refine ⟨fun e => (unpack a e).1, funext fun e => ?_⟩
      apply (pack s h).symm.injective
      simpa only [encode, Equiv.symm_apply_apply] using
        (Prod.ext rfl (hh e).symm : ((unpack a e).1, headers M d e) = unpack a e)
    · intro a
      simp [unpack, encode, atSlot, PortGraph.atVertex]
  · simp [hv]


/-- One formula sums the allowed entries over all decoration words. -/
theorem compiled_hasFormula {F I : Type*} [Field F]
    (P : Spec (MvPolynomial I F) s h) {W : ℕ} (hW : 1 ≤ W)
    (ht : ∀ θ d x, PlanarPatch.HasFormula W (P.tensor θ d x))
    (θ : MapType) (a : Fin θ.degree.val → Bits (width s h)) :
    PlanarPatch.HasFormula ((2^h+1)*W) (P.compiled θ a) := by
  apply PlanarPatch.HasFormula.finSum hW
  intro d
  dsimp only
  split
  · exact ht ..
  · simpa using (PlanarPatch.HasFormula.const (I := I) (0 : F)).mono hW

/-- A single circuit computes the complete collection of new tables. -/
theorem compile_family {F I : Type*} [Field F]
    (P : Spec (MvPolynomial I F) s h) {W : ℕ} (hW : 1 ≤ W)
    (ht : ∀ θ d x, PlanarPatch.HasFormula W (P.tensor θ d x)) :
    ∃ p : Arithmetic.RecursiveBlock.Family F I (Address (width s h)),
      (∀ j, familyPolynomial p j = P.compiled j.1 j.2) ∧
      p.cost ≤ Fintype.card (Address (width s h)) * ((2^h+1)*W) := by
  choose E hE hC using fun j : Address (width s h) => P.compiled_hasFormula hW ht j.1 j.2
  refine ⟨.expressions E, fun j => (familyPolynomial_expressions E j).trans (hE j), ?_⟩
  rw [Arithmetic.RecursiveBlock.Family.cost_expressions]
  calc
    _ ≤ ∑ _ : Address (width s h), (2^h+1)*W :=
      Finset.sum_le_sum fun j _ => (Nat.le_succ _).trans (hC j)
    _ = _ := by simp

end Spec

/-- Each type has at most four ports, including in the presence of loops. -/
theorem card_address_le (w : ℕ) :
    Fintype.card (Address w) ≤ Fintype.card MapType * 2^(4*w) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : MapType, 2^(4*w) := by
      apply Finset.sum_le_sum
      intro θ _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm w]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w (by have := θ.degree.isLt; omega))
    _ = _ := by simp


/-- Each decorated port may have its own tensor index alphabet within the
common width. Padded entries are zero outside these alphabets. -/
structure RangedTensor (K : Type*) (s h : ℕ) where
  dim : Bits h × Tag → ℕ
  bound : ∀ z, dim z ≤ 2^s
  entry : (θ : MapType) → (d : Bits h) → ((i : Fin θ.degree.val) → Fin (dim (d,⟨θ,i⟩))) → K

namespace RangedTensor

variable {K V E : Type*} {G : PortGraph V E} {s h : ℕ}
  [CommSemiring K] (T : RangedTensor K s h) (M : View G) (d : V → Bits h)

def padded (θ : MapType) (z : Bits h) (a : Fin θ.degree.val → Bits s) : K :=
  if h : ∀ i, (a i).val < T.dim (z,⟨θ,i⟩) then T.entry θ z (fun i => ⟨_,h i⟩) else 0

/-- The tail and head must specify the same index range on a legal edge. -/
def Agree : Prop := ∀ e, T.dim (M.endpoint d e false) = T.dim (M.endpoint d e true)

def wireDim (e : E) := T.dim (M.endpoint d e false)

omit [CommSemiring K] in
private theorem dim_port (hh : T.Agree M d) (v : V) (p : G.Port v) :
    T.wireDim M d p.val.1 = T.dim (d v, ⟨M.typeAt v, M.slot v p⟩) := by
  rw [← Spec.endpoint_port M d v p]
  cases hb : p.val.2
  · rfl
  · exact hh _

/-- Zero-padding to width `s` gives the contraction on the actual edge
alphabets, with one summand per original assignment. -/
theorem contraction_padded [Fintype V] [Fintype E] (hh : T.Agree M d) :
    G.contraction (A := fun _ => Bits s) (fun v a =>
      T.padded (M.typeAt v) (d v) (fun i => a ((M.slot v).symm i))) =
    G.contraction (A := fun e => Fin (T.wireDim M d e)) (fun v a =>
      T.entry (M.typeAt v) (d v) (fun i =>
        let p := (M.slot v).symm i
        (a p).cast (by simpa [p] using T.dim_port M d hh v p))) := by
  let emb (a : (e : E) → Fin (T.wireDim M d e)) (e : E) : Bits s :=
    (a e).castLE (T.bound _)
  symm
  apply Fintype.sum_of_injective emb
  · intro a b hab
    exact funext fun e => Fin.ext (congrArg (fun x : Bits s => x.val) (congrFun hab e))
  · intro a ha
    have bad : ¬ ∀ e, (a e).val < T.wireDim M d e := by
      intro ok
      exact ha ⟨fun e => ⟨_,ok e⟩,rfl⟩
    obtain ⟨e,he⟩ := not_forall.mp bad
    let v := G.vertex e false
    let p : G.Port v := ⟨(e,false),rfl⟩
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    apply dite_eq_right
    intro ok
    have hp := ok (M.slot v p)
    dsimp only at hp
    rw [(M.slot v).symm_apply_apply, ← T.dim_port M d hh v p] at hp
    exact he hp
  · intro a
    apply Finset.prod_congr rfl
    intro v _
    dsimp only
    unfold padded
    split
    next _ => rfl
    next hbad =>
      exfalso
      apply hbad
      intro i
      obtain ⟨p,rfl⟩ := (M.slot v).surjective i
      dsimp only
      rw [(M.slot v).symm_apply_apply, ← T.dim_port M d hh v p]
      exact (a p.val.1).isLt

end RangedTensor

section Maps

variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {K : Type*} [CommSemiring K] {w : ℕ}

/-- Read the ordered ports and root flag of a rooted map. -/
def view (M : RootedMap V E) : View M.graph where
  typeAt := M.typeAt
  slot := M.num
  direction_slot v p := congrArg (fun q : M.graph.Port v => q.val.2) ((M.num v).symm_apply_apply p)

/-- Contraction with one table shared by all vertices of a type. -/
def eval (M : RootedMap V E) (U : Tables K w) : K :=
  M.graph.contraction (A := fun _ => Bits w) ((view M).localize U)

private theorem mapType_ext {θ τ : MapType}
    (hd : θ.degree.val = τ.degree.val) (hr : θ.root = τ.root)
    (hf : ∀ (i : Fin θ.degree.val) (j : Fin τ.degree.val), i.val = j.val →
      θ.direction i = τ.direction j) : θ = τ := by
  rcases θ with ⟨d,r,f⟩
  rcases τ with ⟨d',r',g⟩
  obtain rfl : d = d' := Fin.ext hd
  obtain rfl : r = r' := hr
  congr
  exact funext fun i => hf i i rfl

variable {M : RootedMap V E} {H : RootedMap W D}

private theorem slot_transport (f : M.Iso H) (v : V)
    (i : Fin (M.typeAt v).degree.val) (j : Fin (H.typeAt (f.vertex v)).degree.val)
    (he : i.val = j.val) :
    f.portEquiv v ((M.num v).symm i) = (H.num _).symm j := by
  change Fin (Fintype.card (M.graph.Port v)) at i
  change Fin (Fintype.card (H.graph.Port (f.vertex v))) at j
  apply (H.num _).injective
  apply Fin.ext
  rw [Equiv.apply_symm_apply, ← f.map_num, Equiv.apply_symm_apply]
  exact he

/-- Map isomorphisms preserve the type at every vertex. -/
theorem typeAt_iso (f : M.Iso H) (v : V) : M.typeAt v = H.typeAt (f.vertex v) := by
  apply mapType_ext
  · exact Fintype.card_congr (f.portEquiv v)
  · simp [RootedMap.typeAt, ← f.root]
  · intro i j he
    exact congrArg (fun p : H.graph.Port (f.vertex v) => p.val.2) (slot_transport f v i j he)

private theorem address_ext {w : ℕ} {θ τ : MapType} (hθ : θ = τ)
    {x : Fin θ.degree.val → Bits w} {y : Fin τ.degree.val → Bits w}
    (h : ∀ i j, i.val = j.val → x i = y j) : (⟨θ,x⟩ : Address w) = ⟨τ,y⟩ := by
  subst τ
  exact congrArg (Sigma.mk θ) (funext fun i => h i i rfl)

omit [CommSemiring K] in
/-- A local entry is preserved under simultaneous relabeling of wires and vertices. -/
theorem localize_iso (f : M.Iso H) (U : Tables K w) (a : E → Bits w) (v : V) :
    (view M).localize U v (M.graph.atVertex a v) =
      (view H).localize U (f.vertex v) (H.graph.atVertex (a ∘ f.edge.symm) _) := by
  apply congrArg (fun j : Address w => U j.1 j.2) (address_ext (typeAt_iso f v) ?_)
  intro i j he
  change a ((M.num v).symm i).val.1 = a (f.edge.symm ((H.num _).symm j).val.1)
  rw [← slot_transport f v i j he]
  exact congrArg a (f.edge.symm_apply_apply _).symm

/-- The contraction descends to rooted, oriented, numbered map classes. -/
theorem eval_iso (f : M.Iso H) (U : Tables K w) : eval M U = eval H U := by
  unfold eval PortGraph.contraction
  apply Fintype.sum_equiv (f.edge.arrowCongr (Equiv.refl (Bits w)))
  intro a
  exact Fintype.prod_equiv f.vertex _ _ (localize_iso f U a)

/-- A numbered, oriented port has the same type and slot in either presentation. -/
theorem tag_iso (f : M.Iso H) (e : E) (b : Bool) :
    (view M).tag e b = (view H).tag (f.edge e) b := by
  have tag_ext {θ τ : MapType} (hθ : θ = τ) {i : Fin θ.degree.val} {j : Fin τ.degree.val}
      (hi : i.val = j.val) : (⟨θ,i⟩ : Tag) = ⟨τ,j⟩ := by
    subst τ
    exact congrArg (Sigma.mk θ) (Fin.ext hi)
  exact tag_ext ((typeAt_iso f _).trans (congrArg H.typeAt (f.incidence e b))) (f.number e b)

omit [CommSemiring K] in
/-- Transport preserves both local and edge tests, including their endpoint order. -/
theorem Spec.valid_iso {s h : ℕ} (S : Spec K s h) (f : M.Iso H) (d : V → Bits h)
    (d' : W → Bits h) (hd : ∀ v, d' (f.vertex v) = d v) :
    S.Valid (view M) d ↔ S.Valid (view H) d' := by
  have ends (e : E) (b : Bool) :
      (view M).endpoint d e b = (view H).endpoint d' (f.edge e) b :=
    Prod.ext ((hd _).symm.trans (congrArg d' (f.incidence e b))) (tag_iso f _ _)
  constructor
  · rintro ⟨hv,he⟩
    constructor
    · intro v
      obtain ⟨v,rfl⟩ := f.vertex.surjective v
      change S.vertexOK (H.typeAt _) _
      rw [hd, ← typeAt_iso f]
      exact hv v
    · intro e
      obtain ⟨e,rfl⟩ := f.edge.surjective e
      rw [← ends, ← ends]
      exact he e
  · rintro ⟨hv,he⟩
    refine ⟨fun v => ?_, fun e => ?_⟩
    · change S.vertexOK (M.typeAt v) (d v)
      rw [← hd, typeAt_iso f]
      exact hv _
    · rw [ends, ends]
      exact he _

/-- Relabeling the decorations also preserves the underlying tensor contraction. -/
theorem Spec.decoratedContraction_iso {s h : ℕ} (S : Spec K s h) (f : M.Iso H)
    (d : V → Bits h) (d' : W → Bits h) (hd : ∀ v, d' (f.vertex v) = d v) :
    S.decoratedContraction (view M) d = S.decoratedContraction (view H) d' := by
  unfold Spec.decoratedContraction PortGraph.contraction
  apply Fintype.sum_equiv (f.edge.arrowCongr (Equiv.refl (Bits s)))
  intro a
  apply Fintype.prod_equiv f.vertex
  intro v
  dsimp only
  rw [hd]
  exact localize_iso f (fun θ => S.tensor θ (d v)) a v

/-- Evaluate one representative of an isomorphism class. -/
def classEval {N : ℕ} (C : MapClass N) (U : Tables K w) : K :=
  Quotient.liftOn C (fun G : MapRep N => eval G.map U)
    (fun _ _ ⟨f⟩ => eval_iso f U)

/-- The manuscript's sum over spherical map classes on at most `N` vertices. -/
def Z (N w : ℕ) (U : Tables K w) : K := ∑ c : MapClass N, classEval c U

@[simp] theorem classEval_mk {N : ℕ} (G : MapRep N) (U : Tables K w) :
    classEval (Quotient.mk (MapRep.isoSetoid N) G) U = eval G.map U := rfl

theorem classEval_out {N : ℕ} (c : MapClass N) (U : Tables K w) :
    classEval c U = eval c.out.map U := by
  rw [← classEval_mk c.out, Quotient.out_eq]

/-- The uniform code implements the sum over valid decorations of every
map class exactly once, with the same width and table for all classes. -/
theorem Spec.Z_compiled {s h : ℕ} (S : Spec K s h) (N : ℕ) :
    Z N (width s h) S.compiled =
      ∑ c : MapClass N, ∑ d, if S.Valid (view c.out.map) d then
        S.decoratedContraction (view c.out.map) d else 0 := by
  apply Finset.sum_congr rfl
  intro c _
  rw [classEval_out]
  convert! S.contraction_compiled (view c.out.map) using 2
  ext
  simp

end Maps

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/DecoratedMaps/DecoratedMapClass.lean
section

/-!
# Decorations on isomorphism classes of rooted maps

A presentation can carry a decoration of its vertices, or a choice of one
list index per certified patch. Transport along numbered rooted isomorphisms
makes either kind of choice into a family over maps. Rigidity identifies
isomorphism classes of decorated presentations with actual choices on one
representative of each underlying class.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace DecoratedMaps

open PortGraph
open scoped Classical BigOperators

universe u v

/-- Decorations and their transport under a change of names of the map. -/
structure Family (N : ℕ) where
  Label : MapRep N → Type u
  move : {A B : MapRep N} → A.map.Iso B.map → Label A ≃ Label B
  move_refl : ∀ (A) (a : Label A), move (.refl A.map) a = a
  move_trans : ∀ {A B C : MapRep N} (f : A.map.Iso B.map) (g : B.map.Iso C.map) (a : Label A),
    move (f.trans g) a = move g (move f a)

namespace Family

variable {N : ℕ} (L : Family.{u} N)

/-- A fully decorated named map. -/
abbrev Rep := (A : MapRep N) × L.Label A

/-- A decoration on the chosen representative of a bare map class. -/
abbrev Choices := (c : MapClass N) × L.Label c.out

/-- A map isomorphism also has to carry the decoration to the other one. -/
def IsIso (a b : L.Rep) : Prop := ∃ f : a.1.map.Iso b.1.map, L.move f a.2 = b.2

protected theorem IsIso.refl (a : L.Rep) : L.IsIso a a :=
  ⟨.refl a.1.map, L.move_refl a.1 a.2⟩

protected theorem IsIso.symm {a b : L.Rep} : L.IsIso a b → L.IsIso b a := by
  rintro ⟨f, he⟩
  refine ⟨f.symm, ?_⟩
  rw [← he, ← L.move_trans, Subsingleton.elim (f.trans f.symm) (.refl _)]
  exact L.move_refl _ _

protected theorem IsIso.trans {a b c : L.Rep} : L.IsIso a b → L.IsIso b c → L.IsIso a c := by
  rintro ⟨f,hf⟩ ⟨g,hg⟩
  exact ⟨f.trans g, (L.move_trans f g _).trans ((congrArg _ hf).trans hg)⟩

def isoSetoid : Setoid L.Rep where
  r := L.IsIso
  iseqv := ⟨IsIso.refl L, IsIso.symm L, IsIso.trans L⟩

abbrev Class := Quotient L.isoSetoid

def classOf (a : L.Rep) : L.Class := Quotient.mk L.isoSetoid a

private def forget : L.Class → MapClass N := Quotient.lift
  (fun a : L.Rep => Quotient.mk (MapRep.isoSetoid N) a.1)
  (fun _ _ ⟨f,_⟩ => Quotient.sound ⟨f⟩)

private def ofChoices (x : L.Choices) : L.Class := L.classOf ⟨x.1.out,x.2⟩

private theorem ofChoices_injective : Function.Injective L.ofChoices := by
  rintro ⟨c,a⟩ ⟨d,b⟩ he
  have hc : c = d := by
    have := congrArg L.forget he
    change Quotient.mk (MapRep.isoSetoid N) c.out = Quotient.mk _ d.out at this
    simpa only [Quotient.out_eq] using this
  subst d
  obtain ⟨f,hf⟩ := (Quotient.exact he : L.IsIso ⟨c.out,a⟩ ⟨c.out,b⟩)
  have ef : f = .refl _ := Subsingleton.elim _ _
  rw [ef, L.move_refl] at hf
  exact congrArg (Sigma.mk c) hf

private theorem ofChoices_surjective : Function.Surjective L.ofChoices := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    let c := Quotient.mk (MapRep.isoSetoid N) x.1
    obtain ⟨f⟩ := (MapClass.eq_iff_iso c.out x.1).mp c.out_eq
    refine ⟨⟨c,L.move f.symm x.2⟩, Quotient.sound ⟨f,?_⟩⟩
    rw [← L.move_trans, Subsingleton.elim (f.symm.trans f) (.refl _)]
    exact L.move_refl _ _

/-- Rigidity leaves one separate summand for every possible decoration of the
chosen representative. Different list indices are distinct choices. -/
def choicesEquivClass : L.Choices ≃ L.Class :=
  Equiv.ofBijective L.ofChoices ⟨L.ofChoices_injective,L.ofChoices_surjective⟩

@[simp] theorem choicesEquivClass_apply (x : L.Choices) :
    L.choicesEquivClass x = L.classOf ⟨x.1.out,x.2⟩ := rfl

instance [∀ A, Fintype (L.Label A)] : Fintype L.Class :=
  Fintype.ofEquiv _ L.choicesEquivClass

/-- Summation over decorated isomorphism classes counts the labels of each
bare representative with multiplicity one. -/
theorem sum_valid_classes {K : Type*} [AddCommMonoid K] [∀ A, Fintype (L.Label A)]
    (weight : L.Class → K) :
    (∑ c : MapClass N, ∑ a : L.Label c.out, weight (L.classOf ⟨c.out,a⟩)) =
      ∑ x : L.Class, weight x := by
  rw [← Fintype.sum_sigma']
  exact L.choicesEquivClass.sum_comp weight

variable {N' : ℕ} (T : Family.{v} N')

/-- Inverse constructions on named presentations descend as soon as they
respect isomorphisms and their two composites have the required
decoration-preserving isomorphisms. -/
def equivOfIsoForwardInverse (forward : L.Rep → T.Rep) (reverse : T.Rep → L.Rep)
    (hf : ∀ a b, L.IsIso a b → T.IsIso (forward a) (forward b))
    (hr : ∀ a b, T.IsIso a b → L.IsIso (reverse a) (reverse b))
    (left : ∀ a, L.IsIso (reverse (forward a)) a)
    (right : ∀ b, T.IsIso (forward (reverse b)) b) :
    L.Class ≃ T.Class where
  toFun := Quotient.map forward hf
  invFun := Quotient.map reverse hr
  left_inv x := Quotient.inductionOn x (fun a => Quotient.sound (left a))
  right_inv y := Quotient.inductionOn y (fun b => Quotient.sound (right b))

/-- Reindex the actual finite sums over map classes and choices, using
pointwise contraction preservation on named presentations. -/
theorem sum_forward_reverse {K : Type*} [AddCommMonoid K]
    [∀ A, Fintype (L.Label A)] [∀ B, Fintype (T.Label B)]
    (forward : L.Rep → T.Rep) (reverse : T.Rep → L.Rep)
    (hf : ∀ a b, L.IsIso a b → T.IsIso (forward a) (forward b))
    (hr : ∀ a b, T.IsIso a b → L.IsIso (reverse a) (reverse b))
    (left : ∀ a, L.IsIso (reverse (forward a)) a)
    (right : ∀ b, T.IsIso (forward (reverse b)) b)
    (u : L.Class → K) (v : T.Class → K)
    (preserve : ∀ a, u (L.classOf a) = v (T.classOf (forward a))) :
    (∑ c : MapClass N, ∑ a : L.Label c.out, u (L.classOf ⟨c.out,a⟩)) =
    ∑ c : MapClass N', ∑ b : T.Label c.out, v (T.classOf ⟨c.out,b⟩) := by
  rw [L.sum_valid_classes, T.sum_valid_classes]
  apply Fintype.sum_equiv (L.equivOfIsoForwardInverse T forward reverse hf hr left right)
  intro x
  induction x using Quotient.inductionOn with
  | _ a => exact preserve a

end Family

open UniformDecorations

variable {K : Type*} {s h : ℕ}

/-- The concrete family of vertex decorations that pass the local tests.
The vertex numbering is transported along the map isomorphism. -/
def validFamily (S : Spec K s h) (N : ℕ) : Family N where
  Label A := {d : Fin A.vertexCount.val → Bits h // S.Valid (view A.map) d}
  move {A B} f :=
    { toFun d := ⟨d.val ∘ f.vertex.symm, (S.valid_iso f d.val _ (by simp)).mp d.property⟩
      invFun d := ⟨d.val ∘ f.vertex, (S.valid_iso f _ d.val (fun _ => rfl)).mpr d.property⟩
      left_inv := fun d => Subtype.ext (by funext v; simp)
      right_inv := fun d => Subtype.ext (by funext v; simp) }
  move_refl _ _ := rfl
  move_trans _ _ _ := rfl

instance (S : Spec K s h) (N : ℕ) (A : MapRep N) :
    Fintype ((validFamily S N).Label A) :=
  inferInstanceAs (Fintype {d : Fin A.vertexCount.val → Bits h // S.Valid (view A.map) d})

variable [CommSemiring K] (S : Spec K s h)

/-- The scalar attached to a decorated isomorphism class. -/
def weight {N : ℕ} : (validFamily S N).Class → K :=
  Quotient.lift (fun x : (validFamily S N).Rep =>
    S.decoratedContraction (view x.1.map) x.2.val) (by
      rintro a b ⟨f,hf⟩
      apply S.decoratedContraction_iso f
      intro v
      have := congrFun (congrArg Subtype.val hf) (f.vertex v)
      change (a.2.val ∘ f.vertex.symm) (f.vertex v) = b.2.val (f.vertex v) at this
      simpa using this.symm)

/-- The encoded table functional is exactly the sum over decorated map classes. -/
theorem Z_eq_sum_valid_classes (N : ℕ) :
    Z N (width s h) S.compiled = ∑ q : (validFamily S N).Class, weight S q := by
  rw [S.Z_compiled, ← Family.sum_valid_classes]
  apply Finset.sum_congr rfl
  intro c _
  symm
  let incl : (validFamily S N).Label c.out → (Fin c.out.vertexCount.val → Bits h) := Subtype.val
  apply Fintype.sum_of_injective incl Subtype.val_injective
  · intro d hd
    apply ite_eq_right
    exact fun hv => hd ⟨⟨d,hv⟩,rfl⟩
  · intro d
    change S.decoratedContraction (view c.out.map) d.val = _
    simp only [incl, d.property, ite_true]

end DecoratedMaps

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementUniform.lean
section

/-!
# Compiling the replacement tests into the uniform table

A decoration names the saved patch record, its list index and a role in that
tree. An edge test reads only the two endpoint headers of the uniform table.
The two role names and their port numbers identify the prescribed ends of the
replacement. The decoder consequently sees exactly the vertex and edge tests
used to reconstruct a replacement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

open UniformDecorations

variable {J I : Type*} (T : J → ReplacementTemplate)

abbrev RoleLabel := (j : J) × (T j).Role

/-- The bounded role name is a fixed-width decoration. -/
def roleCode [Fintype (RoleLabel T)] {h : ℕ} (size : Fintype.card (RoleLabel T) ≤ 2^h) :
    RoleLabel T ↪ Bits h := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb size)

private def slot4 (θ : MapType) (i : Fin θ.degree.val) : Fin 4 :=
  i.castLE (Nat.le_of_lt_succ θ.degree.isLt)

/-- Consecutive port numbers, embedded in the four available slots. -/
def actualSlots {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E) :
    M.graph.FourPortNumbering := fun v => (M.num v).toEmbedding.trans (Fin.castLEEmb (M.degree v))

/-- The tests fixed by the finite catalogue. A tag consists of both an old
patch record and its position in that record's list. -/
structure LocalRules where
  slot : Numbering T
  patchId : J → I
  oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop
  recordOK : J → Prop
  marked : RoleLabel T → Prop

namespace LocalRules

variable {T} (R : LocalRules (I := I) T)

def Fits (θ : MapType) (a : RoleLabel T) : Prop :=
  ∀ (i : Fin 4) (b : Bool),
    (∃ k : Fin θ.degree.val, slot4 θ k = i ∧ θ.direction k = b) ↔
      ∃ u : RolePort T a, R.slot a u = i ∧ side T u.val = b

variable {s h : ℕ} (code : RoleLabel T ↪ Bits h)

/-- One type/slot header identifies an end from its role and numbered port. -/
def AtHeader (x : Bits h × Tag) (u : End T) : Prop :=
  code (owner T u) = x.1 ∧ endNumber R.slot u = slot4 x.2.1 x.2.2

/-- Entry at a named role, read in the port order of the uniform table. -/
def entry {K : Type*} [Zero K] (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → K)
    (θ : MapType) (d : Bits h) (x : Fin θ.degree.val → Bits s) : K :=
  if ha : ∃ a, code a = d then
    let a := ha.choose
    if hn : ∀ u, (R.slot a u).val < θ.degree.val then
      coefficient a (fun u => x ⟨(R.slot a u).val,hn u⟩) else 0
  else 0

/-- The single, map-independent specification used on every compressed map. -/
def spec {K : Type*} [Zero K] (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → K) :
    Spec K s h where
  vertexOK θ d := ∃ a, code a = d ∧ R.recordOK a.1 ∧ (R.marked a ↔ θ.root = true) ∧ R.Fits θ a
  edgeOK x y := ∃ u v, R.AtHeader code x u ∧ R.AtHeader code y v ∧ PairTest R.patchId R.oldEdge u v
  tensor := R.entry code coefficient

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

private theorem fits_iff (z : V → RoleLabel T) (v : V) :
    R.Fits (M.typeAt v) (z v) ↔ VertexTest T (actualSlots M) R.slot z v := by
  have port (i : Fin 4) (b : Bool) :
      (∃ k : Fin (M.typeAt v).degree.val, slot4 _ k = i ∧ (M.typeAt v).direction k = b) ↔
      (∃ p : M.graph.Port v, actualSlots M v p = i ∧ p.val.2 = b) := by
    constructor
    · rintro ⟨k,hk,hb⟩
      refine ⟨(M.num v).symm k, ?_,hb⟩
      exact ((congrArg (slot4 (M.typeAt v)) ((M.num v).apply_symm_apply k))).trans hk
    · rintro ⟨p,hp,hb⟩
      refine ⟨M.num v p,hp,?_⟩
      exact ((view M).direction_slot v p).trans hb
  unfold Fits VertexTest
  simp only [port]

/-- The decoder's exact vertex, root and pairing checks for an actual map. -/
def Accepts (z : V → RoleLabel T) : Prop :=
  (∀ v, R.recordOK (z v).1) ∧ (∀ v, R.marked (z v) ↔ v = M.root) ∧
    ∃ hv : ∀ v, VertexTest T (actualSlots M) R.slot z v,
      ∀ e, PairTest R.patchId R.oldEdge (readEnd hv e false) (readEnd hv e true)

private theorem end_ext {u w : End T} (ho : owner T u = owner T w)
    (hn : endNumber R.slot u = endNumber R.slot w) : u = w := by
  have number {a : RoleLabel T} (p : End T) (hp : owner T p = a) :
      R.slot a ⟨p,hp⟩ = endNumber R.slot p := by subst a; rfl
  have he := (R.slot (owner T w)).injective ((number u ho).trans hn)
  exact congrArg Subtype.val he

private theorem header_iff (z : V → RoleLabel T)
    (hv : ∀ v, VertexTest T (actualSlots M) R.slot z v) (e : E) (b : Bool) (u : End T) :
    R.AtHeader code ((view M).endpoint (code ∘ z) e b) u ↔ u = readEnd hv e b := by
  have ownerEq := owner_readEnd hv e b
  have slotEq := number_readEnd hv e b
  constructor
  · rintro ⟨hc,hs⟩
    exact R.end_ext ((code.injective hc).trans ownerEq.symm) (hs.trans slotEq.symm)
  · rintro rfl
    exact ⟨congrArg code ownerEq,slotEq⟩

variable {K : Type*} [Zero K] (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → K)

theorem valid_encoded_iff (z : V → RoleLabel T) :
    (R.spec code coefficient).Valid (view M) (code ∘ z) ↔ R.Accepts M z := by
  have vertex (v : V) :
      (R.spec code coefficient).vertexOK (M.typeAt v) (code (z v)) ↔
        R.recordOK (z v).1 ∧ (R.marked (z v) ↔ v = M.root) ∧
        VertexTest T (actualSlots M) R.slot z v := by
    change (∃ a, code a = code (z v) ∧ _) ↔ _
    have root : (M.typeAt v).root = true ↔ v = M.root := by simp [RootedMap.typeAt]
    simp only [EmbeddingLike.apply_eq_iff_eq, root]
    constructor
    · rintro ⟨_,rfl,hR,hM,hF⟩
      exact ⟨hR,hM,(R.fits_iff M z v).mp hF⟩
    · rintro ⟨hR,hM,hF⟩
      exact ⟨_,rfl,hR,hM,(R.fits_iff M z v).mpr hF⟩
  have edges (hv : ∀ v, VertexTest T (actualSlots M) R.slot z v) (e : E) :
      (R.spec code coefficient).edgeOK ((view M).endpoint (code ∘ z) e false)
        ((view M).endpoint (code ∘ z) e true) ↔
        PairTest R.patchId R.oldEdge (readEnd hv e false) (readEnd hv e true) := by
    change (∃ u v, R.AtHeader _ _ _ ∧ R.AtHeader _ _ _ ∧ _) ↔ _
    simp only [R.header_iff code M z hv]
    constructor
    · rintro ⟨_,_,rfl,rfl,hh⟩
      exact hh
    · intro hh
      exact ⟨_,_,rfl,rfl,hh⟩
  constructor
  · rintro ⟨hV,hE⟩
    have hs := fun v => (vertex v).mp (hV v)
    let hv := fun v => (hs v).2.2
    exact ⟨fun v => (hs v).1, fun v => (hs v).2.1, hv, fun e => (edges hv e).mp (hE e)⟩
  · rintro ⟨hR,hM,hv,he⟩
    exact ⟨fun v => (vertex v).mpr ⟨hR v,hM v,hv v⟩, fun e => (edges hv e).mpr (he e)⟩

/-- Acceptance rejects all unused words, and a passing word at every vertex
decodes to exactly one assignment of roles passing the decoder tests. -/
theorem valid_iff (d : V → Bits h) :
    (R.spec code coefficient).Valid (view M) d ↔
      ∃! z : V → RoleLabel T, code ∘ z = d ∧ R.Accepts M z := by
  constructor
  · intro ok
    choose z hc _ using ok.1
    have hd : code ∘ z = d := funext hc
    refine ⟨z,⟨hd,(R.valid_encoded_iff code M coefficient z).mp (hd ▸ ok)⟩,?_⟩
    exact fun z' hz' => funext fun v => code.injective (congrFun (hz'.1.trans hd.symm) v)
  · rintro ⟨z,⟨rfl,hz⟩,_⟩
    exact (R.valid_encoded_iff code M coefficient z).mpr hz

/-- On an occupied type, the local tensor receives each wire index at the
actual port corresponding to the prescribed role port. -/
theorem entry_at_role (z : V → RoleLabel T) (hv : ∀ v, VertexTest T (actualSlots M) R.slot z v)
    (v : V) (x : M.graph.Port v → Bits s) :
    (R.spec code coefficient).tensor (M.typeAt v) (code (z v))
      (fun i => x ((M.num v).symm i)) =
    coefficient (z v) (fun u => x ((Equiv.ofBijective _ (readPort_bijective hv v)).symm u)) := by
  have num (u : RolePort T (z v)) :
      R.slot (z v) u = actualSlots M v ((Equiv.ofBijective _ (readPort_bijective hv v)).symm u) := by
    let p := (Equiv.ofBijective _ (readPort_bijective hv v)).symm u
    have hp : readPort hv p = u := (Equiv.ofBijective _ (readPort_bijective hv v)).apply_symm_apply u
    exact (congrArg (R.slot _) hp.symm).trans (readPort_spec hv p).1
  simp only [spec]
  unfold entry
  split
  next h =>
    have hh := code.injective h.choose_spec
    dsimp only
    rw [hh]
    split
    next hn =>
      apply congrArg (coefficient (z v))
      funext u
      apply congrArg x
      apply (M.num v).injective
      exact ((M.num v).apply_symm_apply ⟨_,hn u⟩).trans (Fin.ext (congrArg (fun i : Fin 4 => i.val) (num u)))
    next hn =>
      exact False.elim (hn fun u => (congrArg (fun i : Fin 4 => i.val) (num u)) ▸ (M.num v _).isLt)
  next h => exact False.elim (h ⟨_,rfl⟩)

/-- The code identifies accepted role assignments bijectively with the passing
bit decorations. -/
def acceptedEquiv :
    {z : V → RoleLabel T // R.Accepts M z} ≃
      {d : V → Bits h // (R.spec code coefficient).Valid (view M) d} :=
  Equiv.ofBijective
    (fun z => ⟨code ∘ z.val, (R.valid_encoded_iff code M coefficient z.val).mpr z.property⟩)
    ⟨by
        intro z y he
        apply Subtype.ext
        exact funext fun v => code.injective (congrFun (congrArg Subtype.val he) v),
     by
        intro d
        obtain ⟨z,⟨hz,ha⟩,_⟩ := (R.valid_iff code M coefficient d.val).mp d.property
        exact ⟨⟨z,ha⟩,Subtype.ext hz⟩⟩

@[simp] theorem acceptedEquiv_val (z : {z : V → RoleLabel T // R.Accepts M z}) :
    (R.acceptedEquiv code M coefficient z).val = code ∘ z.val := rfl

section Contraction

variable {A : Type*} [CommSemiring A]
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)

/-- Original, role-indexed contraction on an accepted replacement. -/
def roleContraction (z : {z : V → RoleLabel T // R.Accepts M z}) : A :=
  let hv := z.property.2.2.choose
  M.graph.contraction (A := fun _ => Bits s) (fun v x =>
    C (z.val v) (fun u => x ((Equiv.ofBijective _ (readPort_bijective hv v)).symm u)))

theorem decoratedContraction_role (z : {z : V → RoleLabel T // R.Accepts M z}) :
    (R.spec code C).decoratedContraction (view M) (code ∘ z.val) = R.roleContraction M C z := by
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro v _
  exact R.entry_at_role code M C z.val z.property.2.2.choose v _

/-- The functional of the compressed uniform tables sums the contractions
of exactly the accepted role-labelled replacements. -/
theorem Z_eq_accepted [Fintype (RoleLabel T)] (N : ℕ) :
    Z N (width s h) (R.spec code C).compiled =
      ∑ c : MapClass N, ∑ z : {z // R.Accepts c.out.map z}, R.roleContraction c.out.map C z := by
  rw [DecoratedMaps.Z_eq_sum_valid_classes, ← DecoratedMaps.Family.sum_valid_classes]
  apply Finset.sum_congr rfl
  intro c _
  symm
  apply Fintype.sum_equiv (R.acceptedEquiv code c.out.map C)
  intro z
  exact (R.decoratedContraction_role code c.out.map C z).symm

include code C in
/-- Isomorphisms transport the decoded roles by relabeling vertices, with
the same checked record, list position, role number and mark. -/
theorem accepts_iso {W D : Type*} [Fintype W] [Fintype D] [DecidableEq W]
    {H : RootedMap W D} (f : M.Iso H) (z : V → RoleLabel T) (z' : W → RoleLabel T)
    (he : ∀ v, z' (f.vertex v) = z v) :
    R.Accepts M z ↔ R.Accepts H z' := by
  rw [← R.valid_encoded_iff code M C, ← R.valid_encoded_iff code H C]
  exact (R.spec code C).valid_iso f _ _ (fun v => congrArg code (he v))

/-- The class family for the reverse construction has actual tree roles as
labels. Its transport preserves every underlying role name. -/
def acceptedFamily (N : ℕ) : DecoratedMaps.Family N where
  Label A := {z // R.Accepts A.map z}
  move {A B} f :=
    { toFun z := ⟨z.val ∘ f.vertex.symm, (R.accepts_iso code A.map C f z.val _ (by simp)).mp z.property⟩
      invFun z := ⟨z.val ∘ f.vertex, (R.accepts_iso code A.map C f _ z.val (fun _ => rfl)).mpr z.property⟩
      left_inv := fun z => Subtype.ext (by funext v; simp)
      right_inv := fun z => Subtype.ext (by funext v; simp) }
  move_refl _ _ := rfl
  move_trans _ _ _ := rfl

instance [Fintype (RoleLabel T)] (N : ℕ) (A : MapRep N) :
    Fintype ((R.acceptedFamily code C N).Label A) :=
  inferInstanceAs (Fintype {z // R.Accepts A.map z})

/-- Original tensor contraction as a function on accepted labelled map classes. -/
def acceptedWeight {N : ℕ} : (R.acceptedFamily code C N).Class → A :=
  Quotient.lift (fun x : (R.acceptedFamily code C N).Rep => R.roleContraction x.1.map C x.2) (by
    rintro a b ⟨f,hf⟩
    refine (R.decoratedContraction_role code a.1.map C a.2).symm.trans
      (((R.spec code C).decoratedContraction_iso f _ _ ?_).trans
        (R.decoratedContraction_role code b.1.map C b.2))
    intro v
    have := congrFun (congrArg Subtype.val hf) (f.vertex v)
    change (a.2.val ∘ f.vertex.symm) (f.vertex v) = b.2.val (f.vertex v) at this
    exact congrArg code (by simpa using this.symm))

theorem Z_eq_role_classes [Fintype (RoleLabel T)] (N : ℕ) :
    Z N (width s h) (R.spec code C).compiled =
      ∑ q : (R.acceptedFamily code C N).Class, R.acceptedWeight code C q := by
  rw [R.Z_eq_accepted code C, ← DecoratedMaps.Family.sum_valid_classes]
  rfl

end Contraction

/-- Hardwiring the catalogue's role and slot tests preserves the weight
bound of the original local tensor entries. -/
theorem tensor_hasFormula {F X : Type*} [Field F] {W : ℕ} (hW : 1 ≤ W)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → MvPolynomial X F)
    (hC : ∀ a x, PlanarPatch.HasFormula W (C a x)) (θ : MapType) (d : Bits h)
    (x : Fin θ.degree.val → Bits s) : PlanarPatch.HasFormula W ((R.spec code C).tensor θ d x) := by
  change PlanarPatch.HasFormula W (R.entry code C θ d x)
  unfold entry
  split
  · dsimp only
    split
    · exact hC ..
    · simpa using (PlanarPatch.HasFormula.const (I := X) (0 : F)).mono hW
  · simpa using (PlanarPatch.HasFormula.const (I := X) (0 : F)).mono hW

end LocalRules
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementAcceptedRep.lean
section

/-! # An accepted replacement on its finite representative -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate.LocalRules
open UniformDecorations
variable {J I B V E : Type} {T : J → ReplacementTemplate.{0,0,0}} (R : LocalRules (I := I) T)
    {s h N : ℕ} (code : RoleLabel T ↪ Bits h) [CommSemiring B]
    (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → B)
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (cap : Fintype.card V ≤ N) (hs : M.Spherical)
    (z : V → RoleLabel T) (hz : R.Accepts M z)

/-- Give the vertices and edges of the accepted replacement consecutive
integer names, carrying its uniquely determined role assignment along. -/
def acceptedRep : (R.acceptedFamily code coefficient N).Rep :=
  let f := M.toRepIso cap hs
  ⟨M.toRep cap hs, z ∘ f.vertex.symm,
    (R.accepts_iso code M coefficient f z _ (fun v => congrArg z (f.vertex.symm_apply_apply v))).mp hz⟩

@[simp] theorem acceptedRep_role (v : V) :
    (R.acceptedRep code coefficient M cap hs z hz).2.val ((M.toRepIso cap hs).vertex v) = z v :=
  congrArg z ((M.toRepIso cap hs).vertex.symm_apply_apply v)

theorem acceptedRep_weight :
    R.acceptedWeight code coefficient ((R.acceptedFamily code coefficient N).classOf
      (R.acceptedRep code coefficient M cap hs z hz)) = R.roleContraction M coefficient ⟨z,hz⟩ := by
  let f := M.toRepIso cap hs
  let a := R.acceptedRep code coefficient M cap hs z hz
  change R.roleContraction a.1.map coefficient a.2 = _
  refine (R.decoratedContraction_role code a.1.map coefficient a.2).symm.trans ?_
  refine Eq.trans ?_ (R.decoratedContraction_role code M coefficient ⟨z,hz⟩)
  symm
  apply (R.spec code coefficient).decoratedContraction_iso f
  exact fun v => congrArg code (R.acceptedRep_role code coefficient M cap hs z hz v)

/-- Replacing the finite presentation of an accepted labelled map gives the
same class. -/
theorem acceptedRep_iso {W D : Type} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (H : RootedMap W D) (capH : Fintype.card W ≤ N) (sH : H.Spherical)
    (y : W → RoleLabel T) (hy : R.Accepts H y)
    (f : M.Iso H) (h : ∀ v, y (f.vertex v) = z v) :
    (R.acceptedFamily code coefficient N).IsIso (R.acceptedRep code coefficient M cap hs z hz)
      (R.acceptedRep code coefficient H capH sH y hy) := by
  let fM := M.toRepIso cap hs
  let fH := H.toRepIso capH sH
  let iso := (fM.symm.trans f).trans fH
  refine ⟨iso, Subtype.ext ?_⟩
  funext v
  obtain ⟨v,rfl⟩ := iso.vertex.surjective v
  change (z ∘ fM.vertex.symm) (iso.vertex.symm (iso.vertex v)) = (y ∘ fH.vertex.symm) (iso.vertex v)
  rw [iso.vertex.symm_apply_apply]
  change z (fM.vertex.symm v) = y (fH.vertex.symm (fH.vertex (f.vertex (fM.vertex.symm v))))
  rw [fH.vertex.symm_apply_apply, h]

end PortGraph.ReplacementTemplate.LocalRules

end

end SpectralBooks
end LinearAlgebra
end OAI

end

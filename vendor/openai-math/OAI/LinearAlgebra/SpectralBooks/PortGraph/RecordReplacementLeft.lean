-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinCost
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRightRoundTrip
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementOldRoot
import OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementList
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementAcceptedRep
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedCellCircuit
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentVertexCycles
import OAI.Geometry.HyperbolicGroups.IndexedFillingValue
import OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarReturnWord
import OAI.Geometry.HyperbolicGroups.PathHomotopyTopology
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarCertificateCounts
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementEncoder
import OAI.Geometry.HyperbolicGroups.BoundaryRotation
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentNamedNetwork

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementCatalogueSlots.lean
section

/-! # Agreement of the forward and local port tests on the record catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate

variable {F : Type} [Field F] {K w c N : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)

/-- Consecutive port numbers at each role of the chosen tree term. -/
def portOrder : Forward.PortOrder (C.templates (N:=N) (ε:=ε)) :=
  fun j v => (C.selected j).numbering v

theorem degree (j : C.Tag N ε) (v : (C.templates j).Role) :
    Fintype.card (LocalPort (C.templates j) v) ≤ 3 :=
  ((Fintype.card_congr ((C.selected j).slotEquiv v)).trans (Fintype.card_fin _)).le.trans
    (C.selected j).arity_le_three

/-- The role encoder and the locally checked four-slot lookup use identical
numbers for every incidence, including each end of a parallel edge or loop. -/
theorem rules_slot :
    (C.rules N ε).slot = Forward.slotOfOrders (T:=C.templates) C.portOrder C.degree := by
  funext a
  apply Function.Embedding.ext
  intro p
  apply Fin.ext
  rfl

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementRoundForward.lean
section

/-! # Forward map for a catalogue choice on a certified representative

Choose one entry of the bounded tree catalogue at every canonical patch.
The two ends of each exterior wire retain the original vertex labels, slots,
and polarities. The occurrence of the old root marks its tree root role.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (M : MapRep N)
    (t : (S.family C.Index).Label M)

abbrev forwardTag := S.choiceTag C.Index t

abbrev forwardPairing := S.choicePairing C.Index t C.templates (fun _ => Equiv.refl _)

abbrev forwardPieces := Forward.pieces (T := C.templates) (C.forwardTag S M t)

abbrev forwardLabel := Forward.label (T := C.templates) (C.forwardTag S M t)

/-- The tree root of the unique occurrence containing the old marked vertex. -/
def forwardRoot : StubPairing.Vertex (C.forwardPieces S M t) :=
  ⟨S.part M M.map.root,(C.templates (C.forwardTag S M t (S.part M M.map.root))).root⟩

local notation "pair" => C.forwardPairing S M t
local notation "tag" => C.forwardTag S M t

/-- The end of a retained cut wire lands in the occurrence of its old vertex. -/
theorem forward_end_occ (e : (pair).Wire) (b : Bool) :
    ((pair).ends (e,b)).1 = S.part M (M.map.graph.vertex e.val b) := by
  let P := S.partition M
  have hd := P.stubDart M.map (S.label M) (S.name M) (e,b)
  let d := (P.cutDarts M.map (S.label M) (S.name M)).symm (e,b)
  exact (P.owner_dart M.map (S.label M) (S.name M) d.1 d.2.val).symm.trans
    (congrArg (fun q : Fin M.edgeCount.val × Bool => S.part M (M.map.graph.vertex q.1 q.2)) hd)

theorem forward_reach : (pair).occurrenceGraph.ConnectedFrom (C.forwardRoot S M t).1 := by
  have eqGraph : (pair).occurrenceGraph = (M.map.graph.boundaryPairing (S.part M)).occurrenceGraph := by
    apply congrArg₂ PortGraph.mk
    · exact funext (fun e => C.forward_end_occ S M t e false)
    · exact funext (fun e => C.forward_end_occ S M t e true)
  rw [eqGraph]
  exact M.map.graph.boundaryPairing_connected (S.part M) (S.part_surjective M) M.map.connected

/-- The numbered replacement of a single old map and a complete choice of
tree-list indices, using the original cut wires and marked occurrence. -/
def forwardMap :=
  Forward.asMap tag pair C.portOrder C.degree (C.forwardRoot S M t) (C.forward_reach S M t)

theorem forward_portNumber (e : (pair).Edge (C.forwardPieces S M t)) (b : Bool) :
    (C.forwardMap S M t).portNumber e b = (endNumber (C.rules N ε).slot (Forward.namedEnd tag pair (e,b))).val := by
  rw [C.rules_slot]
  exact Forward.asMap_portNumber tag pair C.portOrder C.degree _ _ e b

private theorem record_root_iff (i : S.Occ M) :
    (∃ v, ((S.record M i).shape.typeAt v).root = true) ↔ i = S.part M M.map.root := by
  have eqSlot : (∃ v, ((S.record M i).shape.typeAt v).root = true) ↔
      ∃ v, PatchRecord.slots (S.block M i) (S.name M) v = M.map.root := by
    apply exists_congr
    intro v
    exact decide_eq_true_iff
  rw [eqSlot,PatchRecord.mem_slots_iff,S.mem_block]
  exact eq_comm

theorem forward_marked (v : StubPairing.Vertex (C.forwardPieces S M t)) :
    (C.rules N ε).marked (C.forwardLabel S M t v) ↔ v = (C.forwardMap S M t).root := by
  obtain ⟨i,v⟩ := v
  change (v = _ ∧ ∃ k, ((S.record M i).shape.typeAt k).root = true) ↔
    (⟨i,v⟩ : StubPairing.Vertex (C.forwardPieces S M t)) = C.forwardRoot S M t
  rw [record_root_iff]
  constructor
  · rintro ⟨hv,rfl⟩
    exact congrArg (Sigma.mk _) hv
  · intro he
    obtain rfl : i = S.part M M.map.root := congrArg Sigma.fst he
    exact ⟨(Sigma.mk.inj_iff.mp he).2.eq,rfl⟩

theorem forward_orient (e : (pair).Wire) (b : Bool) :
    (C.templates (tag ((pair).ends (e,b)).1)).direction ((pair).ends (e,b)).2 = b :=
  (S.partition M).orient M.map (S.label M) (S.name M) e b

theorem forward_identifiers : Function.Injective ((C.rules N ε).patchId ∘ tag) := by
  intro i j h
  apply Subtype.ext
  exact ((S.record_patch M i _).symm.trans h).trans (S.record_patch M j _)

/-- The labels and port numbers on a retained wire are precisely the two
old certificate values and the old slot at each of its endpoints. -/
theorem forward_oldEdge (e : (pair).Wire) :
    (C.rules N ε).oldEdge (Forward.liftTag tag _ ((pair).ends (e,false)))
      (Forward.liftTag tag _ ((pair).ends (e,true))) := by
  let P := S.partition M
  let j (b : Bool) := ((pair).ends (e,b)).1
  let d (b : Bool) := ((pair).ends (e,b)).2.val
  have hd (b : Bool) : P.oldDart M.map (S.label M) (S.name M) (j b) (d b) = (e.val,b) :=
    P.stubDart M.map (S.label M) (S.name M) _
  have owner (b : Bool) : P.vertexAt (S.name M) (j b) (d b).1 = M.map.graph.vertex e.val b :=
    (PatchRecord.actual_owner M.map _ (d b)).symm.trans
      (congrArg (fun q => M.map.graph.vertex q.1 q.2) (hd b))
  have number (b : Bool) : (d b).2.val = (M.map.slots _ ⟨(e.val,b),rfl⟩).val :=
    (PatchRecord.actual_slot M.map _ (d b)).symm.trans
      (congrArg (fun q => (M.map.slots _ ⟨q,rfl⟩).val) (hd b))
  change (MapLabels.tests N K ε).edge ((d false).2.castLE _) ((d true).2.castLE _)
    (S.label M (P.vertexAt (S.name M) (j false) (d false).1))
    (S.label M (P.vertexAt (S.name M) (j true) (d true).1))
  convert (S.pass M).2 e.val using 1
  · exact Fin.ext (number false)
  · exact Fin.ext (number true)
  · exact congrArg (S.label M) (owner false)
  · exact congrArg (S.label M) (owner true)

set_option maxHeartbeats 1200000 in
/-- Every forward choice passes the catalogue's actual small-map decoder. -/
theorem forward_accepts : (C.rules N ε).Accepts (C.forwardMap S M t) (C.forwardLabel S M t) :=
  Forward.asMap_accepts tag pair C.portOrder C.degree _ _ _ C.rules_slot
    (fun _ => trivial) (C.forward_marked S M t) (C.forward_orient S M t)
    (C.forward_identifiers S M t) (C.forward_oldEdge S M t)

/-- In the concrete catalogue the stub names of each term are already the
stub names of the old record. -/
theorem forwardPairing_eq : C.forwardPairing S M t = S.pairing M := by
  rfl

/-- The separated cut budget gives the exact vertex bound for one round. -/
theorem forward_cap {a : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ))) :
    Fintype.card (StubPairing.Vertex (C.forwardPieces S M t)) ≤ max 1 (N/a) := by
  apply (pair).card_assemble_le_of_cut_budget (C.forwardPieces S M t) ha
    (show Fintype.card (Fin M.vertexCount.val) ≤ N by simpa using Nat.le_of_lt_succ M.vertexCount.isLt)
    (C.forward_reach S M t) (fun j => (C.selected (tag j)).roles_le)
  let e : (pair).Wire ≃ M.map.graph.CrossEdge (S.part M) := Equiv.refl _
  rw [← hε, Fintype.card_congr e]
  exact S.cut_budget M

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementWeight.lean
section

/-! # Weight of the concrete replacement selected on an old map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations

variable {N K w c : ℕ} {ε : ℝ} {F : Type} [Field F] (C : ShapeCatalogue F K w c)

/-- Restricting the uniform catalogue coefficient to one template recovers
its local tables, for the direct term and for every pruned trivalent tree. -/
theorem roleTable_coefficient (j : C.Tag N ε) :
    roleTable C.coefficient j = (C.selected j).localTable :=
  roleTable_roleCoefficient (T := C.templates) (fun j => (C.selected j).localTable) j

/-- The old-width value of one position in the checked record's list. -/
abbrev termValue (r : Checked N K ε) (i : C.Index r) := (C.selected ⟨r,i⟩).value

variable (S : System N K ε) (M : MapRep N) (v : (S.family C.Index).Label M)

local notation "tg" => S.choiceTag C.Index v
local notation "templatesForMap" => C.templates (N:=N) (ε:=ε)
local notation "pieces" => Forward.pieces (T := templatesForMap) tg

/-- On the smaller assembly of the chosen records and indices, its accepted
class weight is exactly the chosen summand of the old-map expansion. No
boundary terms from the larger common alphabet remain. -/
theorem mapWeight_eq_choiceValue
    [DecidableEq (StubPairing.Vertex pieces)]
    (H : RootedMap (StubPairing.Vertex pieces) ((S.pairing M).Edge pieces))
    (src : H.graph = Forward.graph (T := templatesForMap) tg (S.pairing M))
    (ports : ∀ e b, H.portNumber e b =
      (endNumber (C.rules N ε).slot (Forward.namedEnd (T := templatesForMap) tg (S.pairing M) (e,b))).val)
    (pass : (C.rules N ε).Accepts H (Forward.label (T := templatesForMap) tg)) :
    (C.rules N ε).roleContraction H C.coefficient ⟨Forward.label tg,pass⟩ =
      S.choiceValue M C.Index C.termValue v := by
  apply Forward.mapWeight_of_paddedTerms (T := templatesForMap) tg (S.pairing M) (C.rules N ε) C.coefficient
    H src ports pass (Nat.pow_le_pow_right (by decide) (by omega : w ≤ 8*w))
    (fun i => C.termValue (S.checked M i) (v i))
  intro i x
  exact (congrArg (fun U => (C.templates (tg i)).graph.openValue (C.templates (tg i)).attach U x)
    (C.roleTable_coefficient (tg i))).trans ((C.selected (tg i)).openValue_all x)


set_option maxHeartbeats 1000000 in
/-- The accepted, numbered, rooted forward representative has the selected
old weight for every choice of an actual term in every canonical record. -/
theorem forwardWeight_eq_choiceValue :
    (C.rules N ε).roleContraction (C.forwardMap S M v) C.coefficient
      ⟨C.forwardLabel S M v,C.forward_accepts S M v⟩ = S.choiceValue M C.Index C.termValue v :=
  C.mapWeight_eq_choiceValue S M v (C.forwardMap S M v) rfl
    (C.forward_portNumber S M v) (C.forward_accepts S M v)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementRoundTransport.lean
section

/-! # Isomorphism invariance of the actual chosen tree replacement -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices UniformDecorations
variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ}
  (C : ShapeCatalogue F K w c) (S : System N K ε) {M H : MapRep N}
  (t : (S.family C.Index).Label M) (u : (S.family C.Index).Label H)
  (f : M.map.Iso H.map) (move : (S.family C.Index).move f t = u)

include move
set_option maxHeartbeats 1600000

/-- Both the checked record and its list position agree at matched occurrences. -/
theorem forward_tag_iso (i : S.Occ M) :
    C.forwardTag S M t i = C.forwardTag S H u (S.occEquiv f i) := by
  subst u
  exact (S.family_move_sigma C.Index f t i).symm

/-- The old cut pairing transports through the equal record and list tags. -/
theorem forward_pairing_iso :
    Forward.KeepsEnds (T := C.templates) (C := C.forwardPairing S M t) (D := C.forwardPairing S H u)
      (S.occEquiv f) (C.forward_tag_iso S t u f move) (S.crossEdgeEquiv f) := by
  intro e b
  exact S.pairing_iso f e b

/-- Renaming an old map gives a rooted, numbered isomorphism of its two
actual replacements for any transported choice of list positions. -/
def forwardIso : (C.forwardMap S M t).Iso (C.forwardMap S H u) :=
  Forward.transportIso (T := C.templates) (tag := C.forwardTag S M t) (tag' := C.forwardTag S H u)
    (C := C.forwardPairing S M t) (D := C.forwardPairing S H u) (S.occEquiv f) (C.forward_tag_iso S t u f move) (S.crossEdgeEquiv f)
    (C.forward_pairing_iso S t u f move) (C.forwardMap S M t) (C.forwardMap S H u) rfl rfl (C.rules N ε).marked
    (C.forward_marked S M t) (C.forward_marked S H u) (C.rules N ε).slot
    (C.forward_portNumber S M t) (C.forward_portNumber S H u)

theorem forwardIso_role (v : StubPairing.Vertex (C.forwardPieces S M t)) :
    C.forwardLabel S H u ((C.forwardIso S t u f move).vertex v) = C.forwardLabel S M t v :=
  Forward.transport_label (S.occEquiv f) (C.forward_tag_iso S t u f move) (S.crossEdgeEquiv f)
    (C.forward_pairing_iso S t u f move) v

/-- Normalizing the two accepted labelled replacement maps to finite
vertex and edge names preserves their equality up to isomorphism. -/
theorem forward_accepted_iso {N' h : ℕ} (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)
    (capM : Fintype.card (StubPairing.Vertex (C.forwardPieces S M t)) ≤ N')
    (capH : Fintype.card (StubPairing.Vertex (C.forwardPieces S H u)) ≤ N')
    (sphereM : (C.forwardMap S M t).Spherical) (sphereH : (C.forwardMap S H u).Spherical) :
    ((C.rules N ε).acceptedFamily code C.coefficient N').IsIso
      ((C.rules N ε).acceptedRep code C.coefficient _ capM sphereM _ (C.forward_accepts S M t))
      ((C.rules N ε).acceptedRep code C.coefficient _ capH sphereH _ (C.forward_accepts S H u)) :=
  (C.rules N ε).acceptedRep_iso code C.coefficient _ capM sphereM _ (C.forward_accepts S M t)
    _ capH sphereH _ (C.forward_accepts S H u) (C.forwardIso S t u f move) (C.forwardIso_role S t u f move)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementRightIso.lean
section

/-! # The concrete catalogue's right inverse on role-decorated map classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue
open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (S : System N K ε) {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (H : RootedMap V E) (z : V → RoleLabel (C.templates (N:=N) (ε:=ε))) (ok : (C.rules N ε).Accepts H z)

private abbrev saved := (C.decode S H z ok).decorated C.Index (fun d => d.1.2)


set_option maxHeartbeats 1600000 in
/-- Every vertex of the smaller input corresponds to its original catalogue
tag and numbered role after decoding and forward replacement. -/
def rightMapIso : H.Iso (C.forwardMap S (saved C S H z ok).1 (saved C S H z ok).2) :=
  let d := C.decode S H z ok
  let stub := fun j : C.Tag N ε => Equiv.refl j.1.val.shape.Stub
  let vv := ok.2.2.choose
  let ee := ok.2.2.choose_spec
  let t := saved C S H z ok
  smallIso (T := C.templates) (H := H) (slot := (C.rules N ε).slot) (z := z) vv ee (C.forwardTag S t.1 t.2) (C.forwardPairing S t.1 t.2) d.recovered.occ
    (DecodedChoices.savedTag C.Index vv ee stub d) (DecodedChoices.savedExterior C.Index vv ee stub d)
    (DecodedChoices.savedPaired C.Index vv ee stub d) (C.forwardMap S t.1 t.2) rfl (C.rules N ε).marked ok.2.1
    (C.forward_marked S t.1 t.2) (C.forward_portNumber S t.1 t.2)

set_option maxHeartbeats 1600000 in
theorem rightMapIso_label (v : V) :
    C.forwardLabel S (saved C S H z ok).1 (saved C S H z ok).2 ((C.rightMapIso S H z ok).vertex v) = z v :=
  let d := C.decode S H z ok
  let stub := fun j : C.Tag N ε => Equiv.refl j.1.val.shape.Stub
  let vv := ok.2.2.choose
  let ee := ok.2.2.choose_spec
  let t := saved C S H z ok
  smallLabel (T := C.templates) (H := H) (slot := (C.rules N ε).slot) (z := z) vv ee (C.forwardTag S t.1 t.2) (C.forwardPairing S t.1 t.2) d.recovered.occ
    (DecodedChoices.savedTag C.Index vv ee stub d) (DecodedChoices.savedExterior C.Index vv ee stub d)
    (DecodedChoices.savedPaired C.Index vv ee stub d) v

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordContourReturnForest.lean
section

/-! # The record contour on the assembled piece's port names

Reading a port name identifies the internal wire pairing with the opposite
in the record. Relabeling the vertex and forest permutations therefore gives
the same boundary walk and cycle cost in the assembly coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

/-- The recorded port rotation in internal wire and stub coordinates. -/
def pieceContourTurn : Perm ((R.toPiece.Edge × Bool) ⊕ R.Stub) :=
  R.endEquiv.symm.permCongr R.contourTurn

/-- The retained internal wire pairing in the piece coordinates. -/
def pieceForest : Perm ((R.toPiece.Edge × Bool) ⊕ R.Stub) :=
  R.endEquiv.symm.permCongr (swaps R.contourForest)

@[simp] theorem endEquiv_pieceContourTurn (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv (R.pieceContourTurn x) = R.contourTurn (R.endEquiv x) :=
  R.endEquiv.apply_symm_apply _

@[simp] theorem endEquiv_pieceForest (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv (R.pieceForest x) = swaps R.contourForest (R.endEquiv x) :=
  R.endEquiv.apply_symm_apply _

@[simp] theorem endEquiv_pieceContour (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv ((R.pieceContourTurn * R.pieceForest) x) = R.contourPerm (R.endEquiv x) := by
  simp only [mul_apply, endEquiv_pieceContourTurn, endEquiv_pieceForest, contourPerm]

theorem endEquiv_insideMate (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv (Equiv.sumCongr PortGraph.cross (Equiv.refl _) x) = R.opposite (R.endEquiv x) := by
  rcases x with ⟨e,(_|_)⟩ | s
  · rfl
  · exact (R.involutive e.val).symm
  · exact s.property.symm

/-- In a family of assembled records, the right-hand alternative is the action
of `StubPairing.insideMate` for this occurrence. -/
theorem pieceForest_sub (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.pieceForest x = x ∨ R.pieceForest x = Equiv.sumCongr PortGraph.cross (Equiv.refl _) x := by
  rcases R.contourForest_sub (R.endEquiv x) with h | h
  · exact Or.inl (R.endEquiv.injective ((R.endEquiv_pieceForest x).trans h))
  · exact Or.inr (R.endEquiv.injective ((R.endEquiv_pieceForest x).trans
      (h.trans (R.endEquiv_insideMate x).symm)))

/-- The relabeling identifies the support with the same set of numbered ports. -/
theorem pieceForest_support_card :
    R.pieceForest.support.card = (swaps R.contourForest).support.card := by
  apply Finset.card_bij' (fun x _ => R.endEquiv x) (fun y _ => R.endEquiv.symm y)
  · intro x hx
    exact mem_support.mpr (fun h => mem_support.mp hx
      (R.endEquiv.injective ((R.endEquiv_pieceForest x).trans h)))
  · intro y hy
    refine mem_support.mpr (fun h => mem_support.mp hy ?_)
    simpa only [endEquiv_pieceForest, apply_symm_apply] using congrArg R.endEquiv h
  · exact fun x _ => R.endEquiv.symm_apply_apply x
  · exact fun y _ => R.endEquiv.apply_symm_apply y

/-- Merging vertex cycles into the piece contours costs half the forest support. -/
theorem pieceForest_cycle_cost :
    2 * (cycles R.pieceContourTurn - cycles (R.pieceContourTurn * R.pieceForest)) =
      (R.pieceForest.support.card : ℤ) := by
  rw [cycles_equiv _ _ R.endEquiv R.endEquiv_pieceContourTurn,
    cycles_equiv _ _ R.endEquiv R.endEquiv_pieceContour, R.pieceForest_support_card]
  exact R.contourForest_cycle_cost

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordContourReturn.lean
section

/-! # First return of a numbered record in assembly coordinates

An assembly dart records its wire end or its stub name. Transporting the old
contour along that identification preserves its orientation. The literal first
return on the right summand is the cycle on the recorded list of stub names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

open PlanarSurgery
variable {K : ℕ} (R : PatchShape K)

theorem pieceContour_step (x : R.Dart) :
    R.endEquiv.symm (R.contourPerm x) = (R.pieceContourTurn * R.pieceForest) (R.endEquiv.symm x) := by
  simp [pieceContourTurn, pieceForest, contourPerm, Equiv.permCongr_apply, mul_apply]

/-- The assembled piece still has a single contour, with closing ports identified by name. -/
theorem pieceContour_sameCycle (hc : R.InternallyConnected) (x y : (R.Wire × Bool) ⊕ R.Stub) :
    (R.pieceContourTurn * R.pieceForest).SameCycle x y := by
  obtain ⟨a, rfl⟩ := R.endEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := R.endEquiv.symm.surjective y
  exact semiconj_perm_sameCycle R.pieceContour_step (R.contourPerm_sameCycle hc a b)

theorem pieceContour_covers (hc : R.InternallyConnected) (h : Nonempty R.Stub) :
    Covers (R.pieceContourTurn * R.pieceForest) Function.Embedding.inr :=
  fun x => ⟨h.some, R.pieceContour_sameCycle hc x _⟩

private theorem read_endEquiv (x : R.Dart) :
    ((R.endEquiv.symm x).getRight?).map Subtype.val = Option.guard (fun x => decide (R.opposite x = x)) x := by
  obtain ⟨z, rfl⟩ := R.endEquiv.surjective x
  rw [Equiv.symm_apply_apply]
  rcases z with ⟨e, (_ | _)⟩ | s
  · change none = Option.guard _ e.val
    simp [Option.guard, e.property.1]
  · change none = Option.guard _ (R.opposite e.val)
    have hne : R.opposite (R.opposite e.val) ≠ R.opposite e.val := by
      rw [R.involutive]
      exact e.property.1.symm
    simp [Option.guard, hne]
  · change some s.val = Option.guard _ s.val
    simp [Option.guard, s.property]

/-- Dropping the wire summand from the transported contour recovers the recorded names. -/
theorem pieceContour_read_word :
    (R.contourWord.map R.endEquiv.symm).filterMap Sum.getRight? = R.contourStubWord := by
  apply List.map_injective_iff.2 Subtype.val_injective
  rw [R.contourStubWord_values, List.filterMap_map, List.map_filterMap, ← List.filterMap_eq_filter]
  apply congrArg (fun f => List.filterMap f R.contourWord)
  funext x
  exact R.read_endEquiv x

/-- The positive first return on named stubs in the old assembled piece is
exactly the cyclic permutation of the canonical filtered word. -/
theorem pieceContour_onStubs (hc : R.InternallyConnected)
    (cover : Covers (R.pieceContourTurn * R.pieceForest) Function.Embedding.inr) :
    onStubs (R.pieceContourTurn * R.pieceForest) Function.Embedding.inr cover = R.contourStubWord.formPerm := by
  have h := R.contourWord_isBoundary.map _ R.endEquiv.symm.injective R.pieceContour_step
  have hr : Function.IsPartialInv (Sum.inr : R.Stub → (R.Wire × Bool) ⊕ R.Stub) Sum.getRight? := by
    intro s d
    exact Sum.getRight?_eq_some_iff.trans eq_comm
  have h' := onStubs_boundary_of_read _ Function.Embedding.inr cover _ hr h
  have hword := Eq.mp (congrArg (IsBoundary (onStubs _ _ cover)) R.pieceContour_read_word) h'
  exact Equiv.ext fun s => hword.turn _ (R.mem_contourStubWord hc s)

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/OldAssemblyForest.lean
section

/-! # The forest and stub order of the reconstructed old map

The rotation of the old numbered map agrees with the rotation read in each
record. Its forest consists of the wires retained by the recorded Kruskal
order. Thus its returns to the stubs use the recorded positive boundary word.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
    (connected : ∀ j, (R j).shape.InternallyConnected)

/-- Disk contours obtained from the sorted old records and their internal wires. -/
def diskData : StubPairing.PieceDiskData (pieces R) where
  turn j := (R j).shape.pieceContourTurn
  forest j := (R j).shape.pieceForest
  subpair j := (R j).shape.pieceForest_sub
  oneBoundary j := (R j).shape.pieceContour_sameCycle (connected j)
  cost j := by
    have h := (R j).shape.pieceForest_cycle_cost
    simp only [HyperbolicObstruction.PictureSwitch.cycles_eq_card_classes] at h ⊢
    convert! h using 1
    congr 3
    exact Subsingleton.elim _ _

theorem diskData_stubTurn (live : ∀ j, Nonempty (R j).shape.Stub) (j : J) :
    (diskData R connected).stubTurn (pieces R) live j = (R j).shape.contourStubWord.formPerm :=
  (R j).shape.pieceContour_onStubs (connected j) _

variable (C : StubPairing (fun j => (R j).shape.Stub)) [Fintype J]
    (r : vertices R) (hc : (graph R C).ConnectedFrom r)

/-- The reconstructed old map uses these same local rotations, including at
the original ends of cut wires. -/
theorem diskData_asMap_turn (x : C.Edge (pieces R) × Bool) :
    C.dartEquiv (pieces R) ((asMap R C r hc).num.turn x) =
      Equiv.sigmaCongrRight (diskData R connected).turn (C.dartEquiv (pieces R) x) :=
  dartEquiv_asMap_turn R C r hc x

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/TrivalentNamedForest.lean
section

/-! # First return of the actual tree forest in named dart coordinates

Turning at the vertices and crossing all the internal wires follows the disk
boundary. Reading the named stubs along this orbit gives the cyclic permutation
of the original boundary list.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PlanarPatch.TrivalentTree
open PlanarSurgery

variable {K V S : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)

abbrev NamedEnd (S : Type*) := (t.InternalWire × Bool) ⊕ S

/-- Name the boundary stubs, preserving both darts of each internal edge. -/
def nameEnds (e : t.Stub ≃ S) : t.TreeEnd ≃ t.NamedEnd S := Equiv.sumCongr (.refl _) e

variable (h : [] ∈ t.branchAddresses) (e : t.Stub ≃ S)

/-- The vertex rotation in the original boundary names. -/
def namedTurn : Perm (t.NamedEnd S) := (t.nameEnds e).permCongr (t.positiveTurn h)

/-- The internal forest involution in the names of the closed occurrence. -/
def namedMate (S : Type*) : Perm (t.NamedEnd S) := Equiv.sumCongr PortGraph.cross (Equiv.refl S)

theorem nameEnds_turn (a : t.TreeEnd) :
    t.nameEnds e (t.positiveTurn h a) = t.namedTurn h e (t.nameEnds e a) := by simp [namedTurn]

theorem nameEnds_mate (a : t.TreeEnd) :
    t.nameEnds e (t.internalPairing a) = t.namedMate S (t.nameEnds e a) := by
  rcases a with ⟨w,b⟩ | s <;> rfl

theorem nameEnds_diskTurn (a : t.TreeEnd) :
    t.nameEnds e (t.diskTurn h a) = (t.namedTurn h e * t.namedMate S) (t.nameEnds e a) := by
  rw [diskTurn, mul_apply, mul_apply, nameEnds_turn, nameEnds_mate]

/-- The tree disk visits all occurrence darts in a single orbit. -/
theorem sameCycle_namedContour (a b : t.NamedEnd S) :
    (t.namedTurn h e * t.namedMate S).SameCycle a b := by
  obtain ⟨a,rfl⟩ := (t.nameEnds e).surjective a
  obtain ⟨b,rfl⟩ := (t.nameEnds e).surjective b
  exact semiconj_perm_sameCycle (t.nameEnds_diskTurn h e)
    ((t.diskWalk_isBoundary h).sameCycle (t.diskWalk_all h a) (t.diskWalk_all h b))

/-- Every contour reaches a named boundary stub, including the root output stub. -/
theorem covers_namedContour : Covers (t.namedTurn h e * t.namedMate S) (.inr : S ↪ t.NamedEnd S) :=
  fun a => ⟨e none, t.sameCycle_namedContour h e a _⟩

private def readNamed (a : t.NamedEnd S) : Option S := Sum.elim (fun _ => none) some a

private theorem readNamed_partialInv :
    Function.IsPartialInv (.inr : S ↪ t.NamedEnd S) (t.readNamed (S := S)) := by
  rintro s (p | s')
  · simp [readNamed]
  · simp [readNamed, eq_comm]

private theorem namedWord (out : V) (nd : (out :: t.labels).Nodup)
    (all : ∀ v, v ∈ out :: t.labels) :
    (((t.diskWalk h).map (t.nameEnds (t.stubNames out nd all))).filterMap t.readNamed) =
      out :: t.labels := by
  rw [← t.diskWalk_namedStubs h out nd all, List.map_filterMap, List.filterMap_map]
  congr 1
  funext a
  cases a <;> rfl

/-- First return to the named boundary runs through the output and then the
ordered input names, including the closing step back to the output. -/
theorem onStubs_namedContour [Fintype V] [DecidableEq V] (out : V)
    (nd : (out :: t.labels).Nodup) (all : ∀ v, v ∈ out :: t.labels) :
    let names := t.stubNames out nd all
    onStubs (t.namedTurn h names * t.namedMate V) .inr (t.covers_namedContour h names) =
      (out :: t.labels).formPerm := by
  let e := t.stubNames out nd all
  have hw := (t.diskWalk_isBoundary h).map (t.nameEnds e) (t.nameEnds e).injective (t.nameEnds_diskTurn h e)
  have hr := onStubs_boundary_of_read _ _ (t.covers_namedContour h e)
    t.readNamed (t.readNamed_partialInv (S := V)) hw
  rw [show (((t.diskWalk h).map (t.nameEnds e)).filterMap t.readNamed) = out :: t.labels from
    t.namedWord h out nd all] at hr
  apply Equiv.ext
  exact fun v => hr.turn v (all v)

/-- Every internal edge merges two successive vertex cycles. The final contour
has one cycle and the edge pairing moves two darts per merge. -/
theorem namedForest_euler [Fintype S] :
    2 * (cycles (t.namedTurn h e) - cycles (t.namedTurn h e * t.namedMate S)) =
      ((t.namedMate S).support.card : ℤ) := by
  have ht := (cycles_equiv _ _ (t.nameEnds e) (t.nameEnds_turn h e)).symm.trans
    (t.cycles_positiveTurn h)
  have hdisk := (t.diskWalk_isBoundary h).cycles_eq_one (t.diskWalk_all h)
    (List.ne_nil_of_mem (t.diskWalk_all h (.inr none)))
  have hc := (cycles_equiv _ _ (t.nameEnds e) (t.nameEnds_diskTurn h e)).symm.trans hdisk
  have hs (a : t.TreeEnd) :
      a ∈ t.internalPairing.support ↔ t.nameEnds e a ∈ (t.namedMate S).support := by
    simp only [mem_support, ← nameEnds_mate]
    exact (not_congr (t.nameEnds e).injective.eq_iff).symm
  have hcard := Fintype.card_congr ((t.nameEnds e).subtypeEquiv hs)
  simp only [Fintype.card_coe] at hcard
  have hr := t.card_internalWire_add_one h
  have hi := t.internalPairing_support_card
  omega

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TrivalentNumberedTurn.lean
section

/-! # Vertex rotations of numbered trivalent pieces

The assembly's rotation depends only on the numbering of the local ports of
the occurrence. Substituting the output-left-right numbering yields the
positive turn of the named trivalent tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv

namespace PortGraph

universe u
variable {S : Type u}

namespace OpenPiece
variable (O : OpenPiece S)

abbrev Ports (v : O.Vertex) := O.graph.Port v ⊕ {s // O.attach s = v}

/-- Gather the ports by owner in an open piece. -/
def localDarts : (Σ v, O.Ports v) ≃ ((O.Edge × Bool) ⊕ S) :=
  StubPairing.piecePorts (fun _ : PUnit.{u+1} => O) .unit

/-- A cycle through the numbered ports at each vertex of one open piece. -/
def slotTurn {n : O.Vertex → ℕ} (num : ∀ v, O.Ports v ≃ Fin (n v)) : Perm ((O.Edge × Bool) ⊕ S) :=
  O.localDarts.permCongr (Equiv.sigmaCongrRight fun v => (num v).symm.permCongr (finRotate _))

theorem slotTurn_port {n : O.Vertex → ℕ} (num : ∀ v, O.Ports v ≃ Fin (n v))
    (v : O.Vertex) (p : O.Ports v) :
    O.slotTurn num (O.localDarts ⟨v,p⟩) = O.localDarts ⟨v,(num v).symm (finRotate _ (num v p))⟩ := by
  simp [slotTurn]

private theorem rotate_cast {n m : ℕ} (h : n = m) (i : Fin n) :
    (finCongr h).symm (finRotate _ (finCongr h i)) = finRotate n i := by
  subst m
  rfl

/-- Replacing a slot count by an equal natural number preserves the turn. -/
theorem slotTurn_finCongr {n m : O.Vertex → ℕ} (num : ∀ v, O.Ports v ≃ Fin (n v))
    (hm : ∀ v, n v = m v) :
    O.slotTurn (fun v => (num v).trans (finCongr (hm v))) = O.slotTurn num := by
  ext a
  obtain ⟨⟨v,p⟩,rfl⟩ := O.localDarts.surjective a
  simp only [slotTurn_port, Equiv.trans_apply, Equiv.symm_trans_apply, rotate_cast]

end OpenPiece

/-- The assembly's occurrence rotation is the rotation of the single numbered piece. -/
theorem StubPairing.pieceTurn_eq_slotTurn {J : Type u} {T : J → Type u} [∀ j, Fintype (T j)]
    (P : ∀ j, OpenPiece (T j)) (num : StubPairing.PieceNumbering P) (j : J) :
    StubPairing.pieceTurn P num j = (P j).slotTurn (num j) := by
  have he : StubPairing.piecePorts P j = (P j).localDarts := by
    ext ⟨v,p⟩
    cases p <;> rfl
  unfold StubPairing.pieceTurn OpenPiece.slotTurn
  rw [he]

end PortGraph

namespace PlanarPatch.TrivalentTree

open PortGraph

variable {K V : Type*} {S : Type} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
    (h : [] ∈ t.branchAddresses) (e : t.Stub ≃ S)

/-- The literal trivalent incidence piece with its boundary given original names. -/
def namedPiece : OpenPiece S where
  Vertex := t.Role
  Edge := t.InternalWire
  graph := t.internalGraph
  attach := t.attach h ∘ e.symm

private theorem namedPiece_localDarts (v : t.Role) (p : (t.namedPiece h e).Ports v) :
    (t.namedPiece h e).localDarts ⟨v,p⟩ = t.nameEnds e ((t.namedDartEquiv h e.symm v) p).val := by
  cases p with
  | inl p => rfl
  | inr p =>
    change Sum.inr p.val = Sum.inr (e (e.symm p.val))
    rw [e.apply_symm_apply]

/-- Turning to the successor of the numbered slot in the assembly is the
positive turn in the trivalent tree's named contour. -/
theorem slotTurn_eq_namedTurn :
    (t.namedPiece h e).slotTurn (t.namedSlotEquiv h e.symm) = t.namedTurn h e := by
  ext a
  obtain ⟨⟨v,p⟩,rfl⟩ := (t.namedPiece h e).localDarts.surjective a
  obtain ⟨i,rfl⟩ := (t.namedSlotEquiv h e.symm v).symm.surjective p
  let n : (v : (t.namedPiece h e).Vertex) → (t.namedPiece h e).Ports v ≃ Fin 3 :=
    t.namedSlotEquiv h e.symm
  change (t.namedPiece h e).slotTurn n ((t.namedPiece h e).localDarts ⟨v, (n v).symm i⟩) =
    t.namedTurn h e ((t.namedPiece h e).localDarts ⟨v, (n v).symm i⟩)
  rw [(t.namedPiece h e).slotTurn_port n v ((n v).symm i), Equiv.apply_symm_apply]
  rw [t.namedPiece_localDarts h e v ((n v).symm (finRotate _ i)),
    t.namedPiece_localDarts h e v ((n v).symm i), ← nameEnds_turn]
  exact congrArg (t.nameEnds e) (t.positiveTurn_namedSlot h e.symm v i).symm

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordContourSmallReturn.lean
section

/-! # Boundary of the one-role replacement

Every dart of a direct term is an old named stub. Its vertex ports are numbered
in contour order, so one turn already reaches the next stub in the old word.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape
open ReplacementTemplate PlanarSurgery

variable {K : ℕ} (R : PatchShape K)

/-- The direct term turns through the named stubs in their old contour order. -/
def singleTurn : Perm ((Empty × Bool) ⊕ R.Stub) :=
  Equiv.sumCongr (.refl _) R.contourStubWord.formPerm

/-- Cross all internal wires in the one-role term. -/
def singleMate : Perm ((Empty × Bool) ⊕ R.Stub) :=
  Equiv.sumCongr PortGraph.cross (.refl _)

@[simp] theorem singleMate_eq_one : R.singleMate = 1 := by
  apply Equiv.ext
  rintro (⟨e,_⟩ | s)
  · exact e.elim
  · rfl

private theorem contourStubWord_successor (hc : R.InternallyConnected)
    (i : Fin (Fintype.card R.Stub)) :
    R.contourStubWord.formPerm (R.contourStubEquiv hc i) =
      R.contourStubEquiv hc (finRotate _ i) := by
  rw [R.contourStubWord_eq_ofFn hc, List.ofFn_eq_map,
    formPerm_map_apply _ (R.contourStubEquiv hc).injective,
    ← (finRange_boundary _).turn i (List.mem_finRange i)]

/-- The single role's actual local port numbering gives the stated boundary turn. -/
theorem singleTurn_numbered (hc : R.InternallyConnected) :
    ((singleRole (fun s : R.Stub => s.val.side)).piece).slotTurn
      (singleNumbering _ (R.contourStubEquiv hc).symm) = R.singleTurn := by
  let O := (singleRole (fun s : R.Stub => s.val.side)).piece
  let num : (v : O.Vertex) → O.Ports v ≃ Fin (Fintype.card R.Stub) :=
    singleNumbering (fun s : R.Stub => s.val.side) (R.contourStubEquiv hc).symm
  apply Equiv.ext
  intro d
  obtain ⟨⟨v,p⟩,rfl⟩ := O.localDarts.surjective d
  obtain ⟨i,rfl⟩ := (num v).symm.surjective p
  change O.slotTurn num (O.localDarts ⟨v,(num v).symm i⟩) = _
  rw [OpenPiece.slotTurn_port, Equiv.apply_symm_apply]
  exact congrArg Sum.inr (R.contourStubWord_successor hc i).symm

/-- The contour has one orbit whenever there are any darts. -/
theorem singleContour_sameCycle (hc : R.InternallyConnected) (x y : (Empty × Bool) ⊕ R.Stub) :
    (R.singleTurn * R.singleMate).SameCycle x y := by
  rw [singleMate_eq_one, mul_one]
  rcases x with ⟨e,_⟩ | x
  · exact e.elim
  rcases y with ⟨e,_⟩ | y
  · exact e.elim
  have hb : IsBoundary R.contourStubWord.formPerm R.contourStubWord :=
    ⟨R.contourStubWord_nodup, fun _ _ => rfl⟩
  exact semiconj_perm_sameCycle (j := Sum.inr) (fun _ => rfl)
    (hb.sameCycle (R.mem_contourStubWord hc x) (R.mem_contourStubWord hc y))

/-- The empty forest removes no vertex cycles and has no moved darts. -/
theorem singleContour_cost :
    2 * (cycles R.singleTurn - cycles (R.singleTurn * R.singleMate)) =
      (R.singleMate.support.card : ℤ) := by simp

/-- Every stub is marked, so this cover also handles the dartless direct term. -/
theorem singleContour_covers :
    Covers (R.singleTurn * R.singleMate) (.inr : R.Stub ↪ (Empty × Bool) ⊕ R.Stub) := by
  rintro (⟨e,_⟩ | s)
  · exact e.elim
  · exact ⟨s, .rfl⟩

/-- The first positive return word at a direct term agrees with the record. -/
theorem singleContour_onStubs
    (cover : Covers (R.singleTurn * R.singleMate) (.inr : R.Stub ↪ (Empty × Bool) ⊕ R.Stub)) :
    onStubs _ _ cover = R.contourStubWord.formPerm := by
  apply Equiv.ext
  intro s
  exact firstStub_mark _ _ cover (R.contourStubWord.formPerm s)

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementDisk.lean
section

/-! # The disk certificate of each actual replacement term

The local rotation comes from the template's numbered ports and the forest
uses every internal edge of the selected tree. The first return to named
stubs is precisely the old record's contour in either branch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
set_option maxHeartbeats 400000
namespace PortGraph.PatchShape.RecordTerm

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch PlanarSurgery
open PlanarPatch UniformDecorations ReplacementTemplate

variable {K w : ℕ} {F : Type} [Field F] {R : PatchShape K} {hc : R.InternallyConnected}
  (u : R.RecordTerm hc w F)

abbrev Dart := (u.piece.Edge × Bool) ⊕ R.Stub

/-- Rotation at the numbered ports of the actual selected term. -/
def turn : Perm u.Dart := u.piece.slotTurn u.slotEquiv

/-- All internal wires of the replacement tree are retained in its disk. -/
def mate : Perm u.Dart := Equiv.sumCongr PortGraph.cross (Equiv.refl _)

private theorem turn_direct (small : Fintype.card R.Stub ≤ 3) :
    (direct (hc := hc) (w := w) (F := F) small).turn = R.singleTurn := R.singleTurn_numbered hc

private theorem turn_pruned {b : ℕ} (total : Fintype.card R.Stub = b+1) (large : 3 ≤ b)
    (t : TrivalentTree (MvPolynomial (UniformDecorations.Address w) F) (fun _ : R.Stub => 2^w) (2^w))
    (labels : t.labels = (List.finRange b).map (fun i => (R.contourSlots hc total).symm i.castSucc))
    (bd n c) :
    (pruned total large t labels bd n c).turn =
      t.namedTurn (rootMem total large t labels) (stubEquiv total t labels).symm :=
  t.slotTurn_eq_namedTurn (rootMem total large t labels) (stubEquiv total t labels).symm

/-- Cutting through every internal edge leaves just one boundary cycle. -/
theorem contour_sameCycle (a b : u.Dart) : (u.turn * u.mate).SameCycle a b := by
  cases u with
  | direct small =>
    rw [turn_direct]
    exact R.singleContour_sameCycle hc a b
  | pruned total large t labels bd n c =>
    rw [turn_pruned]
    exact t.sameCycle_namedContour _ _ a b

private theorem transportCost {A : Type*} {d₁ d₂ : DecidableEq A} {f₁ f₂ : Fintype A}
    {p q : Perm A}
    (h : 2 * (@cycles A d₁ f₁ p - @cycles A d₁ f₁ (p*q)) = ((@Equiv.Perm.support A d₁ f₁ q).card : ℤ)) :
    2 * (@cycles A d₂ f₂ p - @cycles A d₂ f₂ (p*q)) = ((@Equiv.Perm.support A d₂ f₂ q).card : ℤ) := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  obtain rfl : f₁ = f₂ := Subsingleton.elim _ _
  exact h

/-- Euler cost of the full replacement tree, counting both ends of each wire. -/
theorem contour_cost :
    2 * (cycles u.turn - cycles (u.turn * u.mate)) = (u.mate.support.card : ℤ) := by
  cases u with
  | direct small =>
    rw [turn_direct]
    exact transportCost R.singleContour_cost
  | pruned total large t labels bd n c =>
    rw [turn_pruned]
    exact transportCost (t.namedForest_euler (rootMem total large t labels) (stubEquiv total t labels).symm)

/-- Deleting the internal darts from the disk boundary keeps exactly the
canonical cyclic word of the old patch. -/
theorem contour_onStubs (cover : Covers (u.turn * u.mate) (.inr : R.Stub ↪ u.Dart)) :
    onStubs _ _ cover = R.contourStubWord.formPerm := by
  cases u with
  | direct small =>
    revert cover
    rw [turn_direct]
    intro cover
    exact R.singleContour_onStubs cover
  | pruned total large t labels bd n c =>
    revert cover
    rw [turn_pruned]
    intro cover
    exact (t.onStubs_namedContour (rootMem total large t labels) _
      (stubNames_complete total t labels).1 (stubNames_complete total t labels).2).trans
        (formPerm_labels total t labels)

section Family

variable {J : Type} {S : J → PatchShape K} {conn : ∀ j, (S j).InternallyConnected}
  (U : ∀ j, (S j).RecordTerm (conn j) w F)

/-- A mixed family of genuine replacement terms has the assembled disk certificate. -/
def pieceDiskData : StubPairing.PieceDiskData (fun j => (U j).piece) where
  turn j := (U j).turn
  forest j := (U j).mate
  subpair _ _ := Or.inr rfl
  oneBoundary j := (U j).contour_sameCycle
  cost j := transportCost (U j).contour_cost

/-- The certificate's local turn agrees with the actual piece numbering. -/
theorem pieceTurn_eq (j : J) :
    StubPairing.pieceTurn (fun j => (U j).piece) (fun j => (U j).numbering) j =
      (pieceDiskData U).turn j :=
  (StubPairing.pieceTurn_eq_slotTurn (fun i => (U i).piece) (fun i => (U i).numbering) j).trans
    ((U j).piece.slotTurn_finCongr (U j).slotEquiv _)

/-- Returning to a live patch's boundary recovers the old record order. -/
theorem pieceDiskData_stubTurn (live : ∀ j, Nonempty (S j).Stub) (j : J) :
    (pieceDiskData U).stubTurn _ live j = (S j).contourStubWord.formPerm :=
  (U j).contour_onStubs _

end Family
end PortGraph.PatchShape.RecordTerm

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementSpherical.lean
section

/-! # The spherical map obtained from a choice of actual replacement terms

The common interpatch wires retain both of their ends. Direct patches and
pruned triangulation trees use their prescribed local numbering. The chosen role
in the occurrence of the old root witnesses connectivity of the replacement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

open Equiv
open StubPairing

variable {J F A : Type} [Field F] [Fintype J] {K w : ℕ} (R : J → PatchRecord K A)
    (conn : ∀ i, (R i).shape.InternallyConnected) (C : StubPairing fun i => (R i).shape.Stub)
    (U : ∀ i, (R i).shape.RecordTerm (conn i) w F)
    (r : vertices R) (hr : (graph R C).ConnectedFrom r)

omit [Fintype J] in
private theorem piece_inhabited (i : J) : Nonempty ((pieces R i).Vertex) :=
  ⟨⟨0,(R i).shape.positive⟩⟩

/-- Every choice of the direct or pruned term in each old record produces
a spherical map with its actual assembled numbering. -/
theorem replacement_spherical (hs : (asMap R C r hr).Spherical) :
    (C.assembleNumbering (fun i => (U i).piece)
      (fun i => (U i).numbering)).rotation.picture.GenusZero := by
  let P := pieces R
  let Q := fun i => (U i).piece
  let num := C.assembleNumbering Q (fun i => (U i).numbering)
  let s : Vertex Q := ⟨r.1,(U r.1).rootRole⟩
  have hocc := C.occurrence_connected (pieces R) hr (piece_inhabited R)
  have hconn : (C.assemble Q).ConnectedFrom s :=
    C.assemble_connected Q ((U r.1).rootRole) hocc (fun i => ⟨(U i).rootRole, (U i).tree.connected⟩)
  let B := PatchShape.RecordTerm.pieceDiskData U
  have ht (x : C.Edge Q × Bool) : C.dartEquiv Q (num.turn x) =
      Equiv.sigmaCongrRight B.turn (C.dartEquiv Q x) := by
    have hlocal : pieceTurn Q (fun i => (U i).numbering) = B.turn :=
      funext (PatchShape.RecordTerm.pieceTurn_eq U)
    exact (C.dartEquiv_assemble_turn Q (fun i => (U i).numbering) x).trans
      (congrArg (fun t : ∀ i, Equiv.Perm (PieceDart Q i) => Equiv.sigmaCongrRight t (C.dartEquiv Q x)) hlocal)
  apply C.spherical_replacement P Q (asMap R C r hr).num num (diskData R conn) B
    (diskData_asMap_turn R conn C r hr) ht r s hr hconn (piece_inhabited R) rfl _ hs
  intro live i
  exact (diskData_stubTurn R conn live i).trans
    (PatchShape.RecordTerm.pieceDiskData_stubTurn U live i).symm

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementRoundSpherical.lean
section

/-! # Sphericity of the concrete forward map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices
variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (M : MapRep N)
    (t : (S.family C.Index).Label M)

local notation "tag" => C.forwardTag S M t
local notation "pair" => C.forwardPairing S M t

section
private local instance (priority := high) : DecidableEq (S.Occ M) := Classical.decEq _

private theorem replacement_genus :
    ((S.pairing M).assembleNumbering (fun i => (C.selected (tag i)).piece)
      (fun i => (C.selected (tag i)).numbering)).rotation.picture.GenusZero := by
  let P := S.partition M
  let U := fun i : S.Occ M => C.selected (tag i)
  have hs := ((P.oldIso M.map (S.label M) (S.name M)).spherical_iff).mpr M.spherical
  exact PatchRecord.replacement_spherical (S.record M) (fun i => (S.record_valid M i).connected)
    (S.pairing M) U (P.root M.map (S.label M) (S.name M)) (P.connected M.map (S.label M) (S.name M)) hs

private theorem rotations_eq :
    Forward.assemblyRotation tag pair C.portOrder =
      ((S.pairing M).assembleNumbering (fun i => (C.selected (tag i)).piece)
        (fun i => (C.selected (tag i)).numbering)).rotation := by
  rfl

private theorem forward_assembly_genus : (Forward.assemblyRotation tag pair C.portOrder).picture.GenusZero := by
  rw [rotations_eq]
  exact replacement_genus C S M t

end

set_option maxHeartbeats 1000000 in
/-- Every actual choice of terms gives a spherical smaller map. -/
theorem forward_spherical : (C.forwardMap S M t).Spherical := by
  have hg := forward_assembly_genus C S M t
  have ha : (Forward.assemblyRotation tag pair C.portOrder).picture.GenusZero := by
    simpa only [HyperbolicObstruction.PictureSwitch.PictureMap.GenusZero,
      HyperbolicObstruction.PictureSwitch.PictureMap.euler,
      HyperbolicObstruction.PictureSwitch.cycles_eq_card_classes, ← Nat.card_eq_fintype_card] using hg
  exact Forward.asMap_spherical tag pair C.portOrder C.degree (C.forwardRoot S M t)
    (C.forward_reach S M t) ha

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementRoundMap.lean
section

/-! # The certified map produced by a round of replacement -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations
variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
    (S : System N K ε) (M : MapRep N) (t : (S.family C.Index).Label M)

variable {a h : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ)))
  (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- Forward replacement as a finite representative of the decorated smaller
map, with every term index encoded in its role. -/
def forwardRep (q : (S.family C.Index).Rep) :
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Rep :=
  (C.rules N ε).acceptedRep code C.coefficient (C.forwardMap S q.1 q.2)
    (C.forward_cap S q.1 q.2 ha hε) (C.forward_spherical S q.1 q.2)
    (C.forwardLabel S q.1 q.2) (C.forward_accepts S q.1 q.2)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementRight.lean
section

/-! # The right inverse on accepted finite map representatives -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue
open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (S : System N K ε)

variable {a h : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ)))
  (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- Reverse-then-forward is the identity on the actual accepted family up to
a rooted, port-numbered, role-preserving isomorphism of finite representatives. -/
theorem right_inverse (q : ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Rep) :
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).IsIso
      (C.forwardRep S ha hε code (C.reverse S code q)) q :=
  let t := C.reverse S code q
  (C.rules N ε).acceptedRep_isIso code C.coefficient (C.forwardMap S t.1 t.2)
    (C.forward_cap S t.1 t.2 ha hε) (C.forward_spherical S t.1 t.2)
    (C.forwardLabel S t.1 t.2) (C.forward_accepts S t.1 t.2) q
    (C.rightMapIso S q.1.map q.2.val q.2.property) (C.rightMapIso_label S q.1.map q.2.val q.2.property)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementRoundRespects.lean
section

/-! # The forward replacement respects decorated map classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices UniformDecorations
variable {F : Type} [Field F] {N K w c a h : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (ha : 0 < a)
    (hε : ε = 1 / (2 * (a : ℝ))) (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- Each rooted, numbered map isomorphism transporting the old term choices
preserves the full set of encoded labels on the resulting smaller maps. -/
theorem forward_respects (x y : (S.family C.Index).Rep) (hxy : (S.family C.Index).IsIso x y) :
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).IsIso
      (C.forwardRep S ha hε code x) (C.forwardRep S ha hε code y) := by
  obtain ⟨f,move⟩ := hxy
  exact C.forward_accepted_iso S x.2 y.2 f move code _ _ _ _

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementLeft.lean
section

/-! # The old-map composite for the uniform replacement catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (S : System N K ε) (M : MapRep N) (choice : (S.family C.Index).Label M)

set_option maxHeartbeats 1800000 in
/-- Before relabelling, re-expanding the chosen trees restores the original
map with precisely its original term indices. -/
theorem decode_forward :
    let m := C.forwardMap S M choice
    let z := C.forwardLabel S M choice
    let d := C.decode S m z (C.forward_accepts S M choice)
    (S.family C.Index).IsIso (d.decorated C.Index (fun i => i.1.2)) ⟨M,choice⟩ := by
  let m := C.forwardMap S M choice
  let ok := C.forward_accepts S M choice
  have numbers : actualSlots m = Forward.numbering (C.forwardTag S M choice)
      (C.forwardPairing S M choice) (C.rules N ε).slot := by
    rw [C.rules_slot]
    exact Forward.actualSlots_asMap ..
  exact S.forward_left_roundTrip_of_slots C.Index choice C.templates (fun _ => Equiv.refl _)
    (C.rules N ε).slot (C.forward_orient S M choice) (C.rules N ε).oldEdge (C.forward_oldEdge S M choice)
    (actualSlots m) numbers ok.2.2.choose ok.2.2.choose_spec (C.decode S m _ ok)

set_option maxHeartbeats 1800000 in
/-- The composite of the concrete forward and reverse maps is the identity
on the old decorated classes. -/
theorem reverse_forward {a h : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ)))
    (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h) (q : (S.family C.Index).Rep) :
    (S.family C.Index).IsIso (C.reverse S code (C.forwardRep S ha hε code q)) q := by
  exact DecoratedMaps.Family.IsIso.trans _ (C.reverse_acceptedRep S code
    (C.forward_cap S q.1 q.2 ha hε) (C.forward_spherical S q.1 q.2) (C.forward_accepts S q.1 q.2))
    (C.decode_forward S q.1 q.2)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI

end

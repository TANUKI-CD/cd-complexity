-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementList
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementOldRoot
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementAcceptedRep
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentNamedNetwork
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedCellCircuit
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementEncoder
import OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap
import OAI.LinearAlgebra.SpectralBooks.IndependentSetPadding

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementCatalogue.lean
section

/-! # Shared template catalogue, root flags and table entries of one round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph

open UniformDecorations ReplacementTemplate

/-- Lists of numbered replacement terms attached to connected, bounded record shapes.
The indexing retains every summand even when its entries coincide with another one. -/
structure ShapeCatalogue (F : Type) [Field F] (K w c : ℕ) where
  length (R : PatchShape K) (hc : R.InternallyConnected) : ℕ
  term (R : PatchShape K) (hc : R.InternallyConnected) :
    Fin (length R hc) → R.RecordTerm hc w F
  length_le (R : PatchShape K) (hc : R.InternallyConnected) : length R hc ≤ 2^(w+c)
  sum_value (R : PatchShape K) (hc : R.InternallyConnected) (x : R.Stub → Bits w) :
    R.oldValue (PatchShape.RecordTerm.worldTable F w) x = ∑ i, (term R hc i).value x

namespace ShapeCatalogue

/-- The constant in the list-length bound is uniform over the old width and record. -/
theorem nonempty_of_noPlane {F : Type} [Field F]
    (h : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    {K : ℕ} (hK : 0 < K) :
    ∃ c : ℕ, ∀ w, Nonempty (ShapeCatalogue F K w c) := by
  obtain ⟨c,run⟩ := PatchShape.recordCatalogue h K hK
  refine ⟨c,fun w => ?_⟩
  choose L u bound value using fun R hconn => run R hconn w
  exact ⟨⟨L,u,bound,value⟩⟩

open ReplacementChoices
variable {F : Type} [Field F] {K w c N : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)

abbrev Index (r : Checked N K ε) := Fin (C.length r.val.shape r.property.connected)
abbrev Tag (N : ℕ) (ε : ℝ) := (r : Checked N K ε) × C.Index r

abbrev selected (j : C.Tag N ε) := C.term j.1.val.shape j.1.property.connected j.2
abbrev templates (j : C.Tag N ε) := (C.selected j).template

def roleSlot (a : RoleLabel (C.templates (N:=N) (ε:=ε))) :=
  (localPortEquiv C.templates a).toEmbedding.trans ((C.selected a.1).slot a.2)

/-- Only the copy of a template's root role can carry the old patch's root flag. -/
def marked (a : RoleLabel (C.templates (N:=N) (ε:=ε))) : Prop :=
  a.2 = (C.templates a.1).root ∧ ∃ v, (a.1.1.val.shape.typeAt v).root = true

/-- The old record predicates have already been checked in the dependent tag type.
External pairs test the original numbered stubs and their complete certificates. -/
def rules (N : ℕ) (ε : ℝ) : LocalRules (I:=ℕ) (C.templates (N:=N) (ε:=ε)) where
  slot := C.roleSlot
  patchId j := j.1.patchId
  oldEdge := PatchRecord.stubTest (fun j : C.Tag N ε => j.1.val) (MapLabels.tests N K ε)
  recordOK _ := True
  marked := C.marked

/-- Read the named ternary or direct table on the ports of one catalogue role. -/
def coefficient (a : RoleLabel (C.templates (N:=N) (ε:=ε))) (x : RolePort C.templates a → Bits (8*w)) :
    MvPolynomial (Address w) F :=
  let e := (localPortEquiv C.templates a).symm
  (C.selected a.1).localTable a.2 (fun p => x (e (.inl p))) (fun s => x (e (.inr s)))

theorem coefficient_hasFormula (a : RoleLabel (C.templates (N:=N) (ε:=ε))) (x) :
    PlanarPatch.HasFormula (2^(PatchShape.entryExponent K*(w+1))) (C.coefficient a x) :=
  (C.selected a.1).localTable_hasFormula ..

/-- For the whole common alphabet, summing over the selected numbered terms
gives the old record's tensor extended by zero outside its original stub width. -/
theorem sum_openValue (r : Checked N K ε) (x : r.val.shape.Stub → Bits (8*w)) :
    padStubs (r.val.shape.oldValue (PatchShape.RecordTerm.worldTable F w)) x =
      ∑ i : C.Index r, let t := C.selected ⟨r,i⟩
        t.piece.graph.openValue t.piece.attach t.localTable x := by
  simp only [PatchShape.RecordTerm.openValue_all]
  unfold padStubs
  split
  · exact C.sum_value _ _ _
  · simp

end ShapeCatalogue
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementOldWeight.lean
section

/-! # Factoring the old contraction into its canonical record tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.PatchRecord.Partition

open UniformDecorations
variable {V E A J B : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype J] {K : ℕ}
variable (P : Partition V J K) (M : RootedMap V E) (z : V → A) (name : V ↪ ℕ)
variable {w : ℕ} (U : Tables B w)

private theorem dart_eq {n : ℕ} {θ : Fin n → MapType} {d t : PatchDart θ}
    (h : d.1 = t.1) (k : d.2.val = t.2.val) : d = t := by
  rcases d with ⟨v,b⟩
  rcases t with ⟨u,c⟩
  obtain rfl : v = u := h
  exact congrArg (Sigma.mk v) (Fin.ext k)

omit [Fintype J] in
private theorem internal_read (j : J) (i : (P.record M z name j).shape.Vertex)
    (d : (P.record M z name j).toPiece.graph.Port i) :
    let R := (P.record M z name j).shape
    R.read (.inl d.val) = ⟨i,R.slotEquiv i (.inl d)⟩ := by
  let R := (P.record M z name j).shape
  have hi : (R.read (.inl d.val)).1 = i := (R.read_internal_owner _ _).trans d.property
  exact dart_eq hi (R.slotEquiv_internal_val d).symm

omit [Fintype J] in
private theorem stub_read (j : J) (i : (P.record M z name j).shape.Vertex)
    (d : {t // (P.record M z name j).toPiece.attach t = i}) :
    let R := (P.record M z name j).shape
    d.val.val = ⟨i,R.slotEquiv i (.inr d)⟩ := by
  let R := (P.record M z name j).shape
  exact dart_eq d.property (R.slotEquiv_stub_val d).symm

omit [Fintype J] in
/-- On an actual edge assignment the old shared table reads the same word at
each slot as its copy in the canonical record. -/
theorem entry_oldTable (a : E → Bits w) (j : J) (i : (P.record M z name j).shape.Vertex) :
    (view M).localize U (P.vertexAt name j i) (M.graph.atVertex a _) =
      (P.record M z name j).shape.oldTable U i
        ((P.record M z name j).toPiece.graph.atVertex (fun e => a (P.wireEquiv M z name j e).val) i)
        (fun t => a ((P.cutDarts M z name ⟨j,t.val⟩).1.val)) := by
  let R := (P.record M z name j).shape
  apply congrArg (U (M.typeAt (P.vertexAt name j i)))
  funext k
  obtain ⟨(p | s),rfl⟩ := (R.slotEquiv i).surjective k
  · let f (t : R.Dart) := a (actual M (P.vertexAt name j) t).1
    change f ⟨i,R.slotEquiv i (.inl p)⟩ =
      Sum.elim _ _ ((R.slotEquiv i).symm (R.slotEquiv i (.inl p)))
    rw [Equiv.symm_apply_apply]
    have hp := congrArg (fun d : E × Bool => a d.1) (wire_darts M (P.vertexAt name j) z (Finset.card_pos.mpr (P.nonempty j)) (P.bounded j) p.val.1 p.val.2)
    exact (congrArg f (P.internal_read M z name j i p).symm).trans hp
  · let f (t : R.Dart) := a (actual M (P.vertexAt name j) t).1
    change f ⟨i,R.slotEquiv i (.inr s)⟩ =
      Sum.elim _ _ ((R.slotEquiv i).symm (R.slotEquiv i (.inr s)))
    rw [Equiv.symm_apply_apply]
    exact congrArg f (P.stub_read M z name j i s).symm

/-- Split a global assignment into one exterior choice per paired wire and
one separate assignment of internal wires per record. -/
def splitState :
    (E → Bits w) ≃ ((M.graph.CrossEdge P.part → Bits w) ×
      ((j : J) → (P.record M z name j).shape.toPiece.Edge → Bits w)) :=
  (((P.oldEdge M z name).symm.arrowCongr (Equiv.refl _)).trans
    (Equiv.sumPiEquivProdPi (fun _ => Bits w))).trans
      ((Equiv.refl _).prodCongr (Equiv.piCurry (fun _ _ => Bits w)))

set_option maxHeartbeats 500000 in
/-- The old map contraction is the state sum of the original record
coefficients contracted along the actual paired stubs. -/
theorem eval_eq_sum_records [CommSemiring B] :
    eval M U = ∑ x : M.graph.CrossEdge P.part → Bits w,
      ∏ j, (P.record M z name j).shape.oldValue U
        (fun s => x ((P.cutDarts M z name ⟨j,s⟩).1)) := by
  unfold eval contraction PatchShape.oldValue openValue
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  let left (a : E → Bits w) := ∏ v, (view M).localize U v (M.graph.atVertex a v)
  let right (x : (M.graph.CrossEdge P.part → Bits w) ×
        ((i : J) → (P.record M z name i).shape.toPiece.Edge → Bits w)) :=
    ∏ i, ∏ v, (P.record M z name i).shape.oldTable U v
      ((P.record M z name i).toPiece.graph.atVertex (x.2 i) v)
      (fun t => x.1 ((P.cutDarts M z name ⟨i,t.val⟩).1))
  change (∑ a : E → Bits w, left a) = ∑ x, right x
  refine @Fintype.sum_equiv _ _ B ?_ ?_ inferInstance (P.splitState (w := w) M z name) left right ?_
  intro a
  let term (v : vertices (P.record M z name)) :=
    (P.record M z name v.1).shape.oldTable U v.2
      ((P.record M z name v.1).toPiece.graph.atVertex (fun e => a (P.wireEquiv M z name v.1 e).val) v.2)
      (fun t => a ((P.cutDarts M z name ⟨v.1,t.val⟩).1.val))
  refine Eq.trans ?_ (Fintype.prod_sigma term)
  refine Fintype.prod_equiv (P.oldVertex M z name).symm _ term ?_
  intro v
  obtain ⟨⟨j,i⟩,rfl⟩ := (P.oldVertex M z name).surjective v
  rw [Equiv.symm_apply_apply]
  exact P.entry_oldTable M z name U a j i

end PortGraph.PatchRecord.Partition

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementChoiceWeights.lean
section

/-! # Summing the actual term indices chosen on each old map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

open scoped BigOperators Classical
open UniformDecorations PatchRecord

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (M : MapRep N)

variable {w : ℕ} {B : Type} [CommSemiring B]
    (Term : Checked N K ε → Type) (val : (R : Checked N K ε) → Term R → (R.val.shape.Stub → Bits w) → B)

variable [∀ R, Fintype (Term R)] (U : Tables B w)
    (localSum : ∀ (R : Checked N K ε) x, R.val.shape.oldValue U x = ∑ t, val R t x)

private theorem univ_congr {X : Type*} (i j : Fintype X) : @Finset.univ X i = @Finset.univ X j :=
  congrArg (fun k => @Finset.univ X k) (Subsingleton.elim i j)

include localSum in
/-- Multilinearity expands the entire old map into its actual choices of
one term on each canonical patch. -/
theorem eval_eq_sum_choices :
    eval M.map U = ∑ t : (C.family Term).Label M, C.choiceValue M Term val t := by
  let atStub (x : (C.pairing M).Wire → Bits w) (j : C.Occ M) (s : (C.record M j).shape.Stub) :=
    x (((C.pairing M).ends.symm ⟨j,s⟩).1)
  have factor : eval M.map U = ∑ x : (C.pairing M).Wire → Bits w,
      ∏ j, (C.record M j).shape.oldValue U (atStub x j) := by
    refine ((C.partition M).eval_eq_sum_records M.map (C.label M) (C.name M) U).trans ?_
    apply Finset.sum_congr (univ_congr _ _)
    intro x _
    rfl
  rw [factor]
  unfold choiceValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  refine Eq.trans ?_ (Fintype.prod_sum (fun j t => val (C.checked M j) t (atStub x j)))
  exact Finset.prod_congr rfl (fun j _ => localSum (C.checked M j) _)

include localSum in
/-- The old map-sum is indexed by a rooted isomorphism class and one actual
catalogue index on each of its certified occurrences. -/
theorem Z_eq_sum_choices :
    Z N w U = ∑ q : (C.family Term).Choices, C.choiceValue q.1.out Term val q.2 := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [classEval_out]
  exact C.eval_eq_sum_choices m.out Term val U localSum

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementChoiceTag.lean
section

/-! # Forward occurrence tags and their boundary pairing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph

namespace ReplacementChoices.System

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (Term : Checked N K ε → Type)
  {H : MapRep N} (t : (C.family Term).Label H)

/-- A concrete forward tag is the checked record and its chosen term index.
The identifier in every full old label distinguishes occurrences. -/
def choiceTag : C.Occ H ↪ Σ R, Term R where
  toFun j := ⟨C.checked H j,t j⟩
  inj' := by
    intro i j h
    apply Subtype.ext
    exact ((C.record_patch H i _).symm.trans (congrArg (fun a : Σ Q, Term Q => a.1.patchId) h)).trans
      (C.record_patch H j _)

variable (T : (Σ R, Term R) → ReplacementTemplate.{0,0,0})
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub)

/-- The concrete old pairing on the template stubs. Only the per-template
stub equivalence is applied; the wire set and its direction remain literal. -/
def choicePairing : StubPairing (fun j => (T (C.choiceTag Term t j)).Stub) :=
  (C.pairing H).renameStubs (fun j => (stub (C.choiceTag Term t j)).symm)

end ReplacementChoices.System

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementDecodedChoices.lean
section

/-! # Recovering the chosen old terms from the smaller map

The local root, port, and edge checks on the decorated replacement recover
a passing old map. Its occurrence coordinates assign each advertised term
to the corresponding canonical patch of the old representative.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

open ReplacementChoices MapLabels

universe u

variable {N K : ℕ} {ε : ℝ} (C : System N K ε)
  {I : Type} (R : I → Checked N K ε) [Fintype I]
  (P : StubPairing (fun i => (R i).val.shape.Stub))

local notation "records" => (Subtype.val ∘ R)

/-- Data recovered on the old expansion, in the original occurrence coordinates. -/
structure DecodedChoices where
  root : PatchRecord.vertices records
  connected : (PatchRecord.graph records P).ConnectedFrom root
  types : ∀ v, (PatchRecord.asMap records P root connected).typeAt v = (R v.1).val.shape.typeAt v.2
  pass : (tests N K ε).Pass (PatchRecord.asMap records P root connected) (PatchRecord.labels records)
  recovered :
    let M := PatchRecord.asMap records P root connected
    let hm := C.member M _ pass
    C.Recovered R (M.toRep hm.1 hm.2) (M.toRepIso hm.1 hm.2).vertex

namespace DecodedChoices

variable {C R P} (d : DecodedChoices C R P)

/-- The finite representative of the decoded old map. -/
def toRep : MapRep N :=
  let M := PatchRecord.asMap records P d.root d.connected
  let hm := C.member M _ d.pass
  M.toRep hm.1 hm.2

/-- The old representative with the particular term chosen in each smaller tree. -/
def decorated (Term : Checked N K ε → Type u) (t : ∀ i, Term (R i)) : (C.family Term).Rep :=
  ⟨d.toRep, d.recovered.choices Term t⟩

/-- Reading a term on the representative recovers its advertised catalogue entry. -/
theorem decorated_sigma (Term : Checked N K ε → Type u) (t : ∀ i, Term (R i)) (i : I) :
    (⟨C.checked d.toRep (d.recovered.occ i), (d.decorated Term t).2 (d.recovered.occ i)⟩ :
      Σ Q, Term Q) = ⟨R i,t i⟩ :=
  d.recovered.choices_sigma Term t i

end DecodedChoices

section Decoder

variable {V E J : Type} {T : J → ReplacementTemplate.{0,0,0}} {H : PortGraph V E}
  {num : H.FourPortNumbering} {slot : Numbering T} {z : V → Σ j, (T j).Role}
  (tagRecord : J → Checked N K ε) {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (hv : ∀ v, VertexTest T num slot z v)
  (he : ∀ e, PairTest (fun j => (tagRecord j).patchId) oldEdge (readEnd hv e false) (readEnd hv e true))
  [Fintype E] [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] [Fintype (Copies (T := T) z)]
  (chosen : ∀ j, (T j).Role) (r : V)
  (rootCheck : ∀ v, recordMark (fun j => (tagRecord j).val) chosen (z v) ↔ v = r)
  (stub : ∀ j, (T j).Stub ≃ (tagRecord j).val.shape.Stub)
  (directed : ∀ j s, (stub j s).val.side = (T j).direction s)
  (oldCheck : ∀ a b, oldEdge a b → PatchRecord.stubTest (fun j => (tagRecord j).val) (tests N K ε)
    (recordedStub _ stub a) (recordedStub _ stub b))

include rootCheck directed oldCheck in
/-- The accepted smaller map determines an old map and the correspondence
between its canonical records and the advertised records on decoded tree copies. -/
def decodedChoices (conn : H.ConnectedFrom r) :
    DecodedChoices C (fun c : Copies (T := T) z => tagRecord c.1)
      (recordPairing hv he (fun j => (tagRecord j).val) stub) := by
  apply Classical.choice
  let Q := fun c : Copies (T := T) z => tagRecord c.1
  let P := recordPairing hv he (fun j => (tagRecord j).val) stub
  obtain ⟨old,hconn,pass,types⟩ := exists_passing_old_map hv he (fun j => (tagRecord j).val)
    chosen r rootCheck stub conn (tests N K ε) (fun c => (tagRecord c.1).property) directed oldCheck
  have orient (e : P.Wire) (b : Bool) : (P.ends (e,b)).2.val.side = b :=
    (directed _ _).trans (stub_direction hv he e b)
  have boundary (e : P.Wire) : (Q (P.ends (e,false)).1).patchId ≠ (Q (P.ends (e,true)).1).patchId :=
    (stub_tests hv he e).1
  exact ⟨⟨old,hconn,types,pass,C.recoverToRep Q P old hconn orient types pass boundary⟩⟩

end Decoder

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementPairRecovery.lean
section

/-! # Re-extraction preserves the exterior wire pairing

For an expansion indexed by its decoded occurrences, each cut end remains
the same sorted old slot, and re-extraction keeps the same two ends of every
exterior wire. This verifies equality of the pairing used by a second forward
replacement, after transporting stubs along the literal record equalities.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchRecord

variable {A J : Type} {K : ℕ} (R : J → PatchRecord K A) [Fintype J]
  (C : StubPairing (fun j => (R j).shape.Stub))

/-- Every expanded occurrence is exactly one recovered old block. -/
def occurrencePartition : Partition (vertices R) J K where
  part := Sigma.fst
  block := occurrence R
  mem_block := mem_occurrence R
  nonempty := occurrence_nonempty R
  bounded := occurrence_small R

variable (r : vertices R) (hc : (graph R C).ConnectedFrom r) (name : vertices R ↪ ℕ)

/-- Renaming a stub by a literal equality of canonical records. -/
def castStub {U T : PatchRecord K A} (h : U = T) : U.shape.Stub ≃ T.shape.Stub :=
  Equiv.cast (congrArg (fun X : PatchRecord K A => X.shape.Stub) h)

private theorem castStub_label {U T : PatchRecord K A} (h : U = T) (s : U.shape.Stub) :
    T.label (castStub h s).val.1 = U.label s.val.1 := by subst T; rfl

private theorem castStub_slot {U T : PatchRecord K A} (h : U = T) (s : U.shape.Stub) :
    (castStub h s).val.2.val = s.val.2.val := by subst T; rfl

variable (saved : ∀ j, R j = (occurrencePartition R).record (asMap R C r hc) (labels R) name j) (readName : A → ℕ) (names : ∀ v, readName (labels R v) = name v)

include saved names in
theorem cast_stub_dart (j : J) (s : (R j).shape.Stub) :
    (occurrencePartition R).oldDart (asMap R C r hc) (labels R) name j (castStub (saved j) s).val = ambient R C j s.val := by
  let u := castStub (saved j) s
  let v := (occurrencePartition R).vertexAt name j u.val.1
  have hl : labels R v = (R j).label s.val.1 := castStub_label (saved j) s
  have ho : v = ⟨j,s.val.1⟩ := name.injective ((names v).symm.trans
    ((congrArg readName hl).trans (names ⟨j,s.val.1⟩)))
  apply dart_ext (asMap R C r hc)
  · exact (actual_owner (asMap R C r hc) ((occurrencePartition R).vertexAt name j) u.val).trans (ho.trans (ambient_owner R C j s.val).symm)
  · have hs : (asMap R C r hc).portNumber (ambient R C j s.val).1 (ambient R C j s.val).2 = s.val.2.val :=
      (asMap_portNumber R C r hc _ _).trans (congrArg (fun q => q.2.val)
        ((namedDarts R C).apply_symm_apply ⟨⟨j,s.val.1⟩,s.val.2⟩))
    exact (actual_slot (asMap R C r hc) ((occurrencePartition R).vertexAt name j) u.val).trans ((castStub_slot (saved j) s).trans hs.symm)

include saved names in
/-- Both oriented endpoints of a surviving cut edge remain its original
occurrence and old stub, without changing the list position carried separately
by that occurrence. -/
theorem pairing_recovered (e : C.Wire) (b : Bool) :
    (Equiv.sigmaCongrRight (fun j => castStub (saved j))) (C.ends (e,b)) =
      ((occurrencePartition R).pairing (asMap R C r hc) (labels R) name).ends (C.exteriorEquiv (pieces R) e,b) := by
  apply ((occurrencePartition R).cutDarts (asMap R C r hc) (labels R) name).eq_symm_apply.mpr
  let a := C.ends (e,b)
  let u := castStub (saved a.1) a.2
  have hd := cast_stub_dart R C r hc name saved readName names a.1 a.2
  have hs := ambient_stub R C a.1 a.2
  change ambient R C a.1 a.2.val = (Sum.inl (C.ends.symm a).1,(C.ends.symm a).2) at hs
  rw [show C.ends.symm a = (e,b) from C.ends.symm_apply_apply _] at hs
  have h := ((occurrencePartition R).cutDarts_read (asMap R C r hc) (labels R) name a.1 u).trans (hd.trans hs)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun q : C.Edge (pieces R) × Bool => q.2) h)

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementPairIso.lean
section

/-! # Transport of the canonical cut pairing to another map presentation -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchRecord.Partition

variable {A V E W D J L : Type} {K : ℕ}
  [Fintype V] [Fintype E] [DecidableEq V] [Fintype W] [Fintype D] [DecidableEq W]
  (P : Partition V J K) (Q : Partition W L K) (M : RootedMap V E) (H : RootedMap W D)
  (f : M.Iso H) (occ : J ≃ L) (parts : ∀ v, Q.part (f.vertex v) = occ (P.part v))

/-- Changing presentation preserves cut wires, even if several cut wires
join the same two occurrences. -/
def cutEquiv : M.graph.CrossEdge P.part ≃ H.graph.CrossEdge Q.part :=
  f.edge.subtypeEquiv (by
    intro e
    change (P.part (M.graph.vertex e false) ≠ P.part (M.graph.vertex e true)) ↔
      Q.part (H.graph.vertex (f.edge e) false) ≠ Q.part (H.graph.vertex (f.edge e) true)
    rw [← f.incidence, ← f.incidence, parts, parts, occ.injective.ne_iff])

variable (z : V → A) (z' : W → A) (name : V ↪ ℕ) (name' : W ↪ ℕ)
  (readName : A → ℕ) (hn : ∀ w, readName (z' w) = name' w) (hl : ∀ v, z' (f.vertex v) = z v)
  (saved : ∀ j, P.record M z name j = Q.record H z' name' (occ j))

private theorem castStub_properties {R S : PatchRecord K A} (eq : R = S) (s : R.shape.Stub) :
    S.label (castStub eq s).val.1 = R.label s.val.1 ∧
      (castStub eq s).val.2.val = s.val.2.val := by subst S; exact ⟨rfl,rfl⟩

include saved hn hl in
theorem oldDart_iso (j : J) (s : (P.record M z name j).shape.Stub) :
    Q.oldDart H z' name' (occ j) (castStub (saved j) s).val =
      (f.edge.prodCongr (Equiv.refl Bool)) (P.oldDart M z name j s.val) := by
  let u := castStub (saved j) s
  let v := P.vertexAt name j s.val.1
  let w := Q.vertexAt name' (occ j) u.val.1
  have h := castStub_properties (saved j) s
  have hlabel : z' w = z v := h.1
  have hsite : w = f.vertex v := name'.injective (((hn w).symm.trans
    (congrArg readName (hlabel.trans (hl v).symm))).trans (hn _))
  let p := P.oldDart M z name j s.val
  apply dart_ext H
  · exact (actual_owner H _ u.val).trans (hsite.trans ((congrArg f.vertex
      (actual_owner M _ s.val).symm).trans (f.incidence p.1 p.2)))
  · exact (actual_slot H _ u.val).trans (h.2.trans ((actual_slot M _ s.val).symm.trans (f.number p.1 p.2)))

include saved hn hl in
/-- The extracted, directed pairing is natural for a change of numbered map
presentation, retaining the vertex-stub names determined by full labels. -/
theorem pairing_iso (e : (P.pairing M z name).Wire) (b : Bool) :
    Equiv.sigmaCongr occ (fun j => castStub (saved j)) ((P.pairing M z name).ends (e,b)) =
      (Q.pairing H z' name').ends (cutEquiv P Q M H f occ parts e,b) := by
  apply (Q.cutDarts H z' name').eq_symm_apply.mpr
  let a := (P.pairing M z name).ends (e,b)
  let u := castStub (saved a.1) a.2
  have hd := oldDart_iso P Q M H f occ z z' name name' readName hn hl saved a.1 a.2
  have he := P.stubDart M z name (e,b)
  have h := (Q.cutDarts_read H z' name' (occ a.1) u).trans (hd.trans
    (congrArg (f.edge.prodCongr (Equiv.refl Bool)) he))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun q : D × Bool => q.2) h)

end PortGraph.PatchRecord.Partition

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementRecoveredPairing.lean
section

/-! # Exterior wires of the recovered certified map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementChoices.System.Recovered

open PatchRecord
variable {N K : ℕ} {ε : ℝ} {J : Type} [Fintype J] {C : System N K ε}
  {R : J → Checked N K ε} (P : StubPairing (fun j => (R j).val.shape.Stub))
  (r : vertices (fun j => (R j).val)) (hc : (graph (fun j => (R j).val) P).ConnectedFrom r)
  {H : MapRep N} (f : (asMap (fun j => (R j).val) P r hc).Iso H.map)
  (d : C.Recovered R H f.vertex)

/-- The partition of the target presentation as used in the cut pairing. -/
private abbrev partition (C : System N K ε) (H : MapRep N) :
    Partition (Fin H.vertexCount.val) (C.Occ H) K :=
  ⟨C.part H,C.block H,C.mem_block H,C.nonempty H,C.bounded H⟩

/-- The expansion's outside wires become exactly the cut wires in the finite
old representative, in the same orientation. -/
def exterior : P.Wire ≃ H.map.graph.CrossEdge (C.part H) :=
  (P.exteriorEquiv (pieces (fun j => (R j).val))).trans
    (Partition.cutEquiv (occurrencePartition (fun j => (R j).val)) (partition C H)
      _ _ f d.occ d.part)

private theorem castFields {A : Type} {R S : PatchRecord K A} (eq : R = S) (s : R.shape.Stub) :
    S.label (castStub eq s).val.1 = R.label s.val.1 ∧
    (castStub eq s).val.2.val = s.val.2.val := by subst S; exact ⟨rfl,rfl⟩

include f d in
/-- Read the transported saved stub on the global dart set of the old
representative. Its incident vertex name and local number agree with the
original assembled dart. -/
theorem stub_dart (j : J) (s : (R j).val.shape.Stub) :
    (partition C H).oldDart H.map (C.label H) (C.name H) (d.occ j)
        (castStub (congrArg Subtype.val (d.checked j).symm) s).val =
      (f.edge.prodCongr (Equiv.refl Bool)) (ambient (fun j => (R j).val) P j s.val) := by
  let u := castStub (congrArg Subtype.val (d.checked j).symm) s
  let v := (partition C H).vertexAt (C.name H) (d.occ j) u.val.1
  let q := ambient (fun j => (R j).val) P j s.val
  have h := castFields (congrArg Subtype.val (d.checked j).symm) s
  have hz : C.label H v = (R j).val.label s.val.1 := h.1
  have ho : v = f.vertex ⟨j,s.val.1⟩ := (C.name H).injective
    ((congrArg MapLabels.vertexName hz).trans (d.name ⟨j,s.val.1⟩))
  apply dart_ext H.map
  · exact (actual_owner H.map _ u.val).trans (ho.trans ((congrArg f.vertex
      (ambient_owner (fun j => (R j).val) P j s.val).symm).trans (f.incidence q.1 q.2)))
  · have hs : (asMap (fun j => (R j).val) P r hc).portNumber q.1 q.2 = s.val.2.val :=
      (asMap_portNumber (fun j => (R j).val) P r hc _ _).trans (congrArg (fun w => w.2.val)
        ((namedDarts (fun j => (R j).val) P).apply_symm_apply ⟨⟨j,s.val.1⟩,s.val.2⟩))
    exact (actual_slot H.map _ u.val).trans (h.2.trans (hs.symm.trans (f.number q.1 q.2)))

/-- The actual compiler pairing of the recovered certified representative,
at both ends of each cut wire. -/
theorem pairing (e : P.Wire) (b : Bool) :
    Equiv.sigmaCongr d.occ (fun j => castStub (congrArg Subtype.val (d.checked j).symm))
        (P.ends (e,b)) =
      ((partition C H).pairing H.map (C.label H) (C.name H)).ends (exterior P r hc f d e,b) := by
  apply ((partition C H).cutDarts H.map (C.label H) (C.name H)).eq_symm_apply.mpr
  let a := P.ends (e,b)
  let u := castStub (congrArg Subtype.val (d.checked a.1).symm) a.2
  have hd := stub_dart P r hc f d a.1 a.2
  have hs := ambient_stub (fun j => (R j).val) P a.1 a.2
  change ambient (fun j => (R j).val) P a.1 a.2.val = (Sum.inl (P.ends.symm a).1,(P.ends.symm a).2) at hs
  rw [show P.ends.symm a = (e,b) from P.ends.symm_apply_apply _] at hs
  have h := ((partition C H).cutDarts_read H.map (C.label H) (C.name H) (d.occ a.1) u).trans
    (hd.trans (congrArg (f.edge.prodCongr (Equiv.refl Bool)) hs))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun q : Fin H.edgeCount.val × Bool => q.2) h)

end PortGraph.ReplacementChoices.System.Recovered

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementChosenPairing.lean
section

/-! # The recovered list positions and their forward boundary pairing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph

namespace ReplacementTemplate.DecodedChoices

open ReplacementChoices
variable {N K : ℕ} {ε : ℝ} {C : System N K ε} (Term : Checked N K ε → Type)
section Expanded
variable {O : Type} [Fintype O] {R : O → Checked N K ε}
  {P : StubPairing (fun j => (R j).val.shape.Stub)} (d : DecodedChoices C R P)

private abbrev originalIso :=
  let M := PatchRecord.asMap (Subtype.val ∘ R) P d.root d.connected
  let hm := C.member M _ d.pass
  M.toRepIso hm.1 hm.2

def cutWires : P.Wire ≃ (C.pairing d.toRep).Wire :=
  d.recovered.exterior P d.root d.connected d.originalIso

theorem cutEnds (e : P.Wire) (b : Bool) :
    Equiv.sigmaCongr d.recovered.occ (fun j => PatchRecord.castStub (congrArg Subtype.val (d.recovered.checked j).symm))
        (P.ends (e,b)) = (C.pairing d.toRep).ends (d.cutWires e,b) :=
  d.recovered.pairing P d.root d.connected d.originalIso e b

end Expanded

abbrev TermTag := Σ Q, Term Q
variable {T : TermTag Term → ReplacementTemplate.{0,0,0}}
  {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] {H : RootedMap V E}
  {slot : Numbering T} {z : V → RoleLabel T} {patchId : TermTag Term → I}
  {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (hv : ∀ v, VertexTest T (actualSlots H) slot z v)
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))
  [Fintype (Copies (T := T) z)]
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub)

private abbrev checkedRecords (c : Copies (T := T) z) := c.1.1
private abbrev rawRecord (a : TermTag Term) := a.1.val
private abbrev oldPair := recordPairing hv he (rawRecord Term) stub

variable (d : DecodedChoices C (checkedRecords (T := T) (z := z)) (oldPair Term hv he stub))

/-- The term decoration recovered at the representative. -/
abbrev savedChoice := (d.decorated Term (fun c => c.1.2)).2

/-- The complete checked record and actual term index at each recovered
occurrence equal the smaller graph's original tag. -/
theorem savedTag (c : Copies (T := T) z) :
    c.1 = (C.choiceTag Term (savedChoice Term hv he stub d)) (d.recovered.occ c) :=
  (d.decorated_sigma Term (fun i => i.1.2) c).symm

/-- Re-index surviving cuts by the actual old representative's wires. -/
def savedExterior : OutsideEdge hv ≃
    (C.choicePairing Term (savedChoice Term hv he stub d) T stub).Wire :=
  d.cutWires

private theorem cast_end {a b : TermTag Term} (h : a = b) (hR : a.1.val = b.1.val)
    (s : (T a).Stub) :
    atTag (fun j => (T j).Stub) h s = (stub b).symm (PatchRecord.castStub hR (stub a s)) := by
  subst b
  exact ((stub a).symm_apply_apply s).symm

/-- The concrete forward pairing on the re-extracted old representative
satisfies the boundary agreement needed for the smaller-map round trip. -/
theorem savedPaired : Paired hv he (C.choiceTag Term (savedChoice Term hv he stub d))
    (C.choicePairing Term (savedChoice Term hv he stub d) T stub) d.recovered.occ
    (savedTag Term hv he stub d) (savedExterior Term hv he stub d) := by
  intro e b
  let a := endsEquiv hv he (e,b)
  let tag := C.choiceTag Term (savedChoice Term hv he stub d)
  let convertEnds := Equiv.sigmaCongrRight (fun j => (stub (tag j)).symm)
  have h := d.cutEnds e b
  refine Eq.trans ?_ (congrArg convertEnds h)
  change (⟨d.recovered.occ a.1,_⟩ : Σ i, (T (tag i)).Stub) = ⟨d.recovered.occ a.1,_⟩
  exact congrArg (Sigma.mk _) (cast_end Term stub (savedTag Term hv he stub d a.1) _ a.2)

end ReplacementTemplate.DecodedChoices
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementChoicePairingIso.lean
section

/-! # Naturality of the cut pairing of checked old records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

open PatchRecord ReplacementTemplate

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {M H : MapRep N} (f : M.map.Iso H.map)

/-- The original map isomorphism restricts to a bijection of the cut wires. -/
def crossEdgeEquiv : (C.pairing M).Wire ≃ (C.pairing H).Wire :=
  Partition.cutEquiv (C.partition M) (C.partition H) M.map H.map f (C.occEquiv f)
    (fun v => (C.part_iso f v).symm)

/-- Both ends of each cut edge are the same numbered stubs of the same
checked records after the change of presentation. -/
theorem pairing_iso (e : (C.pairing M).Wire) (b : Bool) :
    Equiv.sigmaCongr (C.occEquiv f)
      (fun j => atTag (fun r : Checked N K ε => r.val.shape.Stub) (C.checked_iso f j))
      ((C.pairing M).ends (e,b)) = (C.pairing H).ends (C.crossEdgeEquiv f e,b) :=
  Partition.pairing_iso (C.partition M) (C.partition H) M.map H.map f (C.occEquiv f)
    (fun v => (C.part_iso f v).symm) (C.label M) (C.label H) (C.name M) (C.name H)
    MapLabels.vertexName (fun _ => rfl) (fun v => (C.label_iso f v).symm) (C.record_iso f) e b

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementOldIso.lean
section

/-! # Reindexing an assembly of old records

An occurrence bijection carrying the saved records and paired boundary stubs
induces an isomorphism of the expanded numbered maps. The local vertex
coordinates, labels, and numbered ports are preserved.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {A J L : Type} {K : ℕ}

def castVertex {U V : PatchRecord K A} (h : U = V) : U.shape.Vertex ≃ V.shape.Vertex :=
  Equiv.cast (congrArg (fun X : PatchRecord K A => X.shape.Vertex) h)

def castWire {U V : PatchRecord K A} (h : U = V) : U.shape.Wire ≃ V.shape.Wire :=
  Equiv.cast (congrArg (fun X : PatchRecord K A => X.shape.Wire) h)

/-- Reindexing data for occurrences and for the surviving exterior wires. -/
structure Reindexing (R : J → PatchRecord K A) (S : L → PatchRecord K A)
    (P : StubPairing (fun j => (R j).shape.Stub)) (Q : StubPairing (fun i => (S i).shape.Stub)) where
  occ : J ≃ L
  saved : ∀ j, R j = S (occ j)
  wire : P.Wire ≃ Q.Wire
  ends : ∀ e b, Equiv.sigmaCongr occ (fun j => castStub (saved j)) (P.ends (e,b)) = Q.ends (wire e,b)

namespace Reindexing

variable {R : J → PatchRecord K A} {S : L → PatchRecord K A}
  {P : StubPairing (fun j => (R j).shape.Stub)} {Q : StubPairing (fun i => (S i).shape.Stub)}
  (d : Reindexing R S P Q)

private theorem cast_incidence {U V : PatchRecord K A} (h : U = V) (e : U.shape.Wire) (b : Bool) :
    castVertex h (U.toPiece.graph.vertex e b) = V.toPiece.graph.vertex (castWire h e) b := by
  subst V
  rfl

private theorem cast_attach {U V : PatchRecord K A} (h : U = V) (s : U.shape.Stub) :
    castVertex h (U.toPiece.attach s) = V.toPiece.attach (castStub h s) := by subst V; rfl

/-- The occurrence change of coordinates on all vertices, wires and stubs. -/
def assembly : StubPairing.AssemblyIso P Q (pieces R) (pieces S) where
  occ := d.occ
  vertex j := castVertex (d.saved j)
  wire j := castWire (d.saved j)
  stub j := castStub (d.saved j)
  outsideWire := d.wire
  incidence j := cast_incidence (d.saved j)
  attach j := cast_attach (d.saved j)
  ends := d.ends

theorem vertex_index (v : vertices R) : (d.assembly.vertices v).2.val = v.2.val := by
  have aux {U V : PatchRecord K A} (h : U = V) (i : U.shape.Vertex) : (castVertex h i).val = i.val := by
    subst V
    rfl
  exact aux (d.saved v.1) v.2

theorem labels (v : vertices R) : PatchRecord.labels R v = PatchRecord.labels S (d.assembly.vertices v) := by
  have aux {U V : PatchRecord K A} (h : U = V) (i : U.shape.Vertex) : U.label i = V.label (castVertex h i) := by
    subst V
    rfl
  exact aux (d.saved v.1) v.2

theorem vertex_type (v : vertices R) :
    (R v.1).shape.typeAt v.2 = (S (d.assembly.vertices v).1).shape.typeAt (d.assembly.vertices v).2 := by
  have aux {U V : PatchRecord K A} (h : U = V) (i : U.shape.Vertex) :
      U.shape.typeAt i = V.shape.typeAt (castVertex h i) := by subst V; rfl
  exact aux (d.saved v.1) v.2

theorem port_slot (e : P.Edge (pieces R)) (b : Bool) :
    (namedDarts R P (e,b)).2.val = (namedDarts S Q (d.assembly.edges e,b)).2.val := by
  rcases e with e | ⟨j,e⟩
  · have slot {U V : PatchRecord K A} (h : U = V) (s : U.shape.Stub) :
        s.val.2.val = (castStub h s).val.2.val := by subst V; rfl
    let number (t : Σ i, (S i).shape.Stub) := t.2.val.2.val
    exact (slot (d.saved _) (P.ends (e,b)).2).trans (congrArg number (d.ends e b))
  · have slot {U V : PatchRecord K A} (h : U = V) (x : U.shape.Wire) :
        (U.shape.read (.inl (x,b))).2.val = (V.shape.read (.inl (castWire h x,b))).2.val := by subst V; rfl
    exact slot (d.saved j) e

variable [Fintype J] [Fintype L] (r : vertices R) (s : vertices S)
  (conn : (graph R P).ConnectedFrom r) (conn' : (graph S Q).ConnectedFrom s)

/-- Agreement between saved and actual types identifies the two marked roots. -/
theorem root_of_types
    (types : ∀ v, (asMap R P r conn).typeAt v = (R v.1).shape.typeAt v.2)
    (types' : ∀ v, (asMap S Q s conn').typeAt v = (S v.1).shape.typeAt v.2) :
    d.assembly.vertices r = s := by
  have h := congrArg MapType.root (((types r).trans (d.vertex_type r)).trans (types' _).symm)
  change decide (r = r) = decide (d.assembly.vertices r = s) at h
  simpa using h.symm

/-- A change of occurrence names and exterior wire names yields an actual
rooted, oriented, port-number-preserving isomorphism of the old maps. -/
def iso (root : d.assembly.vertices r = s) :
    (asMap R P r conn).Iso (asMap S Q s conn') :=
  d.assembly.rootedIso _ _ rfl rfl root fun e b =>
    ((asMap_portNumber R P r conn e b).trans (d.port_slot e b)).trans
      (asMap_portNumber S Q s conn' _ b).symm

end Reindexing
end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementLeftRoundTrip.lean
section

/-! # Decoding a forward replacement recovers the chosen old summand

The forward occurrence and exterior-wire bijections identify the re-expanded
old record assembly with the one extracted from the original map. Each
recovered record carries the same term index as its original occurrence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices.System

open ReplacementTemplate

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {M : MapRep N}
  (Term : Checked N K ε → Type) (choice : (C.family Term).Label M)
  (T : (Σ R, Term R) → ReplacementTemplate.{0,0,0})
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub) (slot : ReplacementTemplate.Numbering T)

local notation "tag" => C.choiceTag Term choice
local notation "newPair" => C.choicePairing Term choice T stub
local notation "roles" => Forward.label (T := T) tag
local notation "copies" => Copies (T := T) roles

variable (orient : ∀ (e : (C.choicePairing Term choice T stub).Wire) (b : Bool),
  (T (C.choiceTag Term choice ((C.choicePairing Term choice T stub).ends (e,b)).1)).direction ((C.choicePairing Term choice T stub).ends (e,b)).2 = b)
  (old : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop)
  (old_pass : ∀ e : (C.choicePairing Term choice T stub).Wire,
    old (Forward.liftTag (C.choiceTag Term choice) _ ((C.choicePairing Term choice T stub).ends (e,false))) (Forward.liftTag (C.choiceTag Term choice) _ ((C.choicePairing Term choice T stub).ends (e,true))))

private theorem distinct_choiceTag :
    Function.Injective ((fun j : Σ R, Term R => j.1.patchId) ∘ tag) := by
  intro j k h
  exact Subtype.ext (((C.checked_patchId j).symm.trans h).trans (C.checked_patchId k))

local notation "validV" => Forward.vertexTests tag newPair slot orient
local notation "validE" => Forward.edgeTests tag newPair slot orient (Checked.patchId ∘ Sigma.fst) old
  (distinct_choiceTag C Term choice) old_pass
private abbrev forwardDecodedPair := recordPairing validV validE (fun j => Subtype.val (Sigma.fst j)) stub

local notation "decodedPair" => forwardDecodedPair C Term choice T stub slot orient old old_pass

/-- The actual boundary pairing of the old expansion agrees with that of the
original certified map, including the two conversions through the template stubs. -/
def forwardOldReindex :
    PatchRecord.Reindexing (C.record M) (fun c : copies => c.1.1.val) (C.pairing M) decodedPair where
  occ := Forward.occurrences tag
  saved _ := rfl
  wire := Forward.exterior tag newPair slot orient
  ends e b := by
    let convertEnds := Equiv.sigmaCongrRight (fun c : copies => stub c.1)
    have h := Forward.ends_roundTrip tag newPair slot orient (Checked.patchId ∘ Sigma.fst) old
      (distinct_choiceTag C Term choice) old_pass e b
    refine Eq.trans ?_ (congrArg convertEnds h).symm
    let s := (C.pairing M).ends (e,b)
    change (⟨Forward.occurrences tag s.1,s.2⟩ : Σ c : copies, c.1.1.val.shape.Stub) =
      ⟨Forward.occurrences tag s.1,stub (tag s.1) ((stub (tag s.1)).symm s.2)⟩
    exact congrArg (Sigma.mk (Forward.occurrences (T := T) tag s.1)) ((stub (tag s.1)).apply_symm_apply s.2).symm

variable [Fintype (Copies (T := T) (Forward.label (T := T) (C.choiceTag Term choice)))]

/-- Decoding the forward role assignment gives the original decorated old
map up to rooted numbered isomorphism, with the same term at every occurrence. -/
theorem forward_left_roundTrip
    (d : DecodedChoices C (fun c : copies => c.1.1) decodedPair) :
    (C.family Term).IsIso (d.decorated Term (fun c => c.1.2)) ⟨M,choice⟩ := by
  let : DecidableEq (C.Occ M) := Classical.decEq _
  let : DecidableEq copies := Classical.decEq _
  let a := C.forwardOldReindex Term choice T stub slot orient old old_pass
  let p := C.partition M
  let glue := p.oldIso M.map (C.label M) (C.name M)
  let r := p.root M.map (C.label M) (C.name M)
  let conn := p.connected M.map (C.label M) (C.name M)
  have types (v : PatchRecord.vertices (C.record M)) :
      (PatchRecord.asMap (C.record M) (C.pairing M) r conn).typeAt v = (C.record M v.1).shape.typeAt v.2 :=
    UniformDecorations.typeAt_iso glue v
  let root := a.root_of_types r d.root conn d.connected types d.types
  let assembled := a.iso r d.root conn d.connected root
  let expMap := PatchRecord.asMap (fun c : copies => c.1.1.val) decodedPair d.root d.connected
  let hm := C.member expMap _ d.pass
  let f := ((expMap.toRepIso hm.1 hm.2).symm.trans assembled.symm).trans glue
  apply d.recovered.isIso_of_terms Term (fun c => c.1.2) f choice
    (Forward.occurrences (T := T) tag).symm
  intro c
  obtain ⟨j,rfl⟩ := (Forward.occurrences (T := T) tag).surjective c
  rfl

include orient old_pass in
/-- The same round trip for any presentation of the forward slot numbering
and any witnesses of its local checks. -/
theorem forward_left_roundTrip_of_slots
    (num : (Forward.graph tag newPair).FourPortNumbering)
    (hnum : num = Forward.numbering tag newPair slot)
    (hv : ∀ v, VertexTest T num slot roles v)
    (he : ∀ e, PairTest (Checked.patchId ∘ Sigma.fst) old (readEnd hv e false) (readEnd hv e true))
    (d : DecodedChoices C (fun c : copies => c.1.1)
      (recordPairing hv he (fun j => Subtype.val (Sigma.fst j)) stub)) :
    (C.family Term).IsIso (d.decorated Term (fun c => c.1.2)) ⟨M,choice⟩ := by
  subst num
  exact C.forward_left_roundTrip Term choice T stub slot orient old old_pass d

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementDecoderIso.lean
section

/-! # Transporting the decoder along an isomorphism of passing smaller maps

A role and its port number determine the named end at every dart. Hence an
isomorphism of the smaller decorated maps identifies the exterior edges.
The old verifier makes the saved record on each copy unique. Consequently
the named paired stubs match, and gluing the recovered records gives
isomorphic old maps with the same term choices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

open ReplacementChoices
universe u
variable {J V E W D : Type} {T : J → ReplacementTemplate.{0,0,0}}
  {G : PortGraph V E} {G' : PortGraph W D} {num : G.FourPortNumbering} {num' : G'.FourPortNumbering}
  {z : V → RoleLabel T} {z' : W → RoleLabel T}

/-- Coordinate change of the numbered smaller graphs carrying their role labels. -/
structure DecoderIso (num : G.FourPortNumbering) (num' : G'.FourPortNumbering)
    (z : V → RoleLabel T) (z' : W → RoleLabel T) where
  vertex : V ≃ W
  edge : E ≃ D
  incidence : ∀ e b, vertex (G.vertex e b) = G'.vertex (edge e) b
  slot : ∀ e b, num _ ⟨(e,b),rfl⟩ = num' _ ⟨(edge e,b),rfl⟩
  role : ∀ v, z v = z' (vertex v)

namespace DecoderIso

def ofIso [Fintype V] [Fintype E] [DecidableEq V] [Fintype W] [Fintype D] [DecidableEq W]
    {H : RootedMap V E} {H' : RootedMap W D} (f : H.Iso H') (same : ∀ v, z v = z' (f.vertex v)) :
    DecoderIso (actualSlots H) (actualSlots H') z z' :=
  ⟨f.vertex,f.edge,f.incidence,fun e b => Fin.ext (f.number e b),same⟩

variable (F : DecoderIso num num' z z') {slots : Numbering T}
  (hv : ∀ v, VertexTest T num slots z v) (hv' : ∀ v, VertexTest T num' slots z' v)

private theorem namedEnd_ext {a b : End T} (h : owner T a = owner T b)
    (hn : endNumber slots a = endNumber slots b) : a = b := by
  have eqnum {w : RoleLabel T} (p : End T) (hp : owner T p = w) :
      slots w ⟨p,hp⟩ = endNumber slots p := by subst w; rfl
  exact congrArg Subtype.val ((slots _).injective ((eqnum a h).trans hn))

theorem readEnd_eq (e : E) (b : Bool) : readEnd hv e b = readEnd hv' (F.edge e) b := by
  apply namedEnd_ext
    ((owner_readEnd hv e b).trans (((F.role _).trans (congrArg z' (F.incidence e b))).trans
      (owner_readEnd hv' _ b).symm))
  exact (number_readEnd hv e b).trans ((F.slot e b).trans (number_readEnd hv' _ b).symm)

def exterior : OutsideEdge hv ≃ OutsideEdge hv' :=
  F.edge.subtypeEquiv (fun e => by simp only [← F.readEnd_eq hv hv' e false])

/-- Root-role vertices give the occurrence equivalence independently of the
particular proofs that the tests pass. -/
def copies : Copies z ≃ Copies z' :=
  Equiv.sigmaCongrRight fun j => F.vertex.subtypeEquiv (fun v => by rw [F.role v])

variable {N K : ℕ} {ε : ℝ} {C : System N K ε} {R : J → Checked N K ε}
  {old : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (he : ∀ e, PairTest (fun j => (R j).patchId) old (readEnd hv e false) (readEnd hv e true))
  (he' : ∀ e, PairTest (fun j => (R j).patchId) old (readEnd hv' e false) (readEnd hv' e true))
  [Fintype E] [Fintype D] [Fintype (Copies z)] [Fintype (Copies z')]
  (stub : ∀ j, (T j).Stub ≃ (R j).val.shape.Stub)


/-- On a decoded old map, two occurrences cannot advertise the same tag. -/
private def copyTag (d : DecodedChoices C (fun c : Copies z' => R c.1) (recordPairing hv' he' (Subtype.val ∘ R) stub)) : Copies z' ↪ J :=
  ⟨Sigma.fst, fun {a b} h => d.recovered.occ.injective (C.checked_injective
    (((d.recovered.checked a).trans (congrArg R h)).trans (d.recovered.checked b).symm))⟩

variable (d' : DecodedChoices C (fun c : Copies z' => R c.1) (recordPairing hv' he' (Subtype.val ∘ R) stub))

/-- The boundary matching of the two actual old expansions is carried to the
same paired recorded stubs by the bijection of exterior edges. -/
def reindex : PatchRecord.Reindexing (fun c : Copies z => (R c.1).val)
    (fun c : Copies z' => (R c.1).val) (recordPairing hv he (Subtype.val ∘ R) stub) (recordPairing hv' he' (Subtype.val ∘ R) stub) where
  occ := F.copies
  saved _ := rfl
  wire := F.exterior hv hv'
  ends e b := by
    let tag := copyTag hv' he' stub d'
    apply (Forward.liftTag tag (fun j => (R j).val.shape.Stub)).injective
    let fam (s : Σ j, (T j).Stub) : Σ j, (R j).val.shape.Stub := ⟨s.1,stub s.1 s.2⟩
    have h := (readEnd_stub hv he e b).symm.trans ((F.readEnd_eq hv hv' e.val b).trans
      (readEnd_stub hv' he' (F.exterior hv hv' e) b))
    exact congrArg fam (Sum.inr.inj h)

variable (d : DecodedChoices C (fun c : Copies z => R c.1) (recordPairing hv he (Subtype.val ∘ R) stub))

private local instance (priority := high) {X : Type} {y : X → RoleLabel T} : DecidableEq (Copies y) := Classical.decEq _

def oldIso : d.toRep.map.Iso d'.toRep.map :=
  let q := F.reindex hv hv' he he' stub d'
  let m := PatchRecord.asMap _ _ d.root d.connected
  let m' := PatchRecord.asMap _ _ d'.root d'.connected
  let mem := C.member m _ d.pass
  let mem' := C.member m' _ d'.pass
  ((m.toRepIso mem.1 mem.2).symm.trans (q.iso _ _ _ _ (q.root_of_types _ _ _ _ d.types d'.types))).trans
    (m'.toRepIso mem'.1 mem'.2)

include F in
/-- The reverse construction respects isomorphism of smaller decorated maps,
including changes of presentation to finite integer names. -/
theorem decorated_iso (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j)) :
    (C.family Term).IsIso (d.decorated Term (fun c => t c.1)) (d'.decorated Term (fun c => t c.1)) :=
  d.recovered.isIso_of_terms Term _ (F.oldIso hv hv' he he' stub d' d) _
    (fun c => d'.recovered.occ (F.copies c)) (fun c => d'.decorated_sigma Term (fun k => t k.1) (F.copies c))

end DecoderIso
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementReverse.lean
section

/-! # The reverse map for the checked replacement catalogue

Every passing assignment of catalogue roles gives a certified old
representative and its term indices. This operation descends to isomorphism
classes of the smaller rooted maps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (sys : System N K ε)

section Map
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
  (z : V → RoleLabel (C.templates (N:=N) (ε:=ε))) (ok : (C.rules N ε).Accepts M z)

/-- The decoded expansion for an actual passing smaller map, including its
old root, old verifier, and saved records in canonical order. -/
def decode :
    DecodedChoices sys (fun d : Copies z => d.1.1)
      (recordPairing ok.2.2.choose ok.2.2.choose_spec (fun j => j.1.val) (fun _ => Equiv.refl _)) := by
  apply decodedChoices sys (fun j : C.Tag N ε => j.1) ok.2.2.choose ok.2.2.choose_spec
    (fun j => (C.templates j).root) M.root _ (fun _ => Equiv.refl _) (fun _ _ => rfl)
    (fun _ _ h => h) M.connected
  intro v
  exact and_comm.trans (ok.2.1 v)

end Map

/-- Decode a representative in the smaller role-decorated family into an old
summand with a term position attached to each canonical occurrence. -/
def reverse {h : ℕ} (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h) {S : ℕ}
    (q : ((C.rules N ε).acceptedFamily code C.coefficient S).Rep) :
    (sys.family C.Index).Rep :=
  (C.decode sys q.1.map q.2.val q.2.property).decorated C.Index (fun d => d.1.2)

section Naturality
variable {V E W D : Type} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W] {M : RootedMap V E} {H : RootedMap W D}
  {z : V → RoleLabel (C.templates (N:=N) (ε:=ε))} {z' : W → RoleLabel C.templates}

/-- Relabelling a passing smaller map preserves the old decorated summand
that the catalogue decodes. -/
theorem decode_iso (f : M.Iso H) (same : ∀ v, z v = z' (f.vertex v))
    (ok : (C.rules N ε).Accepts M z) (ok' : (C.rules N ε).Accepts H z') :
    (sys.family C.Index).IsIso ((C.decode sys M z ok).decorated C.Index (fun d => d.1.2))
      ((C.decode sys H z' ok').decorated C.Index (fun d => d.1.2)) :=
  (DecoderIso.ofIso f same).decorated_iso ok.2.2.choose ok'.2.2.choose ok.2.2.choose_spec ok'.2.2.choose_spec
    (fun _ => Equiv.refl _) (C.decode sys H z' ok') (C.decode sys M z ok) C.Index Sigma.snd

/-- Passing to consecutive integer names before decoding gives the same
decorated old summand. -/
theorem reverse_acceptedRep [DecidableEq E] {S h : ℕ}
    (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)
    (cap : Fintype.card V ≤ S) (hs : M.Spherical) (ok : (C.rules N ε).Accepts M z) :
    (sys.family C.Index).IsIso
      (C.reverse sys code ((C.rules N ε).acceptedRep code C.coefficient M cap hs z ok))
      ((C.decode sys M z ok).decorated C.Index (fun d => d.1.2)) := by
  let q := (C.rules N ε).acceptedRep code C.coefficient M cap hs z ok
  apply DecoratedMaps.Family.IsIso.symm (sys.family C.Index)
  exact C.decode_iso sys (M.toRepIso cap hs)
    (fun v => ((C.rules N ε).acceptedRep_role code C.coefficient M cap hs z ok v).symm) ok q.2.property

end Naturality

theorem reverse_respects {h : ℕ} (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)
    {S : ℕ} (p q : ((C.rules N ε).acceptedFamily code C.coefficient S).Rep)
    (pq : ((C.rules N ε).acceptedFamily code C.coefficient S).IsIso p q) :
    (sys.family C.Index).IsIso (C.reverse sys code p) (C.reverse sys code q) := by
  obtain ⟨f,hf⟩ := pq
  apply C.decode_iso sys f _ p.2.property q.2.property
  intro v
  have h := congrFun (congrArg Subtype.val hf) (f.vertex v)
  change (p.2.val ∘ f.vertex.symm) (f.vertex v) = q.2.val (f.vertex v) at h
  simpa using h

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPin/GridPinTables.lean
section

/-! # Local entries of the independent-set grid -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace GridPin

open scoped BigOperators

variable {m n : ℕ} {R : Type*} [CommSemiring R]

/-- The horizontal and vertical wire labels, reindexed by oriented edges. -/
def assignments : IndependentSetGrid.Wires m n ≃ (Edge m n → Bool) where
  toFun w := Sum.elim (Function.uncurry w.1) (Function.uncurry w.2)
  invFun a := (fun i k => a (hor i k), fun j k => a (ver j k))
  left_inv _ := rfl
  right_inv a := funext fun e => by rcases e with ⟨i,k⟩ | ⟨j,k⟩ <;> rfl

/-- Variable tables at the entrances, all-one exits, and crossover
tables testing graph edges at the intersections. -/
def entry (E : Fin m → Fin n → Prop) (left : Fin m → Bool → R) (top : Fin n → Bool → R) :
    (v : Vertex m n) → (Fin (arity v) → Bool) → R
  | .inl (i,false), x => left i (x 0)
  | .inl (_,true), _ => 1
  | .inr (.inl (j,false)), x => top j (x 0)
  | .inr (.inl (_,true)), _ => 1
  | .inr (.inr (i,j)), x => IndependentSetGrid.crossing (E i j) (x 0) (x 1) (x 2) (x 3)

def table (E : Fin m → Fin n → Prop) (left : Fin m → Bool → R) (top : Fin n → Bool → R)
    (v : Vertex m n) (a : (graph m n).Port v → Bool) : R :=
  entry E left top v (fun r => a (ports v r))

/-- The literal port-graph contraction equals the segment-indexed grid sum. -/
theorem contraction_eq_grid (E : Fin m → Fin n → Prop)
    (left : Fin m → Bool → R) (top : Fin n → Bool → R) :
    (graph m n).contraction (A := fun _ => Bool) (table E left top) =
      IndependentSetGrid.contraction E left (fun _ _ => 1) top (fun _ _ => 1) := by
  classical
  unfold PortGraph.contraction IndependentSetGrid.contraction
  symm
  let : DecidableEq (Edge m n) := fun _ _ => Classical.propDecidable _
  refine Fintype.sum_equiv (assignments (m:=m) (n:=n)) _ _ ?_
  intro w
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, table,
    entry, mul_one, one_mul, PortGraph.atVertex, ports, Equiv.ofBijective_apply,
    dart, assignments,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  ac_rfl

theorem contraction_eq_polynomial (E : Fin m → Fin n → Prop) :
    (graph m n).contraction (A := fun _ => Bool)
      (table E (fun i b => MvPolynomial.X (Sum.inl i,b)) (fun j b => MvPolynomial.X (Sum.inr j,b))) =
    IndependentSetGrid.polynomial (R := R) E :=
  (contraction_eq_grid _ _ _).trans (IndependentSetGrid.contraction_eq_polynomial _)

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPin/GridPinCost.lean
section

/-! # One-bit variable tables and the polynomial cost of initial pinning -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace GridPin

open UniformDecorations PortGraph PlanarPatch

variable {m n : ℕ} {K : Type*} [Field K]

abbrev Vars (m n : ℕ) := (Fin m ⊕ Fin n) × Bool

/-- Read a one-bit word as an occupation bit. Only the two entrance tables
depend on the independent-set variables. -/
def bitTable (E : Fin m → Fin n → Prop) (v : Vertex m n)
    (x : (graph m n).Port v → Bits 1) : MvPolynomial (Vars m n) K :=
  table E (fun i b => MvPolynomial.X (Sum.inl i, b))
    (fun j b => MvPolynomial.X (Sum.inr j, b)) v (fun p => finTwoEquiv (x p))

/-- Every original local entry is a variable or a field constant. -/
theorem bitTable_hasFormula (E : Fin m → Fin n → Prop) (v : Vertex m n)
    (x : (graph m n).Port v → Bits 1) : HasFormula 1 (bitTable (K := K) E v x) := by
  rcases v with ⟨i,_|_⟩ | (⟨j,_|_⟩ | ⟨i,j⟩)
  · apply HasFormula.input
  · simpa [bitTable, table, entry] using (HasFormula.const (I:=Vars m n) (1 : K))
  · apply HasFormula.input
  · simpa [bitTable, table, entry] using (HasFormula.const (I:=Vars m n) (1 : K))
  · simp only [bitTable, table, entry, IndependentSetGrid.crossing]
    split
    · simpa using (HasFormula.const (I := Vars m n) (1 : K))
    · simpa using (HasFormula.const (I := Vars m n) (0 : K))

theorem contraction_bitTable (E : Fin m → Fin n → Prop) :
    (graph m n).contraction (A := fun _ => Bits 1) (bitTable (K := K) E) =
      IndependentSetGrid.polynomial E := by
  rw [← contraction_eq_polynomial (R:=K)]
  unfold PortGraph.contraction
  let : DecidableEq (Edge m n) := fun _ _ => Classical.propDecidable _
  apply Fintype.sum_equiv ((Equiv.refl (Edge m n)).arrowCongr finTwoEquiv)
  intro x
  rfl

/-- One absolute constant bounds both the input width and the logarithm of
the number of gates needed to construct every entry. -/
def pinConstant : ℕ := Nat.clog 2 (Fintype.card MapType) + 8*tagWidth + 20

theorem pinBounds {h N : ℕ} (hN : 0 < N) (hh : h ≤ Nat.clog 2 (2*N)) :
    0 < width 1 h ∧ width 1 h ≤ pinConstant * Nat.clog 2 (2*N) ∧
      Fintype.card (Address (width 1 h)) * (2^h+1) ≤ 2^(pinConstant * Nat.clog 2 (2*N)) := by
  let L := Nat.clog 2 (2*N)
  let t := Nat.clog 2 (Fintype.card MapType)
  have hL : 0 < L := Nat.clog_pos (by decide) (by omega)
  have hv : 2^h+1 ≤ 2^(h+1) := by rw [pow_succ]; have := Nat.two_pow_pos h; omega
  have ht : Fintype.card MapType ≤ 2^t := Nat.le_pow_clog (by decide) _
  have hfixed := Nat.le_mul_of_pos_right (t+8*tagWidth+5) hL
  have hExp : t + 4*(width 1 h) + (h+1) ≤ pinConstant*L := by
    change h ≤ L at hh
    change _ ≤ (t+8*tagWidth+20)*L
    unfold width
    ring_nf at hfixed ⊢
    omega
  refine ⟨by unfold width; omega, by change _ ≤ pinConstant*L; omega, ?_⟩
  calc
    _ ≤ (2^t*2^(4*width 1 h))*2^(h+1) :=
      Nat.mul_le_mul ((card_address_le _).trans (Nat.mul_le_mul_right _ ht)) hv
    _ = 2^(t + 4*(width 1 h) + (h+1)) := by simp [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI

end

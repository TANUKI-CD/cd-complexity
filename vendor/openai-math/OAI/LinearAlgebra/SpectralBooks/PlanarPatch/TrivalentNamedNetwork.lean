-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedCellCircuit
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedFrameCircuit
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentNamedRead
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementAcceptedRep
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramActionBits
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarCertificateCounts
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementEncoder
import OAI.Geometry.HyperbolicGroups.DipoleStepChain
import Mathlib.Logic.Equiv.Fin.Rotate
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTriangleTable

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementOrder.lean
section

/-! # Numbered old patch inputs and the stub names in polygon order -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchShape

open UniformDecorations

variable {K : ℕ} (R : PatchShape K)

abbrev LocalPorts (v : R.Vertex) := R.toPiece.graph.Port v ⊕ {s : R.Stub // R.toPiece.attach s = v}

/-- Each numbered old port is either an internal paired port or its named boundary stub. -/
def slotEquiv (v : R.Vertex) : R.LocalPorts v ≃ Fin (R.typeAt v).degree.val := by
  let owner (u : (R.Wire × Bool) ⊕ R.Stub) := u.elim (fun p => R.toPiece.graph.vertex p.1 p.2) R.toPiece.attach
  let f : R.LocalPorts v ≃ {u // owner u = v} := (Equiv.subtypeSum (p:=fun u => owner u = v)).symm
  let g : {u // owner u = v} ≃ {p : R.Dart // p.1 = v} := R.endEquiv.subtypeEquiv (by
    rintro (⟨e,b⟩ | s)
    · cases b <;> rfl
    · rfl)
  exact (f.trans g).trans
    { toFun := fun ⟨⟨u,i⟩,h⟩ => Fin.cast (congrArg (fun j => (R.typeAt j).degree.val) h) i
      invFun := fun i => ⟨⟨v,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨u,i⟩,rfl⟩; rfl
      right_inv := fun _ => rfl }

theorem total_degree (v : R.Vertex) :
    Fintype.card (R.toPiece.graph.Port v) + Fintype.card {s // R.toPiece.attach s = v} =
      (R.typeAt v).degree.val := by
  simpa only [LocalPorts, Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (R.slotEquiv v)

theorem total_degree_le (v : R.Vertex) :
    Fintype.card (R.toPiece.graph.Port v) + Fintype.card {s // R.toPiece.attach s = v} ≤ 4 :=
  (R.total_degree v).le.trans (Nat.le_of_lt_succ (R.typeAt v).degree.isLt)

/-- Read a literal address in the old shared tables from the two parts of a
local state. Repeated occurrences of the same address use the same variable. -/
def oldAddress {w : ℕ} (v : R.Vertex) (x : R.toPiece.graph.Port v → Bits w)
    (y : {s // R.toPiece.attach s = v} → Bits w) : Address w :=
  ⟨R.typeAt v, Sum.elim x y ∘ (R.slotEquiv v).symm⟩

@[simp] theorem slotEquiv_internal_val {v : R.Vertex} (p : R.toPiece.graph.Port v) :
    (R.slotEquiv v (.inl p)).val = (R.read (.inl p.val)).2.val := by rfl

@[simp] theorem slotEquiv_stub_val {v : R.Vertex} (p : {s // R.toPiece.attach s = v}) :
    (R.slotEquiv v (.inr p)).val = p.val.val.2.val := by rfl

/-- Restrict shared old tables to the ports and boundary stubs saved in this record. -/
def oldTable {A : Type*} {w : ℕ} (U : Tables A w) :
    R.toPiece.graph.StubTable R.toPiece.attach (Bits w) A :=
  fun v a s => let j := R.oldAddress v a s; U j.1 j.2

def oldValue {A : Type*} [CommSemiring A] {w : ℕ} (U : Tables A w) (x : R.Stub → Bits w) : A :=
  R.toPiece.graph.openValue R.toPiece.attach (R.oldTable U) x

/-- The distinguished output is the last stub. Reading the remaining polygon
sites in order omits the ordinary vertices. -/
theorem labels_cons_root {V B : Type*} [Fintype B] {n : ℕ}
    (order : V ⊕ B ≃ Fin (n+1)) (out : B) (hroot : order (.inr out) = Fin.last n)
    {l : List B} (hl : l = (List.finRange n).filterMap (fun i => stubLabel order i.castSucc)) :
    (out :: l).Nodup ∧ ∀ s, s ∈ out :: l := by
  have full := stubOrder_complete order
  have last : stubLabel order (Fin.last n) = some out := by simp [← hroot, stubLabel]
  dsimp only at full
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map] at full
  have h : (l ++ [out]).Nodup ∧ ∀ s, s ∈ l ++ [out] := by
    simpa only [hl, Function.comp_def, List.filterMap_cons, last, List.filterMap_nil] using
      And.intro full.1 full.2.1
  exact ⟨List.perm_append_comm.nodup_iff.mp h.1,
    fun s => by simpa only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, false_or, or_comm] using h.2 s⟩

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementTerm.lean
section

/-! # Direct and trivalent terms in a patch record's tree list

The nonroot input labels and the distinguished output are read from the
record's actual spanning-tree contour. The coefficients use the shared old
table variables at the original width.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.PatchShape

open PlanarPatch UniformDecorations

variable {K : ℕ} (R : PatchShape K) (hc : R.InternallyConnected)

def contourSlots {b : ℕ} (h : Fintype.card R.Stub = b+1) : R.Stub ≃ Fin (b+1) :=
  (R.contourStubEquiv hc).symm.trans (finCongr h)

def entryExponent (K : ℕ) := max (5*K+5) (20*(2*(5*K)+1)+7)

/-- One genuine term selected by patch replacement. The direct term has one
role. The large term carries the actual pruned ordered tensor tree. -/
inductive RecordTerm (w : ℕ) (F : Type) [Field F]
  | direct (small : Fintype.card R.Stub ≤ 3)
  | pruned {b : ℕ} (total : Fintype.card R.Stub = b+1) (large : 3 ≤ b)
      (t : TrivalentTree (MvPolynomial (Address w) F) (fun _ : R.Stub => 2^w) (2^w))
      (labels : t.labels = (List.finRange b).map (fun i => (R.contourSlots hc total).symm i.castSucc))
      (bound : t.Bounded (2^(8*w)))
      (count : t.vertices + 2 = Fintype.card R.Stub)
      (cost : t.FormulaBound (2^(entryExponent K*(w+1))))

variable {R hc} {w : ℕ} {F : Type} [Field F]

/-- Read the direct or tree contraction on a legal tuple of original-width stubs. -/
def RecordTerm.value (u : R.RecordTerm hc w F) (x : R.Stub → Bits w) : MvPolynomial (Address w) F :=
  match u with
  | .direct _ => R.oldValue (fun θ y => MvPolynomial.X ⟨θ,y⟩) x
  | .pruned total _ t _ _ _ _ => t.eval x (x ((R.contourSlots hc total).symm (Fin.last _)))

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementTemplate.lean
section

/-! # Numbered replacement templates for the terms of a patch record

Every term has the same old stub type and polarities. The direct term has
one role with the stubs numbered in boundary order. In a pruned term the
old stub names identify its output and input leaves, and the output, left,
and right positions of each branch determine its three port numbers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchShape.RecordTerm

open PlanarPatch UniformDecorations ReplacementTemplate

variable {K w : ℕ} {F : Type} [Field F] {R : PatchShape K} {hc : R.InternallyConnected}

section Pruned

variable {b : ℕ} (total : Fintype.card R.Stub = b+1)
  (large : 3 ≤ b)
  (t : TrivalentTree (MvPolynomial (Address w) F) (fun _ : R.Stub => 2^w) (2^w))
  (labels : t.labels = (List.finRange b).map (fun i => (R.contourSlots hc total).symm i.castSucc))

include labels large in
/-- A large term has at least two input leaves, hence its top is a branch. -/
theorem rootMem : [] ∈ t.branchAddresses := by
  apply t.root_mem_of_two_labels
  rw [labels, List.length_map, List.length_finRange]
  omega

include labels in
/-- Moving the final contour position to the front gives exactly the tree's
output followed by its ordered input labels. -/
theorem stubNames_complete :
    let out := (R.contourSlots hc total).symm (Fin.last b)
    (out :: t.labels).Nodup ∧ ∀ s, s ∈ out :: t.labels := by
  let e := R.contourSlots hc total
  change (e.symm (Fin.last b) :: t.labels).Nodup ∧ ∀ s, s ∈ e.symm (Fin.last b) :: t.labels
  rw [labels]
  constructor
  · apply List.nodup_cons.mpr
    refine ⟨?_, (List.nodup_finRange b).map (e.symm.injective.comp (Fin.castSucc_injective b))⟩
    rintro h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    exact Fin.castSucc_ne_last i (e.symm.injective hi)
  · intro s
    obtain ⟨i,rfl⟩ := e.symm.surjective s
    induction i using Fin.lastCases with
    | last => exact .head _
    | cast i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

/-- Read the tree stub bearing the given old stub name. -/
def stubEquiv : R.Stub ≃ t.Stub :=
  (t.stubNames ((R.contourSlots hc total).symm (Fin.last b))
    (stubNames_complete total t labels).1 (stubNames_complete total t labels).2).symm

@[simp] theorem stubEquiv_symm_output :
    (stubEquiv total t labels).symm none = (R.contourSlots hc total).symm (Fin.last b) := rfl

@[simp] theorem stubEquiv_symm_input (p : t.Leaf) :
    (stubEquiv total t labels).symm (some p) = t.leafName p := rfl

include labels in
/-- The move from last output to first output is a cyclic rotation of the
stub word, hence preserves its successor permutation. -/
theorem formPerm_labels :
    ((R.contourSlots hc total).symm (Fin.last b) :: t.labels).formPerm =
      R.contourStubWord.formPerm := by
  let out := (R.contourSlots hc total).symm (Fin.last b)
  have hw : R.contourStubWord = t.labels ++ [out] := by
    rw [labels, ← List.ofFn_eq_map]
    exact R.contourStubWord_eq_prefix_append_last hc total
  rw [hw]
  simpa [List.rotate_cons_succ] using
    (List.formPerm_rotate_one (out :: t.labels) (stubNames_complete total t labels).1).symm

end Pruned

variable (u : R.RecordTerm hc w F)

/-- The actual internal graph and the attachment of each old stub. -/
def piece : OpenPiece R.Stub :=
  match u with
  | .direct _ => (singleRole (fun s : R.Stub => s.val.side)).piece
  | .pruned total large t labels _ _ _ =>
    { Vertex := t.Role, Edge := t.InternalWire, graph := t.internalGraph,
      attach := t.attach (rootMem total large t labels) ∘ stubEquiv total t labels }

/-- The root role of the replacement tree. -/
def rootRole : u.piece.Vertex :=
  match u with
  | .direct _ => ()
  | .pruned total large t labels _ _ _ => ⟨[],rootMem total large t labels⟩

/-- Rooted internal wiring selected by the term. -/
def tree : RootedTreeData u.piece.graph u.rootRole :=
  match u with
  | .direct _ => (singleRole (fun s : R.Stub => s.val.side)).tree
  | .pruned total large t labels _ _ _ => t.rootedTreeData (rootMem total large t labels)

/-- The catalogue template retains the exact same old stub type and directions
on both branches of patch replacement. -/
def template : ReplacementTemplate.{0,0,0} where
  Role := u.piece.Vertex
  Wire := u.piece.Edge
  Stub := R.Stub
  graph := u.piece.graph
  root := u.rootRole
  tree := u.tree
  attach := u.piece.attach
  direction s := s.val.side

instance : Fintype u.template.Role := u.piece.vertexFintype
instance : Fintype u.template.Wire := u.piece.edgeFintype
instance : Fintype u.template.Stub := inferInstanceAs (Fintype R.Stub)

@[simp] theorem template_direction (s : R.Stub) : u.template.direction s = s.val.side := rfl

/-- The common degree of the roles of this term. -/
def arity : ℕ :=
  match u with
  | .direct _ => Fintype.card R.Stub
  | .pruned .. => 3

theorem arity_le_three : u.arity ≤ 3 := by
  cases u with
  | direct h => exact h
  | pruned => exact le_rfl

/-- Old contour order at a direct role, and output, left, right at a tree role. -/
def slotEquiv : (v : u.template.Role) → LocalPort u.template v ≃ Fin u.arity :=
  match u with
  | .direct _ => singleNumbering (fun s : R.Stub => s.val.side) (R.contourStubEquiv hc).symm
  | .pruned total large t labels _ _ _ =>
    t.namedSlotEquiv (rootMem total large t labels) (stubEquiv total t labels)

/-- The same numbering with the cardinality convention used to assemble a map. -/
def numbering (v : u.piece.Vertex) :
    LocalPort u.template v ≃ Fin (Fintype.card (LocalPort u.template v)) :=
  (u.slotEquiv v).trans (finCongr ((Fintype.card_congr (u.slotEquiv v)).trans (Fintype.card_fin _)).symm)

/-- The consecutive numbers at a role as slots in the four-position catalogue. -/
def slot (v : u.template.Role) : LocalPort u.template v ↪ Fin 4 :=
  (u.slotEquiv v).toEmbedding.trans (Fin.castLEEmb (u.arity_le_three.trans (by decide)))

/-- A replacement term with `b` stubs has exactly `max 1 (b-2)` vertices. -/
theorem roles_eq : Fintype.card u.template.Role = max 1 (Fintype.card R.Stub - 2) := by
  cases u with
  | direct h => exact single_role_count (fun s : R.Stub => s.val.side) h
  | pruned total large t labels bound count cost =>
    change Fintype.card t.Role = _
    rw [t.card_role]
    omega

/-- A patch with no boundary stub has one role and no internal wire. -/
theorem wires_zero_of_no_stubs (h : Fintype.card R.Stub = 0) :
    Fintype.card u.piece.Edge = 0 := by
  cases u with
  | direct small => exact Fintype.card_empty
  | pruned total => omega

theorem roles_le : Fintype.card u.template.Role ≤ max 1 (Fintype.card R.Stub) := by
  rw [u.roles_eq]
  omega

end PortGraph.PatchShape.RecordTerm

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPin/GridPinUniform.lean
section

/-! # Pinning a finite map inside the universal spherical-map polynomial

A vertex guesses its name in a prescribed rooted map and checks its own type.
Each wire compares both endpoint names and both port numbers with a target wire.
The only surviving map class is the prescribed isomorphism class, with a unique
decoration. Its weight is exactly the contraction of the given named tables.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace GridPin

open UniformDecorations PortGraph

variable {V E W D K : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {s : ℕ}

/-- A target vertex name fits in the ceiling logarithm of the number of vertices. -/
private def name (W : Type*) [Fintype W] : W ↪ Bits (Nat.clog 2 (Fintype.card W)) :=
  (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb (Nat.le_pow_clog (by decide) _))

private def readName (H : RootedMap W D) (d : Bits (Nat.clog 2 (Fintype.card W))) : W :=
  letI : Nonempty W := ⟨H.root⟩
  Function.invFun (name W) d

@[simp] private theorem readName_name (H : RootedMap W D) (v : W) :
    readName H (name W v) = v := by
  let : Nonempty W := ⟨H.root⟩
  exact Function.leftInverse_invFun (name W).injective v

variable (H : RootedMap W D)
  (T : (v : W) → (H.graph.Port v → Bits s) → K)

/-- The local name tests and the table indexed by the decoded vertex. -/
def pinSpec [Zero K] : Spec K s (Nat.clog 2 (Fintype.card W)) where
  vertexOK θ d := name W (readName H d) = d ∧ θ = H.typeAt (readName H d)
  edgeOK a b := ∃ e : D,
    readName H a.1 = H.graph.vertex e false ∧ a.2.2.val = H.portNumber e false ∧
    readName H b.1 = H.graph.vertex e true ∧ b.2.2.val = H.portNumber e true
  tensor θ d x :=
    let v := readName H d
    if h : (H.typeAt v).degree.val = θ.degree.val then
      T v (fun p => x ((H.num v p).cast h))
    else 0

/-- Looking up the named entry preserves any formula weight bound. -/
theorem pinSpec_tensor_hasFormula {I F : Type*} [Field F]
    (T : (v : W) → (H.graph.Port v → Bits s) → MvPolynomial I F)
    {B : ℕ} (hB : 1 ≤ B) (hT : ∀ v x, PlanarPatch.HasFormula B (T v x))
    (θ : MapType) (d : Bits (Nat.clog 2 (Fintype.card W))) (x : Fin θ.degree.val → Bits s) :
    PlanarPatch.HasFormula B ((pinSpec H T).tensor θ d x) := by
  dsimp only [pinSpec]
  split
  · exact hT ..
  · simpa using (PlanarPatch.HasFormula.const (I := I) (0 : F)).mono hB

variable [CommSemiring K]

private theorem valid_iff_iso (M : RootedMap V E) (d : V → Bits (Nat.clog 2 (Fintype.card W))) :
    (pinSpec H T).Valid (view M) d ↔ ∃ f : M.Iso H, ∀ v, d v = name W (f.vertex v) := by
  constructor
  · rintro ⟨hv,he⟩
    let f v := readName H (d v)
    have types (v : V) : M.typeAt v = H.typeAt (f v) := (hv v).2
    have edge (e : E) : ∃ e' : D, ∀ b, f (M.graph.vertex e b) = H.graph.vertex e' b ∧
        M.portNumber e b = H.portNumber e' b := by
      obtain ⟨e', ht, hnt, hh, hnh⟩ := he e
      exact ⟨e', fun b => by cases b <;> first | exact ⟨ht,hnt⟩ | exact ⟨hh,hnh⟩⟩
    choose g hg using edge
    exact ⟨isoOfLocal f g types (fun e b => (hg e b).1) (fun e b => (hg e b).2),
      fun v => (hv v).1.symm⟩
  · rintro ⟨f, hd⟩
    constructor
    · intro v
      change name W (readName H (d v)) = d v ∧ M.typeAt v = H.typeAt (readName H (d v))
      rw [hd, readName_name]
      exact ⟨rfl,typeAt_iso f v⟩
    · intro e
      refine ⟨f.edge e, ?_, f.number e false, ?_, f.number e true⟩
      · change readName H (d (M.graph.vertex e false)) = _
        rw [hd, readName_name, f.incidence]
      · change readName H (d (M.graph.vertex e true)) = _
        rw [hd, readName_name, f.incidence]

private theorem pinSpec_tensor_name (v : W) (x : H.graph.Port v → Bits s) :
    (pinSpec H T).tensor (H.typeAt v) (name W v) (fun i => x ((H.num v).symm i)) = T v x := by
  exact atName _ v (readName_name H v) x
where
  atName (d : Bits (Nat.clog 2 (Fintype.card W))) (v : W) (h : readName H d = v)
      (x : H.graph.Port v → Bits s) :
      (pinSpec H T).tensor (H.typeAt v) d (fun i => x ((H.num v).symm i)) = T v x := by
    subst v
    simp [pinSpec]
    apply congrArg (T _)
    funext p
    exact congrArg x ((H.num _).symm_apply_apply p)

private theorem eval_pinSpec_self : eval H (pinSpec H T).compiled =
    H.graph.contraction (A := fun _ => Bits s) T := by
  have valid (d : W → Bits (Nat.clog 2 (Fintype.card W))) :
      (pinSpec H T).Valid (view H) d ↔ d = name W := by
    rw [valid_iff_iso]
    constructor
    · rintro ⟨f,hf⟩
      obtain rfl : f = .refl H := Subsingleton.elim _ _
      exact funext hf
    · rintro rfl
      exact ⟨.refl H, fun _ => rfl⟩
  unfold eval
  rw [Spec.contraction_compiled]
  simp only [valid, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold Spec.decoratedContraction
  congr 1
  exact funext fun v => funext fun x => pinSpec_tensor_name H T v x

/-- In the sum over spherical map classes, only the prescribed map contributes.
Its unique valid decoration evaluates the original named contraction. -/
theorem Z_pinSpec [DecidableEq D] {N : ℕ} (hN : Fintype.card W ≤ N) (hs : H.Spherical) :
    Z N _ (pinSpec H T).compiled = H.graph.contraction (A := fun _ => Bits s) T := by
  classical
  let c := H.toClass hN hs
  unfold Z
  rw [Finset.sum_eq_single c]
  · change classEval (Quotient.mk _ (H.toRep hN hs)) _ = _
    rw [classEval_mk, ← eval_iso (H.toRepIso hN hs)]
    exact eval_pinSpec_self H T
  · intro a _ hne
    rw [classEval_out]
    unfold eval
    rw [Spec.contraction_compiled]
    apply Finset.sum_eq_zero
    intro d _
    apply ite_eq_right_iff.mpr
    intro hv
    exfalso
    obtain ⟨f,_⟩ := (valid_iff_iso H T _ _).mp hv
    apply hne
    rw [← Quotient.out_eq a]
    exact (MapClass.eq_iff_iso a.out _).mpr ⟨f.trans (H.toRepIso hN hs)⟩
  · simp

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementSmallIso.lean
section

/-! # Recovering the smaller decorated map up to rooted isomorphism

Changing the names of the occurrences preserves every tag, including the
chosen list index. The isomorphism uses the actual internal and exterior
wire bijections of the tree decoder.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementTemplate

variable {J I O : Type} {T : J → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]
  {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {H : RootedMap V E}
  {slot : Numbering T} {z : V → RoleLabel T} {patchId : J → I}
  {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (hv : ∀ v, VertexTest T (actualSlots H) slot z v)
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

/-- Transport an object in any template family along equality of its tag. -/
def atTag (F : J → Type) {j k : J} (eq : j = k) : F j ≃ F k := Equiv.cast (congrArg F eq)

private theorem pack_atTag (F : J → Type) {j k : J} (eq : j = k) (v : F j) :
    (⟨k,atTag F eq v⟩ : Σ j,F j) = ⟨j,v⟩ := by subst k; rfl

variable (tag : O ↪ J) (C : StubPairing (fun i => (T (tag i)).Stub))
  (occ : Copies (T := T) z ≃ O) (tagEq : ∀ c, c.1 = tag (occ c))
  (extWire : OutsideEdge hv ≃ C.Wire)

/-- Preservation of the paired cuts retains the endpoint occurrence and its
old stub after changing the role and wire coordinates by tag equality. -/
abbrev Paired : Prop := ∀ (e : OutsideEdge hv) b,
  Equiv.sigmaCongr occ (fun c => atTag (fun j => (T j).Stub) (tagEq c)) (endsEquiv hv he (e,b)) =
    C.ends (extWire e,b)

variable (paired : Paired hv he tag C occ tagEq extWire)

/-- Re-index all the decoded pieces by any occurrence coordinates bearing
the same template tags and paired exterior ends. -/
def assemblyChange :
    StubPairing.AssemblyIso (decodedPairing hv he) C (treePiece (T := T) (z := z)) (Forward.pieces tag) where
  occ := occ
  vertex c := atTag (fun j => (T j).Role) (tagEq c)
  wire c := atTag (fun j => (T j).Wire) (tagEq c)
  stub c := atTag (fun j => (T j).Stub) (tagEq c)
  outsideWire := extWire
  incidence c e b := by
    have aux {j k : J} (h : j = k) (e : (T j).Wire) (b : Bool) :
        atTag (fun j => (T j).Role) h ((T j).graph.vertex e b) =
          (T k).graph.vertex (atTag (fun j => (T j).Wire) h e) b := by subst k; rfl
    exact aux (tagEq c) e b
  attach c s := by
    have aux {j k : J} (h : j = k) (s : (T j).Stub) :
        atTag (fun j => (T j).Role) h ((T j).attach s) =
          (T k).attach (atTag (fun j => (T j).Stub) h s) := by subst k; rfl
    exact aux (tagEq c) s
  ends := paired

local notation "changeMap" => assemblyChange hv he tag C occ tagEq extWire paired

/-- The actual smaller vertex goes to its role in the matching occurrence. -/
def smallVertices : V ≃ StubPairing.Vertex (Forward.pieces (T := T) tag) :=
  (vertexEquiv hv he).trans (changeMap).vertices

/-- All internal wires keep their wire role, and all exterior wires map by
the prescribed bijection of the two sets of cut edges. -/
def smallEdges : E ≃ C.Edge (Forward.pieces (T := T) tag) := (decodedEdge hv he).trans (changeMap).edges

local notation "sv" => smallVertices hv he tag C occ tagEq extWire paired
local notation "se" => smallEdges hv he tag C occ tagEq extWire paired

theorem smallLabel (v : V) : Forward.label tag (sv v) = z v :=
  (pack_atTag (fun i => (T i).Role) (tagEq (vertexEquiv hv he v).1) _).trans (vertexEquiv_role hv he v)

theorem smallIncidence (e : E) (b : Bool) :
    sv (H.graph.vertex e b) = (Forward.graph tag C).vertex (se e) b :=
  (congrArg (changeMap).vertices (decoded_incidence hv he e b)).trans ((changeMap).map_incidence _ _)

theorem smallEnd (e : E) (b : Bool) : Forward.namedEnd tag C (se e,b) = readEnd hv e b := by
  obtain ⟨(q|q),rfl⟩ := (edgePartition hv).surjective e
  · have hw : decodedEdge hv he (edgePartition hv (.inl q)) = Sum.inl q :=
      congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he)) ((edgePartition hv).symm_apply_apply (.inl q))
    change Forward.namedEnd tag C ((changeMap).edges (decodedEdge hv he _),b) = readEnd hv q.val b
    rw [hw, readEnd_stub hv he q b]
    apply congrArg Sum.inr
    change Forward.liftTag tag (fun j => (T j).Stub) (C.ends (extWire q,b)) = _
    rw [← paired q b]
    exact pack_atTag (fun i => (T i).Stub) (tagEq (endsEquiv hv he (q,b)).1) _
  · have hw : decodedEdge hv he (edgePartition hv (.inr q)) = Sum.inr (wireEquiv hv he q) :=
      congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he)) ((edgePartition hv).symm_apply_apply (.inr q))
    change Forward.namedEnd tag C ((changeMap).edges (decodedEdge hv he _),b) = readEnd hv q.val b
    rw [hw, readEnd_wire hv he q b]
    exact congrArg (fun x => Sum.inl (x,b)) (pack_atTag (fun i => (T i).Wire) (tagEq (wireEquiv hv he q).1) _)

variable [Fintype O] [DecidableEq (StubPairing.Vertex (Forward.pieces (T := T) tag))]
  (H' : RootedMap (StubPairing.Vertex (Forward.pieces (T := T) tag)) (C.Edge (Forward.pieces tag)))
  (src : H'.graph = Forward.graph tag C) (marked : RoleLabel T → Prop)
  (root : ∀ v, marked (z v) ↔ v = H.root)
  (root' : ∀ v, marked (Forward.label tag v) ↔ v = H'.root)
  (ports : ∀ e b, H'.portNumber e b = (endNumber slot (Forward.namedEnd tag C (e,b))).val)

/-- The forward replacement constructed on the recovered occurrences is
isomorphic to the smaller input, preserving the record, list position, and
role at each original vertex. -/
def smallIso : H.Iso H' where
  vertex := sv
  edge := se
  incidence e b := by rw [src]; exact smallIncidence hv he tag C occ tagEq extWire paired e b
  root := (root' _).mp ((smallLabel hv he tag C occ tagEq extWire paired H.root).symm ▸ (root _).mpr rfl)
  number e b := by
    rw [ports,smallEnd hv he tag C occ tagEq extWire paired]
    exact (congrArg Fin.val (number_readEnd hv e b)).symm

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/TrivalentContour.lean
section

/-! # The oriented disk boundary of a trivalent tensor tree

A turn visits output, left input, and right input in that order. Crossing an
internal edge before turning visits the left subtree before the right one.
The root output and the leaf inputs are the unpaired darts of this walk.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarPatch.TrivalentTree

open Equiv HyperbolicObstruction.PictureSwitch
open scoped Classical

variable {F V D : Type*} {d : V → ℕ} {q : ℕ}

/-- Progress to the next slot in the positive rotation. -/
def positivePosition : Perm (Option Bool) where
  toFun | none => some false | some false => some true | some true => none
  invFun | none => some true | some false => none | some true => some false
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

/-- Vertex rotation on the actual internal ports and stubs. -/
def positiveTurn (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) : Perm t.TreeEnd :=
  (t.treeEndEquiv h).trans (((Equiv.refl t.Role).prodCongr positivePosition).trans (t.treeEndEquiv h).symm)

/-- Crossing a retained wire interchanges its two darts and fixes the stubs. -/
def internalPairing (t : TrivalentTree F d q) : Perm t.TreeEnd where
  toFun | .inl (w,b) => .inl (w,!b) | .inr s => .inr s
  invFun | .inl (w,b) => .inl (w,!b) | .inr s => .inr s
  left_inv := by rintro (⟨w, _ | _⟩ | s) <;> rfl
  right_inv := by rintro (⟨w, _ | _⟩ | s) <;> rfl

/-- At a stub the walk turns, while at an internal port it first crosses the wire. -/
def diskTurn (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) : Perm t.TreeEnd :=
  t.positiveTurn h * t.internalPairing

private abbrev Slots (D : Type*) := List Bool → Option Bool → D

private def descend (f : Slots D) (b : Bool) : Slots D := fun p => f (b :: p)

/-- Visit both input slots, traversing each child before returning through the output. -/
private def body : {q : ℕ} → TrivalentTree F d q → Slots D → List D
  | _, .port _, _ => []
  | _, .branch _ l r, f =>
    f [] (some false) :: (body l (descend f false) ++
      f [] (some true) :: (body r (descend f true) ++ [f [] none]))

private def atEnd (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) : Slots t.TreeEnd :=
  fun p pos => if hp : p ∈ t.branchAddresses then (t.treeEndEquiv h).symm (⟨p,hp⟩,pos) else .inr none

private theorem atEnd_valid (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (a : Option Bool) :
    t.atEnd h p.val a = (t.treeEndEquiv h).symm (p,a) := by simp [atEnd,p.property]

private theorem pair_pos (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∈ t.branchAddresses) :
    t.internalPairing (t.atEnd h p.val (some b)) = t.atEnd h (p.val ++ [b]) none := by
  simp only [atEnd, p.property, hc, ↓reduceDIte, treeEndEquiv]
  simp [openOutputEnd,openChildEnd,hc,internalPairing]

private theorem pair_leaf (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∉ t.branchAddresses) :
    t.internalPairing (t.atEnd h p.val (some b)) = t.atEnd h p.val (some b) := by
  simp only [atEnd, p.property, ↓reduceDIte, treeEndEquiv]
  simp [openChildEnd,hc,internalPairing]

private theorem turn_pos (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : List Bool) (hp : p ∈ t.branchAddresses) (a : Option Bool) :
    t.positiveTurn h (t.atEnd h p a) = t.atEnd h p (positivePosition a) := by
  simp [atEnd,hp,positiveTurn]

private theorem pair_root (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    t.internalPairing (t.atEnd h [] none) = t.atEnd h [] none := by
  simp [atEnd,h,treeEndEquiv,openOutputEnd,internalPairing]

private theorem body_length (t : TrivalentTree F d q) (f : Slots D) :
    (body t f).length = 3*t.vertices := by
  induction t generalizing f with
  | port => rfl
  | branch B l r il ir =>
    simp only [body, List.length_cons, List.length_append,List.length_nil,il,ir,vertices]
    omega

private theorem mem_body (t : TrivalentTree F d q) (f : Slots D)
    (p : List Bool) (hp : p ∈ t.branchAddresses) (a : Option Bool) : f p a ∈ body t f := by
  induction t generalizing f p with
  | port => simp [branchAddresses] at hp
  | branch B l r il ir =>
    cases p with
    | nil => rcases a with _ | (_ | _) <;> simp [body]
    | cons b p =>
      cases b
      · have h := il (descend f false) p ((left_mem_branchAddresses ..).mp hp)
        simp only [descend] at h
        simp [body,h]
      · have h := ir (descend f true) p ((right_mem_branchAddresses ..).mp hp)
        simp only [descend] at h
        simp [body,h]

/-- The port list begins at the distinguished output. -/
def diskWalk : {q : ℕ} → (t : TrivalentTree F d q) → [] ∈ t.branchAddresses → List t.TreeEnd
  | _, .port _, h => False.elim (by simp [branchAddresses] at h)
  | _, .branch B l r, h =>
    let f := (branch B l r).atEnd h
    f [] none :: f [] (some false) :: (body l (descend f false) ++
      f [] (some true) :: body r (descend f true))

private theorem body_perm_walk (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    (body t (t.atEnd h)).Perm (diskWalk t h) := by
  cases t with
  | port => simp [branchAddresses] at h
  | branch B l r =>
    unfold body diskWalk
    simp only [← List.cons_append,← List.append_assoc]
    exact List.perm_append_singleton ..

theorem diskWalk_all (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) (e : t.TreeEnd) :
    e ∈ diskWalk t h := by
  let p := t.treeEndEquiv h e
  have he := mem_body t (t.atEnd h) p.1.val p.1.property p.2
  rw [atEnd_valid] at he
  exact (body_perm_walk t h).mem_iff.mp (by simpa [p] using he)

theorem diskWalk_nodup (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    (diskWalk t h).Nodup := by
  have hl := (body_perm_walk t h).length_eq
  rw [body_length] at hl
  have hc := Fintype.card_congr (t.treeEndEquiv h)
  rw [Fintype.card_prod,card_role,Fintype.card_option,Fintype.card_bool] at hc
  classical
  refine Multiset.coe_nodup.mp ((Multiset.toFinset_card_eq_card_iff_nodup
    (m := ((diskWalk t h : List t.TreeEnd) : Multiset t.TreeEnd))).mp ?_)
  change (diskWalk t h).toFinset.card = (diskWalk t h).length
  have he : (diskWalk t h).toFinset = Finset.univ := by ext; simp [diskWalk_all]
  rw [he,Finset.card_univ,hc,← hl]; omega

/-- `Run f a xs b` visits the entries of `xs` in order, starting at `a`, and ends
one step beyond the final entry at `b`. -/
private inductive Run (f : D → D) : D → List D → D → Prop
  | nil (a : D) : Run f a [] a
  | cons {a b : D} {xs : List D} : Run f (f a) xs b → Run f a (a :: xs) b

private theorem Run.append {f : D → D} {a b c : D} {xs ys : List D}
    (hx : Run f a xs b) (hy : Run f b ys c) : Run f a (xs ++ ys) c := by
  induction hx with
  | nil => exact hy
  | cons _ ih => exact .cons (ih hy)

private theorem Run.one {f : D → D} {a b : D} (h : f a = b) : Run f a [a] b :=
  h ▸ Run.cons (Run.nil _)

private theorem Run.get_next {f : D → D} {a b : D} {xs : List D} (r : Run f a xs b) :
    ∀ i (hi : i < xs.length), f xs[i] = (xs ++ [b])[i+1]'(by simp; omega) := by
  induction r with
  | nil => simp
  | @cons a b xs h ih =>
    intro i hi
    cases i with
    | zero =>
      cases h <;> rfl
    | succ i =>
      exact ih i (by simpa using hi)

private theorem Run.boundary [DecidableEq D] {f : Perm D} {a : D} {xs : List D}
    (r : Run f a xs a) (hn : xs.Nodup) : IsBoundary f xs := by
  refine ⟨hn, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.formPerm_apply_getElem xs hn i hi]
  have h := r.get_next i hi
  by_cases hlt : i+1 < xs.length
  · simpa only [Nat.mod_eq_of_lt hlt,List.getElem_append_left hlt] using h
  · have he : i+1 = xs.length := by omega
    rw [List.getElem_concat_length he] at h
    have hhead : xs[0]'(by omega) = a := by
      cases r with
      | nil => simp at hi
      | cons => rfl
    simpa only [he,Nat.mod_self,hhead] using h

private theorem pair_return (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∈ t.branchAddresses) :
    t.internalPairing (t.atEnd h (p.val ++ [b]) none) = t.atEnd h p.val (some b) := by
  rw [← t.pair_pos h p b hc]
  generalize t.atEnd h p.val (some b) = e
  rcases e with ⟨w, _ | _⟩ | s <;> rfl

private def subslots (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) (p : List Bool) :
    Slots t.TreeEnd := fun a => t.atEnd h (p ++ a)

private theorem descend_subslots (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) (p) (b) :
    descend (t.subslots h p) b = t.subslots h (p ++ [b]) := by
  funext a
  simp [descend,subslots]

private theorem child_run (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) {i : ℕ}
    (u : TrivalentTree F d i) (p : t.Role) (b : Bool)
    (hs : ∀ a, (p.val ++ [b]) ++ a ∈ t.branchAddresses ↔ a ∈ u.branchAddresses) :
    Run (t.diskTurn h) (t.atEnd h p.val (some b))
      (t.atEnd h p.val (some b) :: body u (t.subslots h (p.val ++ [b])))
      (t.atEnd h p.val (positivePosition (some b))) := by
  induction u generalizing p b with
  | port v =>
    apply Run.one
    have hn : p.val ++ [b] ∉ t.branchAddresses := by simpa [branchAddresses] using hs []
    exact (congrArg (t.positiveTurn h) (t.pair_leaf h p b hn)).trans
      (t.turn_pos h p.val p.property (some b))
  | branch B l r il ir =>
    have hn : p.val ++ [b] ∈ t.branchAddresses := by simpa using (hs []).mpr (nil_mem_branchAddresses ..)
    let child : t.Role := ⟨p.val ++ [b],hn⟩
    have descend_left := il child false (fun a => by
      change ((p.val ++ [b]) ++ [false]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (false :: a)).trans (left_mem_branchAddresses ..))
    have descend_right := ir child true (fun a => by
      change ((p.val ++ [b]) ++ [true]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (true :: a)).trans (right_mem_branchAddresses ..))
    have enter : t.diskTurn h (t.atEnd h p.val (some b)) = t.atEnd h child.val (some false) :=
      (congrArg (t.positiveTurn h) (t.pair_pos h p b hn)).trans (t.turn_pos h _ hn none)
    have leave : t.diskTurn h (t.atEnd h child.val none) =
        t.atEnd h p.val (positivePosition (some b)) :=
      (congrArg (t.positiveTurn h) (t.pair_return h p b hn)).trans (t.turn_pos h _ p.property _)
    apply Run.cons
    rw [enter]
    simp only [body, descend_subslots]
    simpa [positivePosition,subslots, child, List.append_assoc] using
      (descend_left.append (descend_right.append (Run.one leave)))

private theorem diskWalk_run (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    Run (t.diskTurn h) (t.atEnd h [] none) (diskWalk t h) (t.atEnd h [] none) := by
  cases t with
  | port => simp [branchAddresses] at h
  | branch B l r =>
    let t := branch B l r
    let root : t.Role := ⟨[],h⟩
    have left := t.child_run h l root false (fun a => left_mem_branchAddresses ..)
    have right := t.child_run h r root true (fun a => right_mem_branchAddresses ..)
    apply Run.cons
    have he : t.diskTurn h (t.atEnd h [] none) = t.atEnd h [] (some false) :=
      (congrArg (t.positiveTurn h) (t.pair_root h)).trans (t.turn_pos h [] h none)
    rw [he]
    change Run (t.diskTurn h) (t.atEnd h [] (some false))
      (t.atEnd h [] (some false) :: (body l (t.subslots h [false]) ++
        t.atEnd h [] (some true) :: body r (t.subslots h [true]))) (t.atEnd h [] none)
    simpa [positivePosition,root] using left.append right

/-- The literal port walk is the positive boundary of the vertex disks and all
internal tree bands. Every port occurs exactly once, including external stubs. -/
theorem diskWalk_isBoundary (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    IsBoundary (t.diskTurn h) (diskWalk t h) :=
  (t.diskWalk_run h).boundary (t.diskWalk_nodup h)

/-- Read only the unpaired darts of the disk, retaining each named stub. -/
def readStub (t : TrivalentTree F d q) : t.TreeEnd → Option t.Stub
  | .inl _ => none
  | .inr s => some s

private def stubPath (t : TrivalentTree F d q) (e : t.TreeEnd) : Option (Option (List Bool)) :=
  (t.readStub e).map (Option.map Subtype.val)

private theorem read_child_leaf (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∉ t.branchAddresses) :
    t.stubPath (t.atEnd h p.val (some b)) = some (some (p.val ++ [b])) := by
  simp [stubPath,atEnd,p.property,treeEndEquiv,openChildEnd,hc,readStub]

private theorem skip_child (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∈ t.branchAddresses) :
    t.stubPath (t.atEnd h p.val (some b)) = none ∧
    t.stubPath (t.atEnd h (p.val ++ [b]) none) = none := by
  simp [stubPath,atEnd,p.property,treeEndEquiv,openChildEnd,openOutputEnd,hc,readStub]

private theorem child_stubs (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) {i : ℕ}
    (u : TrivalentTree F d i) (p : t.Role) (b : Bool)
    (hs : ∀ a, (p.val ++ [b]) ++ a ∈ t.branchAddresses ↔ a ∈ u.branchAddresses) :
    (t.atEnd h p.val (some b) :: body u (t.subslots h (p.val ++ [b]))).filterMap t.stubPath =
      u.leafPaths.map (fun a => some ((p.val ++ [b]) ++ a)) := by
  induction u generalizing p b with
  | port v =>
    have hn : p.val ++ [b] ∉ t.branchAddresses := by simpa [branchAddresses] using hs []
    simp [body,leafPaths,t.read_child_leaf h p b hn]
  | branch B l r il ir =>
    have hn : p.val ++ [b] ∈ t.branchAddresses := by simpa using (hs []).mpr (nil_mem_branchAddresses ..)
    let child : t.Role := ⟨p.val ++ [b],hn⟩
    have left := il child false (fun a => by
      change ((p.val ++ [b]) ++ [false]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (false :: a)).trans (left_mem_branchAddresses ..))
    have right := ir child true (fun a => by
      change ((p.val ++ [b]) ++ [true]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (true :: a)).trans (right_mem_branchAddresses ..))
    have he := t.skip_child h p b hn
    rw [List.filterMap_cons, he.1]
    simp only [body,descend_subslots]
    have join (a z o : t.TreeEnd) (ls rs : List t.TreeEnd) :
        a :: (ls ++ z :: (rs ++ [o])) = ((a :: ls) ++ (z :: rs)) ++ [o] := by simp
    rw [join,List.filterMap_append,List.filterMap_append]
    have sub_empty (pos : Option Bool) : t.subslots h (p.val ++ [b]) [] pos = t.atEnd h child.val pos := by simp [subslots,child]
    simp only [sub_empty]
    change (t.atEnd h child.val (some false) :: body l (t.subslots h (child.val ++ [false]))).filterMap t.stubPath ++
      (t.atEnd h child.val (some true) :: body r (t.subslots h (child.val ++ [true]))).filterMap t.stubPath ++
      [t.atEnd h (p.val ++ [b]) none].filterMap t.stubPath = _
    rw [left,right]
    simp [he.2,leafPaths,Function.comp_def,child]

/-- The stubs as encountered on the positive boundary, based at the output. -/
theorem diskWalk_stubs (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    (t.diskWalk h).filterMap t.readStub = none :: t.leafPaths.attach.map some := by
  apply List.map_injective_iff.mpr (Option.map_injective Subtype.val_injective)
  rw [List.map_filterMap]
  change (t.diskWalk h).filterMap t.stubPath = _
  cases t with
  | port => simp [branchAddresses] at h
  | branch B l r =>
    let t := branch B l r
    let root : t.Role := ⟨[],h⟩
    have left := t.child_stubs h l root false (fun a => left_mem_branchAddresses ..)
    have right := t.child_stubs h r root true (fun a => right_mem_branchAddresses ..)
    have he : t.stubPath (t.atEnd h [] none) = some none := by
      simp [stubPath,atEnd,treeEndEquiv,openOutputEnd,readStub]
    change (t.atEnd h [] none :: ((t.atEnd h root.val (some false) ::
      body l (t.subslots h (root.val ++ [false]))) ++ (t.atEnd h root.val (some true) ::
      body r (t.subslots h (root.val ++ [true]))))).filterMap t.stubPath = _
    rw [List.filterMap_cons,he,List.filterMap_append,left,right]
    simp [root,leafPaths,Function.comp_def]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/TrivalentNamedContour.lean
section

/-! # Boundary names and numbered turns of a trivalent replacement

The names on the disk walk occur in the prescribed boundary order. Numbering
the slots as output, left, right identifies the disk's positive vertex rotation
with addition of one modulo three.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
namespace PlanarPatch.TrivalentTree

variable {K V S : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
    (h : [] ∈ t.branchAddresses)

/-- Reading the external stubs on the disk, in order, recovers their original names. -/
theorem diskWalk_namedStubs (out : V) (nd : (out :: t.labels).Nodup)
    (all : ∀ v, v ∈ out :: t.labels) :
    ((t.diskWalk h).filterMap t.readStub).map (t.stubNames out nd all) = out :: t.labels := by
  rw [diskWalk_stubs, List.map_cons, stubNames_output, List.map_map, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < t.leafPaths.length := t.leafPaths_length ▸ hj
    let k : Fin t.leafPaths.length := ⟨i, hi'⟩
    have ht : t.leafPaths.attach[i]'(by simpa using hi') =
        (t.leafPaths_nodup.getEquiv t.leafPaths) k := by
      apply Subtype.ext
      simp [k]
    simp only [List.getElem_map, Function.comp_apply, ht, stubNames_input, leafName, leafSlot,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl

include h in
/-- The parent wire belongs to its nonroot child, and the root supplies the one extra role. -/
theorem card_internalWire_add_one : Fintype.card t.InternalWire + 1 = Fintype.card t.Role := by
  let r : t.Role := ⟨[],h⟩
  have hc := Fintype.card_congr (t.rootedTreeData h).edge
  have hn : Nonempty t.Role := ⟨r⟩
  have hp := Fintype.card_pos_iff.mpr hn
  change Fintype.card {v : t.Role // v ≠ r} = Fintype.card t.InternalWire at hc
  rw [Fintype.card_subtype_compl] at hc
  simp only [Fintype.card_unique] at hc
  omega

/-- Interpret an incident port carrying its original boundary name as an actual tree dart. -/
def namedDartEquiv (e : S ≃ t.Stub) (v : t.Role) :
    t.internalGraph.Port v ⊕ {s : S // t.attach h (e s) = v} ≃
      {a : t.TreeEnd // t.endOwner h a = v} :=
  (Equiv.sumCongr (Equiv.refl _) (e.subtypeEquiv (fun _ => Iff.rfl))).trans (t.openDartEquiv h v)

theorem namedSlotEquiv_apply (e : S ≃ t.Stub) (v : t.Role)
    (p : t.internalGraph.Port v ⊕ {s : S // t.attach h (e s) = v}) :
    t.namedSlotEquiv h e v p = slotOfPosition (t.endPosition h (t.namedDartEquiv h e v p).val) := rfl

private theorem slotOfPosition_positive (a : Option Bool) :
    slotOfPosition (positivePosition a) = finRotate 3 (slotOfPosition a) := by
  rcases a with _ | (_ | _) <;> decide

/-- The physical turn from a named port is the port with the next number in cyclic order. -/
theorem positiveTurn_namedSlot (e : S ≃ t.Stub) (v : t.Role) (i : Fin 3) :
    t.positiveTurn h ((t.namedDartEquiv h e v) ((t.namedSlotEquiv h e v).symm i)).val =
      ((t.namedDartEquiv h e v) ((t.namedSlotEquiv h e v).symm (finRotate 3 i))).val := by
  let a (j : Fin 3) := (t.namedDartEquiv h e v) ((t.namedSlotEquiv h e v).symm j)
  have hpos (j : Fin 3) : slotOfPosition (t.endPosition h (a j).val) = j :=
    (t.namedSlotEquiv h e v).apply_symm_apply j
  apply (t.treeEndEquiv h).injective
  change t.treeEndEquiv h ((t.positiveTurn h) (a i).val) = t.treeEndEquiv h (a (finRotate 3 i)).val
  simp only [positiveTurn, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply]
  apply Prod.ext
  · exact (a i).property.trans (a _).property.symm
  · apply slotOfPosition.injective
    change slotOfPosition (positivePosition (t.endPosition h (a i).val)) =
      slotOfPosition (t.endPosition h (a (finRotate 3 i)).val)
    rw [slotOfPosition_positive, hpos, hpos]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/TrivalentOpenNetwork.lean
section

/-! # The open tensor network of a trivalent tree

Slots zero, one, and two read the output, left input, and right input of the
original coefficient tensor. Interior edges share a padded alphabet. Each
external stub may have its own alphabet and supplies its index via `read`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PlanarPatch.TrivalentTree

open PortGraph

variable {V K : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
variable (h : [] ∈ t.branchAddresses) (D : ℕ) {A : t.Stub → Type}
variable (read : (s : t.Stub) → A s → ℕ)

/-- Natural indices on the three ordered slots of one actual table. -/
def localCoordinate (v : t.Role) (a : t.internalGraph.Port v → Fin D)
    (s : (e : {s : t.Stub // t.attach h s = v}) → A e.val) (i : Fin 3) : ℕ :=
  Sum.elim (fun p => (a p).val) (fun p => read p.val (s p)) ((t.openSlotEquiv h v).symm i)

/-- The original tensor zero-extended to arbitrary slot indices. -/
def slotTensor [CommSemiring K] (v : t.Role) (z : Fin 3 → ℕ) : K :=
  (t.branchAt v).paddedCoeff (z 0) (z 1) (z 2)

/-- A genuine open network with the incidence graph and local order of the tree. -/
def openNetwork [CommSemiring K] : OpenNetwork t.Stub A K where
  Vertex := t.Role
  Wire := t.InternalWire
  graph := t.internalGraph
  Index _ := Fin D
  attach := t.attach h
  table v a s := t.slotTensor v (t.localCoordinate h D read v a s)

private def globalRead (y : t.InternalWire → Fin D) (z : (s : t.Stub) → A s) : t.TreeEnd → ℕ
  | .inl (w,_) => (y w).val
  | .inr s => read s (z s)

private theorem localCoordinate_end (v : t.Role) (e : t.TreeEnd) (he : t.endOwner h e = v)
    (y : t.InternalWire → Fin D) (z : (s : t.Stub) → A s) :
    t.localCoordinate h D read v (t.internalGraph.atVertex y v) (fun p => z p.val)
      (slotOfPosition (t.endPosition h e)) = t.globalRead D read y z e := by
  let p := (t.openDartEquiv h v).symm ⟨e,he⟩
  have hp : t.openSlotEquiv h v p = slotOfPosition (t.endPosition h e) := by
    rw [openSlotEquiv_apply, Equiv.apply_symm_apply]
  rw [← hp, localCoordinate, Equiv.symm_apply_apply]
  cases e with
  | inl => rfl
  | inr => rfl

private theorem localCoordinate_eq_fixedRead (v : t.Role) (x : ∀ v, Fin (d v)) (c : Fin q)
    (y : t.InternalWire → Fin D) (z : (s : t.Stub) → A s)
    (hout : read none (z none) = c.val)
    (hleaf : ∀ p : t.Leaf, read (some p) (z (some p)) = t.leafRead x p.val)
    (pos : Option Bool) :
    t.localCoordinate h D read v (t.internalGraph.atVertex y v) (fun p => z p.val)
      (slotOfPosition pos) =
      t.fixedRead x c y (match pos with | none => v.val | some b => v.val ++ [b]) := by
  cases pos with
  | none =>
    have he := t.localCoordinate_end h D read v (t.openOutputEnd v) (t.owner_openOutputEnd h v) y z
    rw [position_openOutputEnd] at he
    rw [he]
    by_cases hv : v.val = []
    · simp [openOutputEnd, fixedRead, hv, globalRead, hout]
    · simp [openOutputEnd, fixedRead, hv, globalRead, v.property]
  | some b =>
    have he := t.localCoordinate_end h D read v (t.openChildEnd v b) (t.owner_openChildEnd h v b) y z
    rw [position_openChildEnd] at he
    rw [he]
    by_cases hv : v.val ++ [b] ∈ t.branchAddresses
    · simp [openChildEnd, fixedRead, hv, globalRead]
    · simp [openChildEnd, fixedRead, hv, globalRead, hleaf]

/-- Direct expansion of the open network as a sum of products over shared wires. -/
theorem openNetwork_expansion [CommSemiring K] (x : ∀ v, Fin (d v)) (c : Fin q)
    (z : (s : t.Stub) → A s) (hout : read none (z none) = c.val)
    (hleaf : ∀ p : t.Leaf, read (some p) (z (some p)) = t.leafRead x p.val) :
    (t.openNetwork h D read).eval z = ∑ y : t.InternalWire → Fin D, ∏ v : t.Role,
      (t.branchAt v).paddedCoeff (t.fixedRead x c y v.val)
        (t.fixedRead x c y (v.val ++ [false])) (t.fixedRead x c y (v.val ++ [true])) := by
  unfold OpenNetwork.eval
  refine Finset.sum_congr ?_ ?_
  · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

  intro y _
  apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
  intro v _
  simp only [openNetwork, slotTensor]
  congr 1
  · exact t.localCoordinate_eq_fixedRead h D read v x c y z hout hleaf none
  · exact t.localCoordinate_eq_fixedRead h D read v x c y z hout hleaf (some false)
  · exact t.localCoordinate_eq_fixedRead h D read v x c y z hout hleaf (some true)

/-- Contracting the actual graph with its root and leaf stubs fixed computes the tree. -/
theorem eval_openNetwork [CommSemiring K] (hb : t.Bounded D) (x : ∀ v, Fin (d v)) (c : Fin q)
    (z : (s : t.Stub) → A s) (hout : read none (z none) = c.val)
    (hleaf : ∀ p : t.Leaf, read (some p) (z (some p)) = t.leafRead x p.val) :
    (t.openNetwork h D read).eval z = t.eval x c :=
  (t.openNetwork_expansion h D read x c z hout hleaf).trans (t.eval_eq_sum_internal hb h x c).symm

section Formula

variable {F I : Type*} [Field F]

/-- Every in-range coefficient at an internal address is an actual tree entry. -/
theorem exists_entry_at (u : TrivalentTree K d q) (v : u.Role)
    (a : Fin (u.branchAt v).q) (b : Fin (u.branchAt v).i) (c : Fin (u.branchAt v).j) :
    ∃ e : u.Entry, u.entry e = (u.branchAt v).coeff a b c := by
  induction u with
  | port => exact False.elim (Finset.notMem_empty _ v.property)
  | branch B l r hl hr =>
    obtain ⟨_ | (v | v), rfl⟩ := (branchRoleEquiv B l r).symm.surjective v
    · exact ⟨.inl (a,b,c), rfl⟩
    · obtain ⟨e,he⟩ := hl v a b c
      exact ⟨.inr (.inl e), he⟩
    · obtain ⟨e,he⟩ := hr v a b c
      exact ⟨.inr (.inr e), he⟩

/-- Every padded table entry is zero or an original tree entry. -/
theorem slotTensor_eq_zero_or_entry [CommSemiring K] (v : t.Role) (z : Fin 3 → ℕ) :
    t.slotTensor v z = 0 ∨ ∃ e : t.Entry, t.slotTensor v z = t.entry e := by
  unfold slotTensor BranchData.paddedCoeff
  split_ifs with ha hb hc
  · obtain ⟨e,he⟩ := t.exists_entry_at v ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,hc⟩
    exact .inr ⟨e, he.symm⟩
  all_goals exact .inl rfl

/-- Padding at the three ports preserves the common formula bound. -/
theorem hasFormula_slotTensor (u : TrivalentTree (MvPolynomial I F) d q) {W : ℕ}
    (hW : 1 ≤ W) (hf : u.FormulaBound W) (v : u.Role) (z : Fin 3 → ℕ) :
    HasFormula W (u.slotTensor v z) := by
  obtain hz | ⟨e,he⟩ := u.slotTensor_eq_zero_or_entry v z
  · rw [hz]
    simpa using (HasFormula.const (I := I) (0 : F)).mono hW
  · exact he ▸ hf e

end Formula

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/TrivalentNamedNetwork.lean
section

/-! # Boundary names and external widths in a trivalent replacement

The uniform table uses the padded internal width on every wire. A boundary
port keeps its original width by assigning zero to any entry outside that
range. On the original boundary assignments the network evaluates the tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PlanarPatch.TrivalentTree

open PortGraph

variable {K V S : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
variable (h : [] ∈ t.branchAddresses) (D U : ℕ) (e : S ≃ t.Stub)

/-- Local table in the three ordered slots, after renaming stubs and padding their indices. -/
def namedTable [CommSemiring K] : t.internalGraph.StubTable (t.attach h ∘ e) (Fin D) K :=
  fun v a s => if ∀ b, (s b).val < U then
    t.slotTensor v (fun i => Sum.elim (fun p => (a p).val) (fun b => (s b).val)
      ((t.namedSlotEquiv h e v).symm i)) else 0

/-- A nonzero table entry uses a legal value on every exterior port. -/
theorem namedTable_stub_lt [CommSemiring K] {v a s}
    (hn : t.namedTable h D U e v a s ≠ 0) (b) : (s b).val < U := by
  by_contra! hn'
  exact hn (ite_eq_right (fun hall => (hall b).not_ge hn'))

/-- One exterior index outside its original alphabet annihilates the entire open tensor. -/
theorem openValue_namedTable_zero [CommSemiring K] (z : S → Fin D) (b : S)
    (hb : U ≤ (z b).val) :
    t.internalGraph.openValue (t.attach h ∘ e) (t.namedTable h D U e) z = 0 := by
  unfold openValue
  apply Finset.sum_eq_zero
  intro y _
  let v := (t.attach h ∘ e) b
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  by_contra hn
  exact (t.namedTable_stub_lt h D U e hn ⟨b,rfl⟩).not_ge hb

/-- External zero padding preserves the formula bound on all entries. -/
theorem hasFormula_namedTable {F I : Type*} [Field F] (u : TrivalentTree (MvPolynomial I F) d q)
    (h : [] ∈ u.branchAddresses) (D U : ℕ) (e : S ≃ u.Stub) {W : ℕ}
    (hW : 1 ≤ W) (hf : u.FormulaBound W) (v a s) :
    HasFormula W (u.namedTable h D U e v a s) := by
  unfold namedTable
  split
  · exact u.hasFormula_slotTensor hW hf _ _
  · simpa using (HasFormula.const (I := I) (0 : F)).mono hW

/-- With legal exterior values, renaming the stubs preserves the open contraction. -/
theorem openValue_namedTable_eq_network [CommSemiring K] (z : S → Fin D) (hz : ∀ s, (z s).val < U) :
    t.internalGraph.openValue (t.attach h ∘ e) (t.namedTable h D U e) z =
      (t.openNetwork h D (A := fun _ => Fin D) (fun _ a => a.val)).eval (fun p => z (e.symm p)) := by
  unfold openValue OpenNetwork.eval
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro y _
  refine Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro v _
  have legal (b : {b // (t.attach h ∘ e) b = v}) : (z b.val).val < U := hz b.val
  simp only [namedTable, legal, implies_true, ite_true, openNetwork]
  change t.slotTensor v _ = t.slotTensor v _
  apply congrArg
  funext i
  simp only [localCoordinate, namedSlotEquiv, Equiv.symm_trans_apply,
    Equiv.sumCongr_symm]
  cases (t.openSlotEquiv h v).symm i <;> rfl

/-- The named, padded network evaluates the pruned tree on each assignment in
the original external width, including the value at its distinguished output. -/
theorem openValue_namedTable [CommSemiring K] (t : TrivalentTree K (fun _ : V => U) U)
    (h : [] ∈ t.branchAddresses) (D : ℕ) (hb : t.Bounded D) (out : V)
    (nd : (out :: t.labels).Nodup) (all : ∀ v, v ∈ out :: t.labels)
    (x : V → Fin U) (hd : U ≤ D) :
    t.internalGraph.openValue (t.attach h ∘ (t.stubNames out nd all).symm)
      (t.namedTable h D U (t.stubNames out nd all).symm) (fun v => (x v).castLE hd) =
      t.eval x (x out) := by
  refine (t.openValue_namedTable_eq_network h D U (t.stubNames out nd all).symm
    (fun v => (x v).castLE hd) (fun v => (x v).isLt)).trans ?_
  apply t.eval_openNetwork h D _ hb x (x out)
  · rfl
  · intro p
    exact (t.leafRead_eq_named x p).symm

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTriangleTable
import OAI.Geometry.HyperbolicGroups.BalancedGrouping
import Mathlib.GroupTheory.Perm.Fin
import OAI.Geometry.HyperbolicGroups.DipoleStepChain
import OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarReturnWord
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementNewWeightPadding
import OAI.Computability.QuantumFactoring.WordResize

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PlanarPatchRecord.lean
section

/-! # Canonical records of bounded, numbered old patches

A record lists the old vertex types and full certificates in name order.
An involution on the actual numbered darts represents internal mate pairs;
its fixed darts are the individually distinguished stubs. Each internal wire
is named by its outgoing dart, even at a loop.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph

/-- The numbered ports of a finite list of vertex types. -/
abbrev PatchDart {n : ℕ} (θ : Fin n → MapType) := Σ v, Fin (θ v).degree.val

def PatchDart.side {n : ℕ} {θ : Fin n → MapType} (p : PatchDart θ) : Bool :=
  (θ p.1).direction p.2

/-- The finite combinatorial part of an old patch record. Fixed darts are
stubs. Distinct darts paired by the involution must have opposite directions. -/
structure PatchShape (K : ℕ) where
  size : Fin (K+1)
  positive : 0 < size.val
  typeAt : Fin size.val → MapType
  opposite : Equiv.Perm (PatchDart typeAt)
  involutive : Function.Involutive opposite
  direction : ∀ p, opposite p ≠ p → (opposite p).side = !p.side

namespace PatchShape

variable {K : ℕ} (R : PatchShape K)
abbrev Vertex := Fin R.size.val
abbrev Dart := PatchDart R.typeAt
abbrev Stub := {p : R.Dart // R.opposite p = p}
/-- The tail of a nonfixed pair supplies a canonical internal wire name. -/
abbrev Wire := {p : R.Dart // R.opposite p ≠ p ∧ p.side = false}

def toPiece : OpenPiece R.Stub where
  Vertex := R.Vertex
  Edge := R.Wire
  graph := ⟨fun e => e.val.1, fun e => (R.opposite e.val).1⟩
  attach s := s.val.1

/-- Read a dart from its internal wire and side, or from its stub name. -/
def read : (R.Wire × Bool) ⊕ R.Stub → R.Dart
  | .inl (e,false) => e.val
  | .inl (e,true) => R.opposite e.val
  | .inr s => s.val

theorem read_bijective : Function.Bijective R.read := by
  have hn (e : R.Wire) : R.opposite (R.opposite e.val) ≠ R.opposite e.val := by
    rw [R.involutive]
    exact e.property.1.symm
  have ht (e : R.Wire) : (R.opposite e.val).side = true := by
    rw [R.direction _ e.property.1, e.property.2]
    rfl
  constructor
  · rintro (⟨e,(_|_)⟩|s) (⟨f,(_|_)⟩|t) h
    · exact congrArg (fun e : R.Wire => Sum.inl (e,false)) (Subtype.ext h)
    · exact False.elim (by have := congrArg PatchDart.side h; simp [read, ht, e.property.2] at this)
    · change e.val = t.val at h
      exact False.elim (e.property.1 (by rw [h, t.property]))
    · exact False.elim (by have := congrArg PatchDart.side h; simp [read, ht, f.property.2] at this)
    · exact congrArg (fun e : R.Wire => Sum.inl (e,true)) (Subtype.ext (R.opposite.injective h))
    · change R.opposite e.val = t.val at h
      exact False.elim (hn e (by rw [h, t.property]))
    · change s.val = f.val at h
      exact False.elim (f.property.1 (by rw [← h, s.property]))
    · change s.val = R.opposite f.val at h
      exact False.elim (hn f (by rw [← h, s.property]))
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro p
    by_cases hp : R.opposite p = p
    · exact ⟨.inr ⟨p,hp⟩,rfl⟩
    cases hs : p.side with
    | false => exact ⟨.inl (⟨p,hp,hs⟩,false),rfl⟩
    | true =>
      exact ⟨.inl (⟨R.opposite p, by rw [R.involutive]; exact Ne.symm hp,
        by rw [R.direction _ hp, hs]; rfl⟩,true),R.involutive _⟩

/-- Every port used when reassembling a piece is exactly one original
numbered port; neither unused slots nor extra stub names can be read. -/
def endEquiv : (R.toPiece.Edge × Bool) ⊕ R.Stub ≃ R.Dart :=
  Equiv.ofBijective R.read R.read_bijective

@[simp] theorem read_internal_owner (e : R.Wire) (b : Bool) :
    (R.read (.inl (e,b))).1 = R.toPiece.graph.vertex e b := by cases b <;> rfl

@[simp] theorem read_stub_owner (s : R.Stub) :
    (R.read (.inr s)).1 = R.toPiece.attach s := rfl

@[simp] theorem read_internal_side (e : R.Wire) (b : Bool) :
    (R.read (.inl (e,b))).side = b := by
  cases b
  · exact e.property.2
  · exact (R.direction _ e.property.1).trans (by rw [e.property.2]; rfl)

instance : Finite (PatchShape K) :=
  Finite.of_injective (fun R : PatchShape K =>
    (⟨R.size, R.typeAt, R.opposite⟩ : Σ n : Fin (K+1), Σ θ : Fin n.val → MapType, Equiv.Perm (PatchDart θ))) (by
      rintro ⟨n,h,t,o,i,d⟩ ⟨n',h',t',o',i',d'⟩ he
      cases he
      rfl)

noncomputable instance : Fintype (PatchShape K) := Fintype.ofFinite _

end PatchShape

/-- The certificates retain their entire alphabet, including the old vertex
name. This permits one common record per labelled patch. -/
structure PatchRecord (K : ℕ) (A : Type*) where
  shape : PatchShape K
  label : shape.Vertex → A

namespace PatchRecord

variable {K : ℕ} {A : Type*} (R : PatchRecord K A)

abbrev toPiece := R.shape.toPiece

/-- Canonical format and all old tests inspectable inside a single record.
Exterior wire tests refer to the records of the two corresponding stubs. -/
structure Valid {I : Type*} (name : A → ℕ) (patch : A → I)
    (vertex : MapType → A → Prop) (edge : Fin 4 → Fin 4 → A → A → Prop) : Prop where
  sorted : StrictMono (fun i => name (R.label i))
  commonPatch : ∀ i j, patch (R.label i) = patch (R.label j)
  connected : (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Connected
  uniqueRoot : ∀ i j, (R.shape.typeAt i).root = true → (R.shape.typeAt j).root = true → i = j
  vertexTests : ∀ i, vertex (R.shape.typeAt i) (R.label i)
  edgeTests : ∀ e : R.shape.Wire, let p := e.val; let q := R.shape.opposite p
    edge (p.2.castLE (Nat.le_of_lt_succ (R.shape.typeAt p.1).degree.isLt))
      (q.2.castLE (Nat.le_of_lt_succ (R.shape.typeAt q.1).degree.isLt)) (R.label p.1) (R.label q.1)

private def equivSigma : PatchRecord K A ≃ Σ s : PatchShape K, s.Vertex → A where
  toFun r := ⟨r.shape, r.label⟩
  invFun r := ⟨r.1, r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance [Fintype A] : Fintype (PatchRecord K A) :=
  Fintype.ofEquiv _ equivSigma.symm

/-- The only fields whose range grows with the old map are the at most `K`
full vertex certificates. The number of shapes depends on `K` alone. -/
theorem card_le [Fintype A] [Nonempty A] :
    Fintype.card (PatchRecord K A) ≤ Fintype.card (PatchShape K) * Fintype.card A ^ K := by
  rw [Fintype.card_congr equivSigma, Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : PatchShape K, Fintype.card A ^ K := by
      apply Finset.sum_le_sum
      intro s _
      simp only [Fintype.card_fun, PatchShape.Vertex, Fintype.card_fin]
      exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt_succ s.size.isLt)
    _ = _ := by simp

/-- The actual radius-`2K+2` certificate alphabet of the map-labels lemma
therefore gives a polynomial-size catalogue, with exponent depending only on `K`. -/
theorem full_card_le {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    Fintype.card (PatchRecord K (PortView (PlanarCertSize.BaseAlphabet N) (2*K+2))) ≤
      (2*N) ^ (Nat.clog 2 (Fintype.card (PatchShape K)) + (80 * 5^(2*K+2)) * K) := by
  let : Nonempty (PortView (PlanarCertSize.BaseAlphabet N) (2*K+2)) :=
    ⟨(default, fun _ => none)⟩
  have hc := PortView.card_le_pow (2*K+2) hN (PlanarCertSize.baseAlphabet_card_le hN)
  have hs := (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card (PatchShape K))).trans
    (Nat.pow_le_pow_left (by omega : 2 ≤ 2*N) _)
  exact (card_le (K := K)).trans (by rw [pow_add, pow_mul]; exact Nat.mul_le_mul hs (Nat.pow_le_pow_left hc _))

end PatchRecord
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementContour.lean
section

/-! # The spanning-tree contour of a single numbered record

The vertex rotation reads the recorded slot numbers cyclically. Kruskal considers
internal wires in lexicographic order of their tail darts. On a connected record,
crossing just the retained wires and then turning gives one orbit on all darts.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

/-- The internal connectivity test of a record, on its numbered vertices. -/
abbrev InternallyConnected :=
  (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Connected

/-- Advance by one numbered port, wrapping around that vertex. -/
def contourTurn : Perm R.Dart := Equiv.sigmaCongrRight fun v => finRotate (R.typeAt v).degree.val

private theorem rotate_sameCycle {n : ℕ} (a b : Fin n) : (finRotate n).SameCycle a b := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    cases n with
    | zero => exact (show a = b by apply Fin.ext; omega).sameCycle _
    | succ n => exact isCycle_finRotate.sameCycle (by simp) (by simp)

theorem contourTurn_sameCycle (x y : R.Dart) : R.contourTurn.SameCycle x y ↔ x.1 = y.1 := by
  constructor
  · exact fun h => sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm R.Vertex))
      (j := Sigma.fst) (fun _ => rfl) h)
  · rcases x with ⟨v, a⟩
    rintro rfl
    exact semiconj_perm_sameCycle (j := Sigma.mk _) (fun _ => rfl) (rotate_sameCycle a _)

/-- The vertex index precedes the slot index when comparing numbered darts. -/
abbrev dartOrder : LinearOrder R.Dart := inferInstanceAs (LinearOrder (Lex R.Dart))

/-- Each internal wire occurs once, represented by its outgoing dart. -/
def contourPairs : List (R.Dart × R.Dart) :=
  let darts := (Finset.univ : Finset (Lex R.Dart)).filter fun x =>
    R.opposite (ofLex x) ≠ ofLex x ∧ (ofLex x).side = false
  (darts.sort (· ≤ ·)).map fun x => (ofLex x, R.opposite (ofLex x))

@[simp] theorem mem_contourPairs {x y : R.Dart} : (x,y) ∈ R.contourPairs ↔
    R.opposite x ≠ x ∧ x.side = false ∧ R.opposite x = y := by
  unfold contourPairs
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨e, ⟨hne, hside⟩, rfl, rfl⟩
    exact ⟨hne, hside, rfl⟩
  · rintro ⟨h, hd, rfl⟩
    exact ⟨toLex x, ⟨h, hd⟩, rfl, rfl⟩

/-- The retained internal wires, in deterministic record order. -/
def contourForest : List (R.Dart × R.Dart) :=
  forestEdges (SameCycle.setoid R.contourTurn) R.contourPairs

/-- The positive boundary walk crosses a retained wire and then turns at the vertex. -/
def contourPerm : Perm R.Dart := R.contourTurn * swaps R.contourForest

private theorem joins_wire {D : Type*} (s : Setoid D) (l : List (D × D)) {x y : D}
    (h : (x, y) ∈ l) : joins s l x y := by
  induction l generalizing s with
  | nil => simp at h
  | cons ab l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_joins (glue s x y) l (glue_pair s x y)
    · exact ih _ h

/-- Each component of the graph of all internal wires is a single orbit
for the contour of the retained forest, before imposing connectivity. -/
theorem contourPerm_orbits : SameCycle.setoid R.contourPerm =
    joins (SameCycle.setoid R.contourTurn) R.contourPairs := by
  let s := SameCycle.setoid R.contourTurn
  let l := R.contourPairs
  apply setoid_eq_of_card_eq
  · rw [← forestEdges_joins s l]
    exact sameCycle_joins le_rfl _
  · have hCycle := forestEdges_cycles R.contourTurn s le_rfl l
    have hCard := forestEdges_card s l
    rw [cycles_eq_card_classes, cycles_eq_card_classes] at hCycle
    change (Nat.card (Quotient (joins s l)) : ℤ) + (forestEdges s l).length =
      Nat.card (Quotient (SameCycle.setoid R.contourTurn)) at hCard
    change (Nat.card (Quotient (SameCycle.setoid R.contourPerm)) : ℤ) =
      Nat.card (Quotient (SameCycle.setoid R.contourTurn)) - (forestEdges s l).length at hCycle
    change Nat.card (Quotient (SameCycle.setoid R.contourPerm)) = Nat.card (Quotient (joins s l))
    omega

/-- The entire numbered dart set of a connected record is covered by one orbit. -/
theorem contourPerm_sameCycle (hc : R.InternallyConnected) (x y : R.Dart) :
    R.contourPerm.SameCycle x y := by
  let s := joins (SameCycle.setoid R.contourTurn) R.contourPairs
  have vertex {x y : R.Dart} (h : x.1 = y.1) : s x y :=
    le_joins _ _ ((R.contourTurn_sameCycle x y).2 h)
  have wire (e : R.Wire) : s e.val (R.opposite e.val) :=
    joins_wire _ _ ((mem_contourPairs R).2 ⟨e.property.1, e.property.2, rfl⟩)
  have adj {v w : R.Vertex} (h : (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Adj v w) :
      ∃ a b : R.Dart, a.1 = v ∧ b.1 = w ∧ s a b := by
    obtain ⟨_, e, h | h⟩ := h
    · exact ⟨e.val, R.opposite e.val, h.1, h.2, wire e⟩
    · exact ⟨R.opposite e.val, e.val, h.2, h.1, s.symm (wire e)⟩
  have walk {v w : R.Vertex} (p : (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Walk v w) :
      ∀ a b : R.Dart, a.1 = v → b.1 = w → s a b := by
    induction p with
    | nil => exact fun a b h h' => vertex (h.trans h'.symm)
    | cons h p ih =>
      intro a b ha hb
      obtain ⟨u,u',hu,hu',hwire⟩ := adj h
      exact s.trans (vertex (ha.trans hu.symm)) (s.trans hwire (ih u' b hu' hb))
  change SameCycle.setoid R.contourPerm x y
  rw [contourPerm_orbits]
  exact walk (hc.preconnected x.1 y.1).some x y rfl rfl

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementContourWord.lean
section

/-! # Boundary words of numbered patch records

The positive boundary word starts at the lexicographically first stub. A closed
patch starts at its first dart, and a patch with no darts has the empty word.
Reading the fixed darts in traversal order numbers the stubs for replacement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

/-- The positive orbit based at a dart, including singleton orbits. -/
def contourFrom (x : R.Dart) : List R.Dart :=
  if R.contourPerm x = x then [x] else R.contourPerm.toList x

theorem contourFrom_isBoundary (x : R.Dart) : IsBoundary R.contourPerm (R.contourFrom x) := by
  unfold contourFrom
  split_ifs with hx
  · refine ⟨by simp, ?_⟩
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    simpa using hx
  · refine ⟨nodup_toList _ _, ?_⟩
    intro y hy
    rw [formPerm_toList, cycleOf_apply, ite_eq_left (mem_toList_iff.mp hy).1]

@[simp] theorem contourFrom_head (x : R.Dart) : (R.contourFrom x).head? = some x := by
  unfold contourFrom
  split_ifs with h
  · rfl
  · have hx := mem_support.mpr h
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (length_toList_pos_of_mem_support _ _ hx),
      toList_getElem_zero _ _ hx]

theorem mem_contourFrom (hc : R.InternallyConnected) (x y : R.Dart) : y ∈ R.contourFrom x :=
  (R.contourFrom_isBoundary x).mem_of_sameCycle
    (List.mem_of_mem_head? (by simp)) (R.contourPerm_sameCycle hc x y)

/-- The least stub in the recorded order of vertex and slot numbers. -/
def contourAnchor (h : Nonempty R.Stub) : R.Stub :=
  letI := R.dartOrder
  Finset.univ.min' (@Finset.univ_nonempty R.Stub _ h)

theorem contourAnchor_le (h : Nonempty R.Stub) (s : R.Stub) :
    R.dartOrder.le (R.contourAnchor h).val s.val := by
  let := R.dartOrder
  exact Finset.min'_le (Finset.univ : Finset R.Stub) s (Finset.mem_univ s)

/-- Start at the least stub, or at the least dart if every dart is paired. -/
def contourWord : List R.Dart :=
  letI := R.dartOrder
  if hs : Nonempty R.Stub then R.contourFrom (R.contourAnchor hs).val
  else if hd : Nonempty R.Dart then R.contourFrom (Finset.univ.min' (@Finset.univ_nonempty _ _ hd))
  else []

theorem contourWord_isBoundary : IsBoundary R.contourPerm R.contourWord := by
  unfold contourWord
  split_ifs
  · exact R.contourFrom_isBoundary _
  · exact R.contourFrom_isBoundary _
  · exact ⟨by simp, by simp⟩

theorem mem_contourWord (hc : R.InternallyConnected) (x : R.Dart) : x ∈ R.contourWord := by
  unfold contourWord
  split_ifs with hs hd
  · exact R.mem_contourFrom hc _ _
  · exact R.mem_contourFrom hc _ _
  · exact (hd ⟨x⟩).elim

theorem contourWord_head_of_stub (h : Nonempty R.Stub) :
    R.contourWord.head? = some (R.contourAnchor h).val := by
  simpa only [contourWord, dite_eq_left h] using R.contourFrom_head (R.contourAnchor h).val

/-- Retain exactly the stubs, in the order they occur in the boundary word. -/
def contourStubWord : List R.Stub :=
  (R.contourWord.filter fun x => decide (R.opposite x = x)).attachWith _
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)

theorem contourStubWord_values : R.contourStubWord.map Subtype.val =
    R.contourWord.filter (fun x => decide (R.opposite x = x)) := by
  simp [contourStubWord]

theorem contourStubWord_nodup : R.contourStubWord.Nodup := by
  apply List.Nodup.of_map Subtype.val
  rw [R.contourStubWord_values]
  exact R.contourWord_isBoundary.nodup.filter _

theorem mem_contourStubWord (hc : R.InternallyConnected) (s : R.Stub) : s ∈ R.contourStubWord := by
  rw [contourStubWord, List.mem_attachWith, List.mem_filter]
  exact ⟨R.mem_contourWord hc _, decide_eq_true s.property⟩

private def contourWordEquiv (hc : R.InternallyConnected) : Fin R.contourStubWord.length ≃ R.Stub :=
  List.Nodup.getEquivOfForallMemList _ R.contourStubWord_nodup (R.mem_contourStubWord hc)

theorem length_contourStubWord (hc : R.InternallyConnected) :
    R.contourStubWord.length = Fintype.card R.Stub := by
  simpa using Fintype.card_congr (R.contourWordEquiv hc)

/-- Number the stubs of a connected record in positive boundary order. -/
def contourStubEquiv (hc : R.InternallyConnected) : Fin (Fintype.card R.Stub) ≃ R.Stub :=
  (finCongr (R.length_contourStubWord hc).symm).trans (R.contourWordEquiv hc)

theorem contourStubWord_eq_ofFn (hc : R.InternallyConnected) :
    R.contourStubWord = List.ofFn (R.contourStubEquiv hc) :=
  (List.ofFn_get _).symm.trans (List.ofFn_congr (R.length_contourStubWord hc) _)

theorem contourWord_filter_eq_ofFn (hc : R.InternallyConnected) :
    R.contourWord.filter (fun x => decide (R.opposite x = x)) =
      List.ofFn (fun i => (R.contourStubEquiv hc i).val) := by
  rw [← R.contourStubWord_values, R.contourStubWord_eq_ofFn hc, List.map_ofFn]
  rfl

theorem contourStubEquiv_first (hc : R.InternallyConnected) (h : Nonempty R.Stub) :
    R.contourStubEquiv hc ⟨0, Fintype.card_pos_iff.mpr h⟩ = R.contourAnchor h := by
  obtain ⟨rest, he⟩ := List.head?_eq_some_iff.mp (R.contourWord_head_of_stub h)
  have hh := congrArg List.head? (R.contourWord_filter_eq_ofFn hc)
  simp only [he, List.filter_cons, (R.contourAnchor h).property, decide_true,
    ite_true, List.head?_cons] at hh
  change some _ = _ at hh
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using Fintype.card_pos_iff.mpr h),
    List.getElem_ofFn] at hh
  exact Subtype.ext (Option.some.inj hh.symm)

/-- When the last stub is designated as the output, its predecessors are the
polygon sites, in boundary order. -/
theorem contourStubWord_eq_prefix_append_last (hc : R.InternallyConnected) {n : ℕ}
    (hcard : Fintype.card R.Stub = n + 1) :
    R.contourStubWord =
      List.ofFn (fun i : Fin n => R.contourStubEquiv hc (i.castSucc.cast hcard.symm)) ++
        [R.contourStubEquiv hc ((Fin.last n).cast hcard.symm)] := by
  rw [R.contourStubWord_eq_ofFn hc, List.ofFn_congr hcard, List.ofFn_succ', List.concat_eq_append]

/-- Removing the output stub leaves the ordered list of polygon sites. -/
theorem contourStubWord_filter_ne_last (hc : R.InternallyConnected) {n : ℕ}
    (hcard : Fintype.card R.Stub = n + 1) :
    R.contourStubWord.filter (fun s => decide (s ≠ R.contourStubEquiv hc ((Fin.last n).cast hcard.symm))) =
      List.ofFn (fun i : Fin n => R.contourStubEquiv hc (i.castSucc.cast hcard.symm)) := by
  rw [R.contourStubWord_eq_prefix_append_last hc hcard, List.filter_append]
  simp

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PlanarPatchRecordExtract.lean
section

/-! # Reading the canonical old record from an induced patch

The vertex slots are the patch in increasing order of its certified names.
The actual wire determines its two numbered ports, and both are paired in
the record precisely when both endpoint vertices are in the patch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {n K : ℕ} (M : RootedMap V E) (old : Fin n ↪ V)

/-- The original oriented dart, read from the vertex slot and port number. -/
def actual (p : PatchDart (fun i => M.typeAt (old i))) : E × Bool :=
  ((M.num _).symm p.2).val

theorem actual_owner (p : PatchDart (fun i => M.typeAt (old i))) :
    M.graph.vertex (actual M old p).1 (actual M old p).2 = old p.1 :=
  ((M.num _).symm p.2).property

theorem actual_injective : Function.Injective (actual M old) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have hij := old.injective (((actual_owner M old ⟨i,u⟩).symm.trans
    (congrArg (fun p : E × Bool => M.graph.vertex p.1 p.2) h)).trans (actual_owner M old ⟨j,v⟩))
  change i = j at hij
  subst j
  exact congrArg (Sigma.mk i) ((M.num _).symm.injective (Subtype.ext h))

/-- The dart at an endpoint in the patch has one and only one valid slot. -/
theorem actual_range (p : E × Bool) :
    (∃ q, actual M old q = p) ↔ ∃ i, old i = M.graph.vertex p.1 p.2 := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.1, (actual_owner M old q).symm⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨i, M.num _ ⟨p,hi.symm⟩⟩, congrArg Subtype.val ((M.num _).symm_apply_apply _)⟩

/-- Retain the actual other port if it belongs to the patch. Otherwise this
port is a boundary stub, represented by a fixed point. -/
def partner (p : PatchDart (fun i => M.typeAt (old i))) : PatchDart (fun i => M.typeAt (old i)) :=
  if h : ∃ q, actual M old q = cross (actual M old p) then h.choose else p

theorem partner_of_internal {p q : PatchDart (fun i => M.typeAt (old i))}
    (h : actual M old q = cross (actual M old p)) : partner M old p = q := by
  have he : ∃ q, actual M old q = cross (actual M old p) := ⟨q,h⟩
  exact (dite_eq_left he).trans (actual_injective M old (he.choose_spec.trans h.symm))

omit [Fintype E] in
private theorem cross_twice (p : E × Bool) : cross (cross p) = p := by
  rcases p with ⟨e,(_|_)⟩ <;> rfl

omit [Fintype E] in
private theorem cross_ne (p : E × Bool) : cross p ≠ p := by
  rcases p with ⟨e,(_|_)⟩ <;> exact fun h => Bool.noConfusion (congrArg Prod.snd h)

theorem partner_fixed_iff (p : PatchDart (fun i => M.typeAt (old i))) :
    partner M old p = p ↔ ¬ ∃ q, actual M old q = cross (actual M old p) := by
  constructor
  · rintro hf ⟨q,hq⟩
    have he := hf.symm.trans (partner_of_internal M old hq)
    exact cross_ne _ (hq.symm.trans (congrArg _ he.symm))
  · exact fun h => dite_eq_right h

theorem actual_partner {p : PatchDart (fun i => M.typeAt (old i))} (hp : partner M old p ≠ p) :
    actual M old (partner M old p) = cross (actual M old p) := by
  obtain ⟨q,hq⟩ := not_not.mp (mt (partner_fixed_iff M old p).mpr hp)
  rw [partner_of_internal M old hq, hq]

theorem partner_involutive : Function.Involutive (partner M old) := by
  intro p
  by_cases hf : partner M old p = p
  · rw [hf,hf]
  · exact partner_of_internal M old (by rw [actual_partner M old hf, cross_twice])

/-- Restriction to the indicated injection of vertex slots. -/
def ofSlots (label : V → A) (hn : 0 < n) (hk : n ≤ K) : PatchRecord K A where
  shape := {
    size := ⟨n,Nat.lt_succ_of_le hk⟩
    positive := hn
    typeAt i := M.typeAt (old i)
    opposite := (partner_involutive M old).toPerm _
    involutive := partner_involutive M old
    direction := by
      intro p hp
      exact congrArg Prod.snd (actual_partner M old hp) }
  label i := label (old i)

/-- List a patch in increasing order of its distinct old vertex names. -/
def slotOrder (P : Finset V) (name : V ↪ ℕ) : Fin P.card ≃ ↥P :=
  let : LinearOrder ↥P := LinearOrder.lift' (fun v : P => name v) (name.injective.comp Subtype.val_injective)
  (Fintype.orderIsoFinOfCardEq ↥P (Fintype.card_coe _)).toEquiv

omit [Fintype V] [DecidableEq V] in
theorem slotOrder_strict (P : Finset V) (name : V ↪ ℕ) :
    StrictMono (fun i => name ((slotOrder P name i).val)) := by
  let : LinearOrder ↥P := LinearOrder.lift' (fun v : P => name v) (name.injective.comp Subtype.val_injective)
  exact (Fintype.orderIsoFinOfCardEq ↥P (Fintype.card_coe _)).strictMono

/-- The canonical injection of old vertices indexed by their record slots. -/
def slots (P : Finset V) (name : V ↪ ℕ) : Fin P.card ↪ V :=
  (slotOrder P name).toEmbedding.trans (Function.Embedding.subtype _)

omit [Fintype V] [DecidableEq V] in
theorem mem_slots_iff (P : Finset V) (name : V ↪ ℕ) (x : V) :
    (∃ i, slots P name i = x) ↔ x ∈ P := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (slotOrder P name i).property
  · intro h
    exact ⟨(slotOrder P name).symm ⟨x,h⟩, congrArg Subtype.val ((slotOrder P name).apply_symm_apply _)⟩

/-- Extracting a record retains the complete labels on the sorted slots. -/
def extract (label : V → A) (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty) (hk : P.card ≤ K) :
    PatchRecord K A :=
  ofSlots M (slots P name) label (Finset.card_pos.mpr hn) hk

/-- Opposite ports are paired inside the record exactly on internal wires. -/
theorem extract_stub_iff (label : V → A) (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty)
    (hk : P.card ≤ K) (p : (extract M label P name hn hk).shape.Dart) :
    (extract M label P name hn hk).shape.opposite p = p ↔
      M.graph.vertex (actual M (slots P name) p).1 (!(actual M (slots P name) p).2) ∉ P := by
  exact (partner_fixed_iff M (slots P name) p).trans (not_congr
    ((actual_range M (slots P name) _).trans (mem_slots_iff P name _)))

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PatchRoleHeader.lean
section

/-! # Header bits and gates for the patch replacement catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PortGraph


/-- Encode the actual dependent family of record/list-position/role triples.
The factor for the list position contributes exactly one copy of the old
width to each endpoint's header. -/
theorem card_replacement_roles {R : Type*} [Fintype R] {n w tokens c b : ℕ}
    (hn : 0 < n) (hr : Fintype.card R ≤ (2*n)^tokens)
    (L : R → ℕ) (hL : ∀ r, L r ≤ 2^(w+c))
    (roles : (j : (r : R) × Fin (L r)) → Type*) [∀ j, Fintype (roles j)]
    (hroles : ∀ j, Fintype.card (roles j) ≤ b) :
    Fintype.card ((j : (r : R) × Fin (L r)) × roles j) ≤
      2^(w + (tokens+c+b)*Nat.clog 2 (2*n)) := by
  let ℓ := Nat.clog 2 (2*n)
  have hℓ : 1 ≤ ℓ := Nat.clog_pos (by decide) (by omega)
  have hr' : Fintype.card R ≤ 2^(tokens*ℓ) :=
    hr.trans (by
      rw [mul_comm tokens, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have hJ : Fintype.card ((r : R) × Fin (L r)) ≤ Fintype.card R * 2^(w+c) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _r : R, 2^(w+c) := Finset.sum_le_sum fun r _ => by simpa using hL r
      _ = _ := by simp
  calc
    _ = ∑ j, Fintype.card (roles j) := Fintype.card_sigma
    _ ≤ ∑ _j : (r : R) × Fin (L r), b := Finset.sum_le_sum fun j _ => hroles j
    _ = Fintype.card ((r : R) × Fin (L r)) * b := by simp
    _ ≤ (2^(tokens*ℓ) * 2^(w+c)) * 2^b :=
      Nat.mul_le_mul (hJ.trans (Nat.mul_le_mul_right _ hr')) Nat.lt_two_pow_self.le
    _ ≤ _ := by
      simp only [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change tokens * ℓ + (w+c) + b ≤ w+(tokens+c+b)*ℓ
      nlinarith only [Nat.mul_le_mul_left c hℓ, Nat.mul_le_mul_left b hℓ]

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementContourForest.lean
section

/-! # The forest involution of a numbered patch record

Each retained band pairs two numbered ports of an actual internal wire.
Its two ports contribute one to the drop in the number of vertex cycles.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

private theorem opposite_sq : R.opposite * R.opposite = 1 :=
  Equiv.ext R.involutive

private theorem paired_of_mem_contourForest (ab : R.Dart × R.Dart) (h : ab ∈ R.contourForest) :
    R.opposite ab.1 = ab.2 :=
  ((R.mem_contourPairs).mp ((forestEdges_sublist _ _).subset h)).2.2

/-- The forest crosses a recorded internal wire or fixes the dart. -/
theorem contourForest_sub (x : R.Dart) :
    swaps R.contourForest x = x ∨ swaps R.contourForest x = R.opposite x :=
  PlanarSurgery.swaps_paired_sub R.opposite R.opposite_sq _ R.paired_of_mem_contourForest x

/-- The boundary port names are fixed by the forest involution. -/
@[simp] theorem contourForest_stub (x : R.Stub) : swaps R.contourForest x.val = x.val :=
  (R.contourForest_sub x.val).elim id (fun h => h.trans x.property)

/-- Crossing a retained band twice returns to the original numbered port. -/
theorem contourForest_sq : swaps R.contourForest * swaps R.contourForest = 1 :=
  PlanarSurgery.swaps_paired_sq R.opposite R.opposite_sq _ R.paired_of_mem_contourForest

/-- Every merger of two vertex cycles accounts for both ports of one retained band. -/
theorem contourForest_cycle_cost :
    2 * (cycles R.contourTurn - cycles R.contourPerm) = ((swaps R.contourForest).support.card : ℤ) := by
  have hs := PlanarSurgery.forest_support_card_of_sq R.contourTurn R.contourPairs R.contourForest_sq
  have hc := forestEdges_cycles R.contourTurn (SameCycle.setoid R.contourTurn) le_rfl R.contourPairs
  change (swaps R.contourForest).support.card = 2 * R.contourForest.length at hs
  change cycles R.contourPerm = cycles R.contourTurn - R.contourForest.length at hc
  omega

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ReplacementConnected.lean
section

/-!
# Connectivity and size of a patch replacement

Contracting each patch to a point gives the graph of occurrences with one
edge per paired wire. Walks in the old map project to this graph. They lift
to the replacement by walking inside a connected piece between successive
stubs. In a connected graph with more than one occurrence each occurrence
has a stub, so the local vertex estimates sum to at most twice the cut size.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

universe u
variable {V E J : Type u} {S : J → Type u}

private theorem reverse_walk (G : PortGraph V E) {x y : V}
    (h : Relation.ReflTransGen G.Adj x y) : Relation.ReflTransGen G.Adj y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    exact ih.head ⟨e,!b,rfl,by simp⟩

namespace StubPairing

variable (C : StubPairing S)

/-- Graph on occurrences with one edge for each exterior wire. -/
def occurrenceGraph : PortGraph J C.Wire :=
  ⟨fun e => (C.ends (e,false)).1, fun e => (C.ends (e,true)).1⟩

@[simp] theorem occurrenceGraph_vertex (e : C.Wire) (b : Bool) :
    C.occurrenceGraph.vertex e b = (C.ends (e,b)).1 := by cases b <;> rfl

variable (P : ∀ j, OpenPiece (S j))

/-- Contract an assembled walk onto its sequence of occurrences, dropping
the steps on internal wires. -/
theorem project_walk {x y : Vertex P}
    (h : Relation.ReflTransGen (C.assemble P).Adj x y) :
    Relation.ReflTransGen C.occurrenceGraph.Adj x.1 y.1 := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨(e | ⟨j,e⟩),b,rfl,rfl⟩ := h
    · exact ih.tail ⟨e,b,by cases b <;> rfl,by cases b <;> rfl⟩
    · simpa only [vertex_internal] using ih

/-- Connectivity of a decoded assembly implies connectivity of its
occurrences, because each occurrence supplies a role. -/
theorem occurrence_connected {x : Vertex P} (h : (C.assemble P).ConnectedFrom x)
    (represented : ∀ j, Nonempty (P j).Vertex) : C.occurrenceGraph.ConnectedFrom x.1 := by
  intro j
  exact C.project_walk P (h ⟨j,(represented j).some⟩)

/-- Walks inside a replacement tree remain walks after gluing. -/
theorem lift_piece_walk (j : J) {v w : (P j).Vertex}
    (h : Relation.ReflTransGen (P j).graph.Adj v w) :
    Relation.ReflTransGen (C.assemble P).Adj ⟨j,v⟩ ⟨j,w⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    exact ih.tail ⟨.inr ⟨j,e⟩,b,C.vertex_internal P j e b,C.vertex_internal P j e (!b)⟩

/-- Given connected replacements, any chosen role in the root occurrence
connects the assembled graph. -/
theorem assemble_connected {j₀ : J} (v₀ : (P j₀).Vertex)
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (hpiece : ∀ j, ∃ r, (P j).graph.ConnectedFrom r) :
    (C.assemble P).ConnectedFrom ⟨j₀,v₀⟩ := by
  have inside (j : J) (x y : (P j).Vertex) :
      Relation.ReflTransGen (C.assemble P).Adj ⟨j,x⟩ ⟨j,y⟩ := by
    obtain ⟨r,hr⟩ := hpiece j
    exact C.lift_piece_walk P j ((reverse_walk _ (hr x)).trans (hr y))
  rintro ⟨j,w⟩
  induction hocc j with
  | refl => exact inside _ _ _
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    have step : (C.assemble P).Adj (C.outside P e b) (C.outside P e (!b)) :=
      ⟨.inl e,b,C.vertex_exterior P e b,C.vertex_exterior P e (!b)⟩
    cases b <;> exact ((ih _).tail step).trans (inside _ _ _)

include C in
/-- A single occurrence has no exterior wires. -/
theorem isEmpty_stub_of_subsingleton [Subsingleton J] (j : J) : IsEmpty (S j) := by
  constructor
  intro s
  let e := (C.ends.symm ⟨j,s⟩).1
  exact C.cross e (Subsingleton.elim _ _)

/-- Every occurrence in a connected graph with at least two occurrences
meets an exterior wire. -/
theorem nonempty_stub [Nontrivial J] {j₀ : J}
    (hocc : C.occurrenceGraph.ConnectedFrom j₀) (j : J) : Nonempty (S j) := by
  obtain ⟨k,hk⟩ := exists_ne j
  have h := (reverse_walk _ (hocc j)).trans (hocc k)
  rcases h.cases_head with heq | ⟨l,⟨e,b,he,_⟩,_⟩
  · exact (hk heq.symm).elim
  · rw [occurrenceGraph_vertex] at he
    exact he ▸ ⟨(C.ends (e,b)).2⟩

/-- The old root occurrence marks precisely its chosen replacement role. -/
theorem existsUnique_marked {j₀ : J} (role : ∀ j, (P j).Vertex) :
    ∃! x : Vertex P, x.1 = j₀ ∧ x.2 = role x.1 := by
  refine ⟨⟨j₀,role j₀⟩, ⟨rfl,rfl⟩, ?_⟩
  rintro ⟨j,v⟩ ⟨hj,hv⟩
  change j = j₀ at hj
  subst j₀
  exact congrArg (Sigma.mk j) hv

variable [Fintype J] [∀ j, Fintype (S j)]

/-- The number of vertices after replacement satisfies the bound of the
compression step, including the single scalar patch. -/
theorem card_assemble_le {a N : ℕ} (ha : 0 < a) {j₀ : J}
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (localSize : ∀ j, Fintype.card (P j).Vertex ≤ max 1 (Fintype.card (S j)))
    (cutSize : Fintype.card C.Wire * (2*a) ≤ N) :
    Fintype.card (Vertex P) ≤ max 1 (N/a) := by
  rw [Fintype.card_sigma]
  rcases subsingleton_or_nontrivial J with hs | hn
  · let : Unique J := ⟨⟨j₀⟩,fun _ => Subsingleton.elim _ _⟩
    have := C.isEmpty_stub_of_subsingleton j₀
    have h : Fintype.card (P j₀).Vertex ≤ 1 := by simpa using localSize j₀
    rw [Fintype.sum_unique]
    exact h.trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    apply (Nat.le_div_iff_mul_le ha).2
    have hsum : (∑ j, Fintype.card (P j).Vertex) ≤ ∑ j, Fintype.card (S j) := by
      apply Finset.sum_le_sum
      intro j _
      have := C.nonempty_stub hocc j
      have hpos : 1 ≤ Fintype.card (S j) := Fintype.card_pos
      simpa only [max_eq_right hpos] using localSize j
    have hcard := Fintype.card_congr C.ends
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma] at hcard
    calc
      _ ≤ (∑ j, Fintype.card (S j)) * a := Nat.mul_le_mul_right a hsum
      _ = Fintype.card C.Wire * (2*a) := by rw [← hcard, Nat.mul_assoc]
      _ ≤ N := cutSize

/-- Real-valued separator budgets with ε = 1/(2a) give the integral
floor bound on the assembled vertex set. -/
theorem card_assemble_le_of_cut_budget {a N n : ℕ} (ha : 0 < a) (hn : n ≤ N) {j₀ : J}
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (localSize : ∀ j, Fintype.card (P j).Vertex ≤ max 1 (Fintype.card (S j)))
    (cutSize : (Fintype.card C.Wire : ℝ) ≤ 1 / (2 * (a : ℝ)) * n) :
    Fintype.card (Vertex P) ≤ max 1 (N/a) := by
  apply C.card_assemble_le P ha hocc localSize
  rw [one_div, inv_mul_eq_div] at cutSize
  have h := (le_div_iff₀ (show (0 : ℝ) < 2 * a by positivity)).mp cutSize
  exact le_trans (by exact_mod_cast h : Fintype.card C.Wire * (2*a) ≤ n) hn

/-- At each vertex, the chosen consecutive numbering is a numbering of its
local internal darts and attached stubs. -/
abbrev LocalPort (j : J) (v : (P j).Vertex) :=
  (P j).graph.Port v ⊕ {s : S j // (P j).attach s = v}

theorem card_assemble_port (j : J) (v : (P j).Vertex) :
    Fintype.card ((C.assemble P).Port ⟨j,v⟩) = Fintype.card (LocalPort P j v) :=
  Fintype.card_congr (C.portEquiv P j v)

/-- Any degree bound on the local port set holds at the assembled vertex. -/
theorem assemble_degree_le {d : ℕ} (deg : ∀ j v, Fintype.card (LocalPort P j v) ≤ d)
    (x : Vertex P) : Fintype.card ((C.assemble P).Port x) ≤ d :=
  (C.card_assemble_port P x.1 x.2).le.trans (deg x.1 x.2)

/-- Transport the piece port orders, including the exterior stubs. -/
def assembleNumbering
    (num : ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v))) :
    (C.assemble P).Numbering := fun ⟨j,v⟩ =>
  ((C.portEquiv P j v).trans (num j v)).trans (finCongr (C.card_assemble_port P j v).symm)

/-- The global port number at a role is the local number of its dart or stub. -/
@[simp] theorem assembleNumbering_val
    (num : ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v)))
    (j : J) (v : (P j).Vertex) (d : (C.assemble P).Port ⟨j,v⟩) :
    (C.assembleNumbering P num ⟨j,v⟩ d).val = (num j v (C.portEquiv P j v d)).val := rfl

/-- The connected numbered replacement with its marked role in the old root
occurrence as the distinguished vertex. -/
def rootedAssembly {j₀ : J} (v₀ : (P j₀).Vertex)
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (hpiece : ∀ j, ∃ r, (P j).graph.ConnectedFrom r)
    (num : ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v)))
    (deg : ∀ j v, Fintype.card (LocalPort P j v) ≤ 4) :
    RootedMap (Vertex P) (C.Edge P) where
  graph := C.assemble P
  root := ⟨j₀,v₀⟩
  num := C.assembleNumbering P num
  degree := fun ⟨j,v⟩ => (C.card_assemble_port P j v).le.trans (deg j v)
  connected := C.assemble_connected P v₀ hocc hpiece

end StubPairing

/-- A walk in the original graph projects to a walk in the occurrence
graph after dropping steps internal to a patch. -/
theorem boundaryPairing_connected (G : PortGraph V E) [Fintype E] (p : V → J)
    (hp : Function.Surjective p) {r : V} (hG : G.ConnectedFrom r) :
    (G.boundaryPairing p).occurrenceGraph.ConnectedFrom (p r) := by
  intro j
  obtain ⟨v,rfl⟩ := hp j
  induction hG v with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    by_cases he : p (G.tail e) = p (G.head e)
    · cases b <;> simpa [vertex,he] using ih
    · exact ih.tail ⟨⟨e,he⟩,b,by cases b <;> rfl,by cases b <;> rfl⟩

/-- Replace a partition of a rooted map by connected pieces with trivalent
or smaller local port sets. The marked role belongs to the occurrence of
the original root. -/
def rootedReplacement {V E J : Type u} [Fintype V] [Fintype E] [DecidableEq V] [Fintype J]
    (M : RootedMap V E) (p : V → J) (hp : Function.Surjective p)
    (P : ∀ j, OpenPiece (M.graph.PatchBoundary p j)) (mark : (P (p M.root)).Vertex)
    (hpiece : ∀ j, ∃ r, (P j).graph.ConnectedFrom r)
    (num : ∀ j v, StubPairing.LocalPort P j v ≃ Fin (Fintype.card (StubPairing.LocalPort P j v)))
    (deg : ∀ j v, Fintype.card (StubPairing.LocalPort P j v) ≤ 3) :
    RootedMap (StubPairing.Vertex P) ((M.graph.boundaryPairing p).Edge P) :=
  (M.graph.boundaryPairing p).rootedAssembly P mark
    (M.graph.boundaryPairing_connected p hp M.connected) hpiece num
    (fun j v => (deg j v).trans (by decide))

end PortGraph

namespace PlanarPatch.Peeling

open PortGraph

universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E]
    {tail head : E → V} {K : ℕ} {ε : ℝ} {blocks : Finset (Finset V)}
    (h : Peeling tail head K ε Finset.univ blocks)

include h in
private theorem exists_block (v : V) : ∃ j : blocks, v ∈ j.val := by
  obtain ⟨Q,hQ,hv⟩ := Finset.mem_biUnion.mp (h.partition.1.symm ▸ Finset.mem_univ v)
  exact ⟨⟨Q,hQ⟩,hv⟩

/-- Occurrence containing a vertex of the canonical partition. -/
def blockOf (v : V) : blocks := (h.exists_block v).choose

theorem mem_blockOf (v : V) : v ∈ (h.blockOf v).val := (h.exists_block v).choose_spec

theorem blockOf_eq_iff (v : V) (j : blocks) : h.blockOf v = j ↔ v ∈ j.val := by
  refine ⟨fun he => he ▸ h.mem_blockOf v, fun hv => Subtype.ext ?_⟩
  apply h.partition.2.1.elim (h.blockOf v).property j.property
  exact fun hd => Finset.disjoint_left.mp hd (h.mem_blockOf v) hv

theorem blockOf_surjective : Function.Surjective h.blockOf := by
  intro j
  obtain ⟨v,hv⟩ := (h.partition.2.2.1 j j.property).1
  exact ⟨v,(h.blockOf_eq_iff v j).mpr hv⟩

variable {G : PortGraph V E} (h : Peeling G.tail G.head K ε Finset.univ blocks)

/-- Crossing edges in the separator estimate are exactly the wire names
of the boundary pairing. -/
def crossEquiv : G.CrossEdge h.blockOf ≃ crossing G.tail G.head Finset.univ blocks :=
  Equiv.subtypeEquivRight fun e => by
    simp only [crossing, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro hne ⟨Q,hQ,ht,hh⟩
      exact hne (((h.blockOf_eq_iff _ ⟨Q,hQ⟩).mpr ht).trans
        ((h.blockOf_eq_iff _ ⟨Q,hQ⟩).mpr hh).symm)
    · intro hsep he
      exact hsep ⟨_,(h.blockOf (G.head e)).property,
        (h.blockOf_eq_iff _ _).mp he,h.mem_blockOf _⟩

/-- The separator cut budget applies to the actual finite type of exterior wires. -/
theorem cut_budget : (Fintype.card (G.boundaryPairing h.blockOf).Wire : ℝ) ≤ ε * Fintype.card V := by
  let e : (G.boundaryPairing h.blockOf).Wire ≃ crossing G.tail G.head Finset.univ blocks :=
    h.crossEquiv
  rw [Fintype.card_congr e, Fintype.card_coe]
  simpa using h.partition.2.2.2

/-- The original piece has one vertex per member of the peeled block. -/
def oldVertexEquiv (j : blocks) : (G.originalPiece h.blockOf j).Vertex ≃ j.val :=
  Equiv.subtypeEquivRight (fun v => h.blockOf_eq_iff v j)

/-- Each old open piece meets the uniform size bound in the separator lemma. -/
theorem oldVertex_bound (j : blocks) : Fintype.card (G.originalPiece h.blockOf j).Vertex ≤ K := by
  rw [Fintype.card_congr (h.oldVertexEquiv j), Fintype.card_coe]
  exact (h.partition.2.2.1 j j.property).2.2

/-- The induced connectivity of the peeled block supplies paths on its
actual internal port graph, before replacing the block. -/
theorem oldPiece_connected (j : blocks) (r : (G.originalPiece h.blockOf j).Vertex) :
    (G.originalPiece h.blockOf j).graph.ConnectedFrom r := by
  let a := h.oldVertexEquiv j
  let L := (underlying G.tail G.head).induce (j.val : Set V)
  have conn : L.Connected := (h.partition.2.2.1 j j.property).2.1
  intro v
  have hw := (L.reachable_iff_reflTransGen (a r) (a v)).mp (conn.preconnected _ _)
  rw [← a.symm_apply_apply r, ← a.symm_apply_apply v]
  apply Relation.ReflTransGen.lift a.symm _ _ _ hw
  intro x y hadj
  obtain ⟨_,e,⟨ht,hh⟩ | ⟨ht,hh⟩⟩ := (SimpleGraph.induce_adj.mp hadj)
  · let d : G.PatchInternal h.blockOf j :=
      ⟨e,(congrArg h.blockOf ht).trans (a.symm x).property,
        (congrArg h.blockOf hh).trans (a.symm y).property⟩
    exact ⟨d,false,Subtype.ext ht,Subtype.ext hh⟩
  · let d : G.PatchInternal h.blockOf j :=
      ⟨e,(congrArg h.blockOf ht).trans (a.symm y).property,
        (congrArg h.blockOf hh).trans (a.symm x).property⟩
    exact ⟨d,true,Subtype.ext hh,Subtype.ext ht⟩

/-- The actual replacement of the chosen partition satisfies the vertex bound
for one compression step. -/
theorem replacement_size {a N : ℕ} (ha : 0 < a) (hN : Fintype.card V ≤ N)
    (h : Peeling G.tail G.head K (1 / (2 * (a : ℝ))) Finset.univ blocks)
    {r : V} (hconn : G.ConnectedFrom r)
    (P : ∀ j, OpenPiece (G.PatchBoundary h.blockOf j))
    (localSize : ∀ j, Fintype.card (P j).Vertex ≤ max 1 (Fintype.card (G.PatchBoundary h.blockOf j))) :
    Fintype.card (StubPairing.Vertex P) ≤ max 1 (N/a) :=
  (G.boundaryPairing h.blockOf).card_assemble_le_of_cut_budget P ha hN
    (G.boundaryPairing_connected h.blockOf h.blockOf_surjective hconn) localSize h.cut_budget

end PlanarPatch.Peeling

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementAssemblyIso.lean
section

/-! # Relabelling occurrences in a paired assembly

Bijections of occurrences, their internal vertices and wires, and the exterior
wires induce a single bijection of the assembled graphs whenever they carry
the stub pairings to one another.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
namespace PortGraph.StubPairing

universe u
variable {J L : Type u} {S : J → Type u} {D : L → Type u}
  {C : StubPairing S} {C' : StubPairing D} {P : ∀ j, OpenPiece (S j)} {Q : ∀ j, OpenPiece (D j)}

/-- Incidence-preserving coordinate changes on all constituent sets,
including the actual pairing of named, oriented boundary stubs. -/
structure AssemblyIso (C : StubPairing S) (C' : StubPairing D)
    (P : ∀ j, OpenPiece (S j)) (Q : ∀ j, OpenPiece (D j)) where
  occ : J ≃ L
  vertex : ∀ j, (P j).Vertex ≃ (Q (occ j)).Vertex
  wire : ∀ j, (P j).Edge ≃ (Q (occ j)).Edge
  stub : ∀ j, S j ≃ D (occ j)
  outsideWire : C.Wire ≃ C'.Wire
  incidence : ∀ j e b, vertex j ((P j).graph.vertex e b) = (Q (occ j)).graph.vertex (wire j e) b
  attach : ∀ j s, vertex j ((P j).attach s) = (Q (occ j)).attach (stub j s)
  ends : ∀ e b, (Equiv.sigmaCongr occ stub) (C.ends (e,b)) = C'.ends (outsideWire e,b)

namespace AssemblyIso
variable (f : AssemblyIso C C' P Q)

def vertices : Vertex P ≃ Vertex Q := Equiv.sigmaCongr f.occ f.vertex

def edges : C.Edge P ≃ C'.Edge Q := f.outsideWire.sumCongr (Equiv.sigmaCongr f.occ f.wire)

theorem map_incidence (e : C.Edge P) (b : Bool) :
    f.vertices ((C.assemble P).vertex e b) = (C'.assemble Q).vertex (f.edges e) b := by
  rcases e with e | ⟨j,e⟩
  · change _ = (C'.assemble Q).vertex (.inl (f.outsideWire e)) b
    rw [vertex_exterior, vertex_exterior]
    let land (u : Σ j, D j) : Vertex Q := ⟨u.1,(Q u.1).attach u.2⟩
    exact (congrArg (Sigma.mk (f.occ (C.ends (e,b)).1)) (f.attach _ _)).trans
      (congrArg land (f.ends e b))
  · change _ = (C'.assemble Q).vertex (.inr ⟨f.occ j,f.wire j e⟩) b
    rw [vertex_internal,vertex_internal]
    exact congrArg (Sigma.mk _) (f.incidence j e b)

variable [Fintype J] [Fintype L] [DecidableEq (Vertex P)] [DecidableEq (Vertex Q)]

/-- A relabelling of all the assembly data preserves the rooted map as soon
as the marked root and the port numbers of corresponding ends agree. -/
def rootedIso (M : RootedMap (Vertex P) (C.Edge P)) (H : RootedMap (Vertex Q) (C'.Edge Q))
    (src : M.graph = C.assemble P) (dst : H.graph = C'.assemble Q)
    (root : f.vertices M.root = H.root)
    (number : ∀ e b, M.portNumber e b = H.portNumber (f.edges e) b) : M.Iso H :=
  ⟨f.vertices,f.edges,fun e b => by rw [src,dst]; exact f.map_incidence e b,root,number⟩

omit [Fintype J] [Fintype L] [DecidableEq (Vertex P)] [DecidableEq (Vertex Q)] in
/-- A label with a component depending on its record and index transports
with its actual local vertex. -/
theorem labels_eq {B : Type*} (z : ∀ j, (P j).Vertex → B) (w : ∀ j, (Q j).Vertex → B)
    (h : ∀ j v, z j v = w (f.occ j) (f.vertex j v)) (v : Vertex P) :
    z v.1 v.2 = w (f.vertices v).1 (f.vertices v).2 := h _ _

end AssemblyIso
end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPin/GridPinFaces.lean
section

/-! # Sphericity of the rectangular grid

The numbered rotation gives a distinct face for each elementary square and one
further face touching a unary endpoint. These already reach the upper bound on
Euler characteristic for a connected rotation system.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace GridPin

open PortGraph Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {m n : ℕ}

def rooted (m n : ℕ) : RootedMap (Vertex (m+1) (n+1)) (Edge (m+1) (n+1)) :=
  ⟨graph _ _, cell 0 0, numbering _ _, degree_bound, connected _ _⟩

private theorem turn_cell (i : Fin m) (j : Fin n) (r : Fin 4) :
    (numbering m n).turn (dart (cell i j) r) = dart (cell i j) (finRotate 4 r) := by
  let v := cell i j
  let p := ports v r
  have h := (numbering m n).turn_port p
  change (numbering m n).turn p.val = _
  rw [h]
  change (((ports v) _) : (graph m n).Port v).val = _
  dsimp [Numbering.successor, numbering, p]
  simp only [Equiv.symm_apply_apply]
  apply congrArg (fun k : Fin 4 => dart (cell i j) k)
  apply Fin.ext
  exact rotate_cast (port_card v).symm r
where
  rotate_cast {a b : ℕ} (e : a = b) (i : Fin a) :
      (finRotate b (Fin.cast e i)).val = (finRotate a i).val := by subst b; rfl

private abbrev face (m n : ℕ) := (rooted m n).num.rotation.picture.face

/-- The four outgoing darts of the unit square, starting at its top left and
going down the left side. -/
private def boundary (i : Fin m) (j : Fin n) : Fin 4 → Edge (m+1) (n+1) × Bool :=
  ![dart (cell i.castSucc j.castSucc) 3, dart (cell i.succ j.castSucc) 2,
    dart (cell i.succ j.succ) 1, dart (cell i.castSucc j.succ) 0]

private theorem face_boundary (i : Fin m) (j : Fin n) (r : Fin 4) :
    face m n (boundary i j r) = boundary i j (finRotate 4 r) := by
  fin_cases r
  · exact turn_cell i.succ j.castSucc 1
  · exact turn_cell i.succ j.succ 0
  · exact turn_cell i.castSucc j.succ 3
  · exact turn_cell i.castSucc j.castSucc 2

private theorem square_closed (i : Fin m) (j : Fin n) (x : Edge (m+1) (n+1) × Bool)
    (h : (face m n).SameCycle (boundary i j 0) x) : ∃ r, boundary i j r = x := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨finRotate 4 r, by rw [← face_boundary, hr, pow_succ', mul_apply]⟩

private def outside (m n : ℕ) : Edge (m+1) (n+1) × Bool := (hor 0 0, false)

private theorem outside_ne (i : Fin m) (j : Fin n) (r : Fin 4) :
    boundary i j r ≠ outside m n := by
  fin_cases r <;> simp [boundary, dart, outside, hor, ver]

private theorem square_injective (i : Fin m) (j : Fin n) (i' : Fin m) (j' : Fin n) (r : Fin 4)
    (h : boundary i j r = boundary i' j' 0) : (i,j) = (i',j') := by
  fin_cases r <;> simp [boundary, dart, hor, ver] at h
  exact Prod.ext h.2 h.1

private def rep (m n : ℕ) : Option (Fin m × Fin n) → Edge (m+1) (n+1) × Bool
  | none => outside m n
  | some (i,j) => boundary i j 0

private theorem faces_lower (m n : ℕ) : (m*n+1 : ℕ) ≤ Nat.card (Quotient (SameCycle.setoid (face m n))) := by
  let f (a : Option (Fin m × Fin n)) := Quotient.mk (SameCycle.setoid (face m n)) (rep m n a)
  have hinj : Function.Injective f := by
    intro a b h
    have hcycle := Quotient.exact h
    rcases a with _ | ⟨i,j⟩ <;> rcases b with _ | ⟨i',j'⟩
    · rfl
    · obtain ⟨r,hr⟩ := square_closed i' j' _ (Equiv.Perm.SameCycle.symm hcycle)
      exact (outside_ne _ _ _ hr).elim
    · obtain ⟨r,hr⟩ := square_closed i j _ hcycle
      exact (outside_ne _ _ _ hr).elim
    · obtain ⟨r,hr⟩ := square_closed i j _ hcycle
      exact congrArg some (square_injective _ _ _ _ _ hr)
  simpa using Nat.card_le_card_of_injective f hinj

theorem spherical (m n : ℕ) : (rooted m n).Spherical := by
  let ρ := (rooted m n).num.rotation
  have conn := PlanarPatch.underlying_connected_of_connectedFrom _ _ (connected m n)
  have comp : Nat.card (Quotient ρ.picture.components) = 1 :=
    ρ.picture_component_card conn
  have vert := ρ.picture_vertex_count (Rotation.nonempty_ports_of_connected conn)
  have low := faces_lower m n
  change ρ.picture.GenusZero
  apply le_antisymm ρ.picture.euler_le
  rw [comp, PictureMap.euler, vert, vertex_count, cycles_eq_card_classes,
    Fintype.card_prod, Fintype.card_bool, edge_count]
  push_cast
  have hh : ((m:ℤ)*n+1) ≤ Nat.card (Quotient (SameCycle.setoid (face m n))) := by exact_mod_cast low
  change (m:ℤ)*n+1 ≤ Nat.card (Quotient (SameCycle.setoid ρ.picture.face)) at hh
  change (m:ℤ)*n+1 ≤ Nat.card (VertexClasses ρ.picture.face) at hh
  ring_nf at hh ⊢
  omega

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedCellCircuit.lean
section

/-! # Boolean circuit for a tape-window cell

Each indicator for the new symbol reads the three possible predecessor
positions. Work tapes write at the old head before moving, and an inactive
work tape returns the blank symbol.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine ExactQuantumFactoring

private def selectDirection {a : ℕ} (sel data : Direction → BooleanNetwork a 1) :
    BooleanNetwork a 1 :=
  ((sel .left).band (data .left)).bor
    (((sel .stay).band (data .stay)).bor ((sel .right).band (data .right)))

private theorem eval_selectDirection {a : ℕ} (sel data : Direction → BooleanNetwork a 1)
    (x : Fin a → Bool) (d : Direction)
    (hs : ∀ k, (sel k).eval x 0 = decide (d = k)) :
    (selectDirection sel data).eval x 0 = (data d).eval x 0 := by
  cases d <;> simp [selectDirection, hs]

private theorem count_selectDirection {a C : ℕ} (sel data : Direction → BooleanNetwork a 1)
    (hs : ∀ d, (sel d).net.count ≤ C) (hd : ∀ d, (data d).net.count ≤ C) :
    (selectDirection sel data).net.count ≤ 6 * C + 11 := by
  simp only [selectDirection, BooleanNetwork.count_bor, BooleanNetwork.count_band]
  grind

variable {n a r : ℕ}
    (previous : Option (Fin n) → Cell (r+1) → Symbol → BooleanNetwork a 1)
    (inputMove : Direction → BooleanNetwork a 1)
    (workMove : Fin n → Direction → BooleanNetwork a 1)
    (workWrite : Fin n → Symbol → BooleanNetwork a 1)
    (active : Fin n → BooleanNetwork a 1)

/-- One next-cell indicator, addressed by tape, window index and symbol. -/
def cellUpdateNet (tape : Option (Fin n)) (i : Cell r) (sym : Symbol) :
    BooleanNetwork a 1 :=
  match tape with
  | none => selectDirection inputMove (fun d => previous none (Cell.previous d i) sym)
  | some j =>
    (active j).mux (selectDirection (workMove j) (fun d =>
      if (Cell.previous d i).position = 0 then workWrite j sym
      else previous (some j) (Cell.previous d i) sym)) (.constant (decide (.blank = sym)))

/-- One-hot control and predecessor-cell inputs implement the selected transition. -/
theorem eval_cellUpdateNet (x : Fin a → Bool) (f : Frame n (r+1)) (m : Move n)
    (tapes : Fin (n+1))
    (hp : ∀ t k v, (previous t k v).eval x 0 = decide (f.cells t k = v))
    (hi : ∀ d, (inputMove d).eval x 0 = decide (m.inputMove = d))
    (hm : ∀ j d, (workMove j d).eval x 0 = decide ((m.work j).2 = d))
    (hw : ∀ j v, (workWrite j v).eval x 0 = decide ((m.work j).1 = v))
    (ha : ∀ j, (active j).eval x 0 = decide (j.val < tapes.val))
    (tape : Option (Fin n)) (i : Cell r) (sym : Symbol) :
    (cellUpdateNet previous inputMove workMove workWrite active tape i sym).eval x 0 =
      decide ((f.advance (m.transition tapes)).cells tape i = sym) := by
  cases tape with
  | none =>
    simp only [cellUpdateNet, Frame.advance, Move.transition, eval_selectDirection _ _ x _ hi]
    exact hp none _ sym
  | some j =>
    simp only [cellUpdateNet, BooleanNetwork.eval_mux, BooleanNetwork.eval_constant,
      ha, Frame.advance, Move.transition]
    by_cases hj : j.val < tapes.val
    · simp only [hj, activeList, List.getElem?_ofFn]
      rw [eval_selectDirection _ _ x _ (hm j)]
      simp only [decide_true, ite_true, dite_true, Fin.castLE_mk]
      by_cases hc : i.position + (m.work j).2.offset = 0
      · simpa [hc] using hw j sym
      · simpa [hc] using hp (some j) (Cell.previous (m.work j).2 i) sym
    · simp [hj, activeList]

/-- The cost of one updated cell depends only on the costs of its inputs. -/
theorem count_cellUpdateNet (C : ℕ)
    (hp : ∀ t k v, (previous t k v).net.count ≤ C)
    (hi : ∀ d, (inputMove d).net.count ≤ C)
    (hm : ∀ j d, (workMove j d).net.count ≤ C)
    (hw : ∀ j v, (workWrite j v).net.count ≤ C)
    (ha : ∀ j, (active j).net.count ≤ C)
    (tape : Option (Fin n)) (i : Cell r) (sym : Symbol) :
    (cellUpdateNet previous inputMove workMove workWrite active tape i sym).net.count ≤
      24 * (C + 1) := by
  cases tape with
  | none =>
    have h := count_selectDirection inputMove (fun d => previous none (Cell.previous d i) sym)
      hi (fun _ => hp _ _ _)
    exact h.trans (by omega)
  | some j =>
    let data (d : Direction) := if (Cell.previous d i).position = 0 then workWrite j sym
      else previous (some j) (Cell.previous d i) sym
    have hd (d : Direction) : (data d).net.count ≤ C := by
      by_cases hc : (Cell.previous d i).position = 0
      · have he : data d = workWrite j sym := by simp only [data, hc, ite_true]
        rw [he]
        exact hw j sym
      · have he : data d = previous (some j) (Cell.previous d i) sym := by
          simp only [data, hc, ite_false]
        rw [he]
        exact hp _ _ _
    have h := count_selectDirection (workMove j) data (hm j) hd
    change ((active j).mux (selectDirection (workMove j) data)
      (.constant (decide (Symbol.blank = sym)))).net.count ≤ _
    simp only [BooleanNetwork.count_mux, BooleanNetwork.count_constant]
    have := ha j
    omega

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

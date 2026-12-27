-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramActionBits
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarCertificateCounts
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTreeTables
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementNewWeightPadding
import OAI.Computability.QuantumFactoring.WordResize
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedCellCircuit

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchRootCost.lean
section

/-! # Arithmetic input cost and height of a rooted triangulation

A boundary side multiplies one scalar edge check by one corner entry. A triangle
uses that scalar check whenever its three endpoint pairs agree, and zero otherwise.
The number of polygon sides bounds the height after adding the closing root.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PlanarPatch

variable {F I V : Type*} [Field F] {d : V → ℕ}

namespace CornerTable

/-- Each corner entry is given by an arithmetic formula of weight at most `C`. -/
def FormulaBound {A : Type*} (C : ℕ) : CornerTable (MvPolynomial I F) d A → Prop
  | .scalar f => ∀ a, HasFormula C (f a)
  | .stub _ f => ∀ a c, HasFormula C (f a c)

theorem sideTree_formulaBound {A B : Type*} [Fintype A] [Fintype B] {C : ℕ}
    (U : CornerTable (MvPolynomial I F) d A) (E : A → B → MvPolynomial I F)
    (hU : U.FormulaBound C) (hE : ∀ a b, HasFormula 1 (E a b)) :
    (U.sideTree E).FormulaBound (C+1) := by
  cases U with
  | scalar f =>
    intro k
    exact ((hE _ _).mul (hU _)).mono (by omega)
  | stub v f =>
    intro k c
    exact ((hE _ _).mul (hU _ c)).mono (by omega)

end CornerTable

namespace Triangulation

variable {lo hi q C : ℕ} (T : Triangulation lo hi) (S : ℕ → Type*) [∀ i, Fintype (S i)]

theorem orderedTree_height_lt {K : Type*} [CommSemiring K] (U : ∀ i, CornerTable K d (S i))
    (E : ∀ i j, S i → S j → K) : (T.orderedTree S U E).height < hi-lo := by
  induction T with
  | side i =>
    cases h : U i <;> simp [orderedTree, h, CornerTable.sideTree, OrderedTensorTree.height]
  | split hl hr L R il ir =>
    simp only [orderedTree, OrderedTensorTree.height]
    omega

theorem rootedTree_height_le {K : Type*} [CommSemiring K] (U : ∀ i, CornerTable K d (S i))
    (E : ∀ i j, S i → S j → K) (A : Fin q → S hi → K) :
    (T.rootedTree S U E A).height ≤ hi-lo :=
  T.orderedTree_height_lt S U E

variable (U : ∀ i, CornerTable (MvPolynomial I F) d (S i))
    (E : ∀ i j, S i → S j → MvPolynomial I F)

theorem orderedTree_formulaBound
    (hU : ∀ i, lo ≤ i → i < hi → (U i).FormulaBound C)
    (hE : ∀ i j, (i,j) ∈ T.edges → ∀ a b, HasFormula 1 (E i j a b)) :
    (T.orderedTree S U E).FormulaBound (C+1) := by
  induction T with
  | side i =>
    exact (U i).sideTree_formulaBound _ (hU i le_rfl (by omega)) (hE i (i+1) (root_mem _))
  | @split i m j hl hr L R il ir =>
    refine ⟨?_, il (fun a ha hb ↦ hU a ha (hb.trans hr)) ?_,
      ir (fun a ha hb ↦ hU a (hl.le.trans ha) hb) ?_⟩
    · intro a b c
      unfold pairingTable triangleTable
      split
      · exact (hE i j (root_mem _) _ _).mono (by omega)
      · simpa using (HasFormula.const (I := I) (0 : F)).mono (Nat.succ_le_succ (Nat.zero_le C))
    · exact fun a b he ↦ hE a b (split_hasEdge.mpr (Or.inr (Or.inl he)))
    · exact fun a b he ↦ hE a b (split_hasEdge.mpr (Or.inr (Or.inr he)))

theorem rootedTree_formulaBound (A : Fin q → S hi → MvPolynomial I F)
    (hU : ∀ i, lo ≤ i → i < hi → (U i).FormulaBound C)
    (hE : ∀ i j, (i,j) ∈ T.edges → ∀ a b, HasFormula 1 (E i j a b))
    (hA : ∀ o a, HasFormula C (A o a)) : (T.rootedTree S U E A).FormulaBound (C+1) :=
  ⟨fun o k ↦ (hA o (statePair (S lo) (S hi) k).2).mono (Nat.le_succ _), T.orderedTree_formulaBound S U E hU hE⟩

end Triangulation
end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/BoundedPatchReplacementClosure.lean
section

/-! # Closing the named stubs of a patch

Each stub acquires its own polygon vertex carrying an identity matrix. The
old vertices and the stub vertices can occupy any prescribed polygon sites.
Closing the stubs this way does not change the value for any boundary indices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
noncomputable section

namespace PortGraph

open PlanarPatch

variable {V E B J : Type*} (G : PortGraph V E) (attach : B → V) (order : V ⊕ B ≃ J)

/-- The closed incidence graph, with a new wire leading to each named stub. -/
def closeStubs : PortGraph J (E ⊕ B) where
  tail := Sum.elim (fun e => order (.inl (G.tail e))) (fun b => order (.inl (attach b)))
  head := Sum.elim (fun e => order (.inl (G.head e))) (fun b => order (.inr b))

@[simp] theorem closeStubs_vertex_inl (e : E) (b : Bool) :
    (G.closeStubs attach order).vertex (.inl e) b = order (.inl (G.vertex e b)) := by cases b <;> rfl

/-- Local ports of the closed graph correspond exactly to the old internal ports and stubs. -/
def closeOriginalPorts (v : V) : G.Port v ⊕ {b // attach b = v} ≃
    (G.closeStubs attach order).Port (order (.inl v)) where
  toFun
    | .inl p => ⟨(.inl p.1.1, p.1.2), by simp [p.2]⟩
    | .inr b => ⟨(.inr b.1, false), congrArg (fun t => order (.inl t)) b.2⟩
  invFun p := by
    obtain ⟨⟨e,b⟩,h⟩ := p
    rcases e with e | s
    · exact .inl ⟨(e,b), by simpa using h⟩
    · cases b with
      | false => exact .inr ⟨s, Sum.inl.inj (order.injective h)⟩
      | true => cases order.injective h
  left_inv p := by rcases p with ⟨⟨e,b⟩,h⟩ | ⟨s,h⟩ <;> rfl
  right_inv p := by
    obtain ⟨⟨e,b⟩,h⟩ := p
    rcases e with e | s
    · rfl
    · cases b with
      | false => rfl
      | true => cases order.injective h

def closeStubPort (b : B) : (G.closeStubs attach order).Port (order (.inr b)) :=
  ⟨(.inr b, true),rfl⟩

theorem eq_closeStubPort (b : B) (p : (G.closeStubs attach order).Port (order (.inr b))) :
    p = G.closeStubPort attach order b := by
  obtain ⟨⟨e,t⟩,h⟩ := p
  rcases e with e | s
  · simp at h
  · cases t with
    | false => cases order.injective h
    | true =>
      have := Sum.inr.inj (order.injective h)
      subst s
      rfl

/-- Tables with homogeneous internal and free indices. -/
abbrev StubTable (D R : Type*) :=
  (v : V) → (G.Port v → D) → ({b : B // attach b = v} → D) → R

/-- Sum the internal indices of a patch, holding its named exterior indices fixed. -/
def openValue {D R : Type*} [Fintype E] [Fintype V] [Fintype D] [CommSemiring R]
    (u : G.StubTable attach D R) (x : B → D) : R :=
  ∑ y : E → D, ∏ v, u v (G.atVertex y v) (fun b => x b.1)

def closedCorners {R : Type*} [CommSemiring R] {q : ℕ} (u : G.StubTable attach (Fin q) R)
    (i : J) : CornerTable R (fun _ : B => q) ((G.closeStubs attach order).Port i → Fin q) :=
  Equiv.piCongrLeft (fun i => CornerTable R (fun _ : B => q)
    ((G.closeStubs attach order).Port i → Fin q)) order
    (fun vb => match vb with
      | .inl v => .scalar (fun a => u v (fun p => a (G.closeOriginalPorts attach order v (.inl p)))
          (fun b => a (G.closeOriginalPorts attach order v (.inr b))))
      | .inr b => .stub b (fun a c => if a (G.closeStubPort attach order b) = c then 1 else 0)) i

@[simp] theorem closedCorners_inl {R : Type*} [CommSemiring R] {q : ℕ}
    (u : G.StubTable attach (Fin q) R) (v : V) :
    G.closedCorners attach order u (order (.inl v)) =
    .scalar (fun a => u v (fun p => a (G.closeOriginalPorts attach order v (.inl p)))
      (fun b => a (G.closeOriginalPorts attach order v (.inr b)))) := by
  apply Equiv.piCongrLeft_apply_apply

@[simp] theorem closedCorners_inr {R : Type*} [CommSemiring R] {q : ℕ}
    (u : G.StubTable attach (Fin q) R) (b : B) :
    G.closedCorners attach order u (order (.inr b)) =
    .stub b (fun a c => if a (G.closeStubPort attach order b) = c then 1 else 0) := by
  apply Equiv.piCongrLeft_apply_apply

/-- The identity at each new vertex pins exactly one wire. This applies to loops
and parallel edges in the original graph without changing their multiplicity. -/
theorem openValue_eq_closed {R : Type*} [CommSemiring R] [Fintype E] [Fintype V] [Fintype B]
    [Fintype J] {q : ℕ} (u : G.StubTable attach (Fin q) R) (x : B → Fin q) :
    G.openValue attach u x = (G.closeStubs attach order).contraction (A := fun _ => Fin q)
      (fun i => (G.closedCorners attach order u i).value x) := by
  unfold openValue contraction
  symm
  let T (a : E ⊕ B → Fin q) := ∏ i, (G.closedCorners attach order u i).value x
    ((G.closeStubs attach order).atVertex a i)
  trans ∑ a, T a
  · exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  trans ∑ yz : (E → Fin q) × (B → Fin q), T (Sum.elim yz.1 yz.2)
  · exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow E B (Fin q)) _ _ (fun a => by
      congr 1
      funext i
      cases i <;> rfl)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  have split (z : B → Fin q) :
      (∏ v, (G.closedCorners attach order u v).value x
        ((G.closeStubs attach order).atVertex (Sum.elim y z) v)) =
      (∏ v, u v (G.atVertex y v) (fun b => z b.1)) *
      ∏ b, (if z b = x b then (1:R) else 0) := by
    rw [← order.prod_comp (fun v => (G.closedCorners attach order u v).value x
      ((G.closeStubs attach order).atVertex (Sum.elim y z) v)), Fintype.prod_sum_type]
    simp only [closedCorners_inl, closedCorners_inr, CornerTable.value]
    rfl
  change ∑ z : B → Fin q, (∏ v, (G.closedCorners attach order u v).value x
      ((G.closeStubs attach order).atVertex (Sum.elim y z) v)) = _
  simp_rw [split, Fintype.prod_boole, ← funext_iff]
  simp

/-- The cyclic polygon order lists precisely the named stubs, skipping ordinary vertices. -/
def stubLabel (order : V ⊕ B ≃ J) (i : J) : Option B :=
  (order.symm i).elim (fun _ => none) some

theorem closedCorners_label {R : Type*} [CommSemiring R] {q : ℕ}
    (u : G.StubTable attach (Fin q) R) (i : J) :
    (G.closedCorners attach order u i).label = stubLabel order i := by
  obtain ⟨v,rfl⟩ := order.surjective i
  cases v <;> simp [stubLabel, CornerTable.label]

theorem closedCorners_formula {F I : Type*} [Field F] {q : ℕ}
    (u : G.StubTable attach (Fin q) (MvPolynomial I F))
    (hu : ∀ v a s, HasFormula 1 (u v a s)) (i : J) :
    (G.closedCorners attach order u i).FormulaBound 1 := by
  obtain ⟨v,rfl⟩ := order.surjective i
  cases v with
  | inl v => rw [closedCorners_inl]; exact fun a => hu _ _ _
  | inr b =>
    rw [closedCorners_inr]
    intro a c
    dsimp only
    split
    · simpa using HasFormula.const (I := I) (1 : F)
    · simpa using HasFormula.const (I := I) (0 : F)

variable [Fintype V] [Fintype B] [Fintype E]

/-- All original ports, including two per loop and one per boundary stub. -/
theorem total_ports_with_stubs :
    ∑ v, (Fintype.card (G.Port v) + Fintype.card {b // attach b = v}) =
      Fintype.card E * 2 + Fintype.card B := by
  rw [Finset.sum_add_distrib, ← Fintype.card_sigma, ← Fintype.card_sigma,
    Fintype.card_congr (Equiv.sigmaFiberEquiv fun t : E × Bool => G.vertex t.1 t.2),
    Fintype.card_congr (Equiv.sigmaFiberEquiv attach), Fintype.card_prod, Fintype.card_bool]

theorem closed_size_bounds {K : ℕ} (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4) :
    Fintype.card (V ⊕ B) ≤ 5*K ∧ Fintype.card (E ⊕ B) ≤ 4*K := by
  have hp := G.total_ports_with_stubs attach
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hdeg v)
  rw [hp] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  change Fintype.card E * 2 + Fintype.card B ≤ Fintype.card V * 4 at h
  simp only [Fintype.card_sum]
  omega

omit [Fintype V] in
theorem closed_degree_le (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (i : J) : Fintype.card ((G.closeStubs attach order).Port i) ≤ 4 := by
  obtain ⟨v,rfl⟩ := order.surjective i
  cases v with
  | inl v =>
    rw [← Fintype.card_congr (G.closeOriginalPorts attach order v), Fintype.card_sum]
    exact hdeg v
  | inr b =>
    let : Unique ((G.closeStubs attach order).Port (order (.inr b))) :=
      { default := G.closeStubPort attach order b, uniq := G.eq_closeStubPort attach order b }
    rw [Fintype.card_unique]
    decide

omit [Fintype V] [Fintype E] in
/-- Reading once around the polygon sees every stub exactly once. -/
theorem stubOrder_complete {n : ℕ} (order : V ⊕ B ≃ Fin n) :
    let l := (List.finRange n).filterMap (stubLabel order)
    l.Nodup ∧ (∀ b, b ∈ l) ∧ l.length = Fintype.card B := by
  intro l
  have inv {i : Fin n} {b : B} (h : b ∈ stubLabel order i) : i = order (.inr b) := by
    obtain ⟨v,rfl⟩ := order.surjective i
    cases v with
    | inl a => simp [stubLabel] at h
    | inr c =>
      have : c = b := by simpa [stubLabel, eq_comm] using h
      rw [this]
  have hn : l.Nodup := (List.nodup_finRange n).filterMap
    (fun i j b hi hj => (inv hi).trans (inv hj).symm)
  have hmem (b : B) : b ∈ l := List.mem_filterMap.mpr
    ⟨order (.inr b), List.mem_finRange _, by simp [stubLabel]⟩
  refine ⟨hn,hmem,?_⟩
  rw [← List.toFinset_card_of_nodup hn, show l.toFinset = Finset.univ by ext b; simp [hmem], Finset.card_univ]

omit [Fintype V] [Fintype E] in
theorem nonroot_stub_count {n : ℕ} (order : V ⊕ B ≃ Fin (n+1)) {b : B}
    (hb : order (.inr b) = Fin.last n) :
    ((List.finRange n).filterMap (fun i => stubLabel order i.castSucc)).length + 1 = Fintype.card B := by
  have h := (stubOrder_complete order).2.2
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map] at h
  have hlabel : stubLabel order (Fin.last n) = some b := by simp [← hb,stubLabel]
  simpa only [List.filterMap_cons, hlabel, Function.comp_def,
    List.filterMap_nil, List.length_append, List.length_cons, List.length_nil] using h

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/BoundedPatchReplacementOrder.lean
section

/-! # Realizing a prescribed stub order by a polygon numbering -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph

variable {V B : Type*} {m b : ℕ}

def polygonOrder (old : V ≃ Fin m) (stubs : B ≃ Fin (b+1)) :
    V ⊕ B ≃ Fin (m+b+1) := (old.sumCongr stubs).trans finSumFinEquiv

@[simp] theorem polygonOrder_root (old : V ≃ Fin m) (stubs : B ≃ Fin (b+1)) :
    polygonOrder old stubs (.inr (stubs.symm (Fin.last b))) = Fin.last (m+b) := by
  simp [polygonOrder, finSumFinEquiv_apply_right]

theorem polygonOrder_stubs (old : V ≃ Fin m) (stubs : B ≃ Fin (b+1)) :
    (List.finRange (m+b)).filterMap (fun i => stubLabel (polygonOrder old stubs) i.castSucc) =
      (List.finRange b).map (fun i => stubs.symm i.castSucc) := by
  have split : List.finRange (m+b) =
      (List.finRange m).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd m) := by
    have he : (fun i : Fin m => Fin.castLE (Nat.le_add_right m b) i) = Fin.castAdd b :=
      funext (fun _ => Fin.ext rfl)
    simpa [List.ofFn_eq_map, he] using (List.ofFn_add (f := id (α := Fin (m+b))))
  rw [split,List.filterMap_append,List.filterMap_map,List.filterMap_map]
  have hl (i : Fin m) : stubLabel (polygonOrder old stubs) (i.castAdd b).castSucc = none := by
    have pos : (i.castAdd b).castSucc = polygonOrder old stubs (.inl (old.symm i)) := by
      simp [polygonOrder, finSumFinEquiv_apply_left]
      rfl
    simp [pos,stubLabel]
  have hr (i : Fin b) : stubLabel (polygonOrder old stubs) (Fin.natAdd m i).castSucc =
      some (stubs.symm i.castSucc) := by
    have pos : (Fin.natAdd m i).castSucc = polygonOrder old stubs (.inr (stubs.symm i.castSucc)) := by
      simp [polygonOrder, finSumFinEquiv_apply_right]
    simp [pos,stubLabel]
  have hnone : (List.finRange m).filterMap
      ((fun i : Fin (m+b) => stubLabel (polygonOrder old stubs) i.castSucc) ∘ Fin.castAdd b) = [] :=
    List.filterMap_eq_nil_iff.mpr (fun i _ => hl i)
  rw [hnone, List.nil_append]
  have hh : (fun i : Fin (m+b) => stubLabel (polygonOrder old stubs) i.castSucc) ∘ Fin.natAdd m =
      some ∘ (fun i : Fin b => stubs.symm i.castSucc) := funext hr
  rw [hh, List.filterMap_eq_map]

end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedFrameEncoding.lean
section

/-! # Boolean wires for a signed-machine frame

The control has a wire for each halt value and each program state. Each
tape cell has one wire for each of the three possible symbols. The input
tape is indexed by `none` and the work tapes by `some`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine ExactQuantumFactoring

local instance : Fintype Output := ⟨{.zero, .pos, .neg}, by intro o; cases o <;> simp⟩
local instance : Fintype Symbol := ⟨{.blank, .zero, .one}, by intro s; cases s <;> simp⟩

/-- Control and tape-cell indicator wires in a frame of radius `r`. -/
abbrev FrameWire (n r : ℕ) := (Output ⊕ Fin (n+1)) ⊕ (Option (Fin n) × Cell r × Symbol)

instance instFintypeFrameWire (n r : ℕ) : Fintype (FrameWire n r) :=
  inferInstanceAs (Fintype ((Output ⊕ Fin (n+1)) ⊕ (Option (Fin n) × Cell r × Symbol)))

/-- The number of tests stored in the encoded frame. -/
theorem frameWire_card (n r : ℕ) :
    Fintype.card (FrameWire n r) = 3 + (n+1) + (n+1) * ((2*r+1)*3) := by
  have ho : Fintype.card Output = 3 := by decide
  have hs : Fintype.card Symbol = 3 := by decide
  simp [FrameWire, Cell, ho, hs]

/-- Read one control or tape test. A state beyond the bounded program range
has no active state wire. -/
def Frame.encode {n r : ℕ} (f : Frame n r) : FrameWire n r → Bool
  | .inl (.inl o) => decide (f.control = .inl o)
  | .inl (.inr q) => decide (f.control = .inr q.val)
  | .inr (t, i, s) => decide (f.cells t i = s)

/-- The same encoding indexed by the physical wire number. -/
noncomputable def Frame.encodeBits {n r : ℕ} (f : Frame n r) :
    Fin (Fintype.card (FrameWire n r)) → Bool :=
  f.encode ∘ (Fintype.equivFin (FrameWire n r)).symm

@[simp] theorem Frame.encodeBits_wire {n r : ℕ} (f : Frame n r) (w : FrameWire n r) :
    f.encodeBits (Fintype.equivFin _ w) = f.encode w := by simp [Frame.encodeBits]

/-- A static read selects an existing wire in a packed frame. -/
noncomputable def frameRead {n r : ℕ} (w : FrameWire n r) :
    BooleanNetwork (Fintype.card (FrameWire n r)) 1 :=
  .bit (Fintype.equivFin _ w)

@[simp] theorem frameRead_eval {n r : ℕ} (w : FrameWire n r) (f : Frame n r) :
    (frameRead w).eval f.encodeBits 0 = f.encode w := by simp [frameRead]

@[simp] theorem frameRead_count {n r : ℕ} (w : FrameWire n r) :
    (frameRead w).net.count = 0 := rfl

/-- Pack one Boolean network per frame wire into a single multi-output network. -/
noncomputable def framePack {a n r : ℕ} (g : FrameWire n r → BooleanNetwork a 1) :
    BooleanNetwork a (Fintype.card (FrameWire n r)) :=
  .vector (fun i => g ((Fintype.equivFin (FrameWire n r)).symm i))

@[simp] theorem framePack_eval {a n r : ℕ} (g : FrameWire n r → BooleanNetwork a 1)
    (x : Fin a → Bool) (w : FrameWire n r) :
    (framePack g).eval x (Fintype.equivFin _ w) = (g w).eval x 0 := by simp [framePack]

theorem framePack_eval_encodeBits {a n r : ℕ} (g : FrameWire n r → BooleanNetwork a 1)
    (x : Fin a → Bool) (f : Frame n r) (hg : ∀ w, (g w).eval x 0 = f.encode w) :
    (framePack g).eval x = f.encodeBits := by
  funext i
  obtain ⟨w, rfl⟩ := (Fintype.equivFin (FrameWire n r)).surjective i
  rw [framePack_eval, Frame.encodeBits_wire, hg]

theorem framePack_count {a n r C : ℕ} (g : FrameWire n r → BooleanNetwork a 1)
    (h : ∀ w, (g w).net.count ≤ C) :
    (framePack g).net.count ≤ Fintype.card (FrameWire n r) * C :=
  BooleanNetwork.count_vector_le _ fun _ => h _

/-- An initial-row cell reads a fixed input literal, or a constant for a
blank or out-of-range position. -/
private def initialCellCircuit {n : ℕ} (z : ℤ) (s : Symbol) : BooleanNetwork n 1 :=
  if hz : 0 ≤ z ∧ z.toNat < n then
    match s with
    | .blank => .constant false
    | .zero => (BooleanNetwork.bit ⟨z.toNat, hz.2⟩).bnot
    | .one => .bit ⟨z.toNat, hz.2⟩
  else .constant (decide (Symbol.blank = s))

private theorem initialCellCircuit_eval {n : ℕ} (x : Fin n → Bool) (z : ℤ) (s : Symbol) :
    (initialCellCircuit (n := n) z s).eval x 0 = decide (initialSymbol x z = s) := by
  by_cases hz : 0 ≤ z ∧ z.toNat < n
  · cases s <;> cases h : x ⟨z.toNat, hz.2⟩ <;> simp [initialCellCircuit, initialSymbol, hz, h]
  · simp [initialCellCircuit, initialSymbol, hz]

private theorem initialCellCircuit_count {n : ℕ} (z : ℤ) (s : Symbol) :
    (initialCellCircuit (n := n) z s).net.count ≤ 1 := by
  by_cases hz : 0 ≤ z ∧ z.toNat < n
  · have heq : initialCellCircuit (n := n) z s =
        (match s with
         | .blank => .constant false
         | .zero => (BooleanNetwork.bit ⟨z.toNat, hz.2⟩).bnot
         | .one => .bit ⟨z.toNat, hz.2⟩) := dite_eq_left hz
    rw [heq]
    cases s <;> simp
  · have heq : initialCellCircuit (n := n) z s = .constant (decide (Symbol.blank = s)) := dite_eq_right hz
    rw [heq]
    simp

private def initialWireCircuit {n r : ℕ} : FrameWire n r → BooleanNetwork n 1
  | .inl (.inl _) => .constant false
  | .inl (.inr q) => .constant (decide (0 = q.val))
  | .inr (none, i, s) => initialCellCircuit i.position s
  | .inr (some _, _, s) => .constant (decide (Symbol.blank = s))

/-- Circuit filling the whole radius-`r` initial tableau row from the public input. -/
noncomputable def initialFrameCircuit (n r : ℕ) :
    BooleanNetwork n (Fintype.card (FrameWire n r)) :=
  framePack initialWireCircuit

theorem initialFrameCircuit_eval (n r : ℕ) (x : Fin n → Bool) :
    (initialFrameCircuit n r).eval x = (Frame.initial (r := r) x).encodeBits := by
  funext i
  obtain ⟨w, rfl⟩ := (Fintype.equivFin (FrameWire n r)).surjective i
  rw [initialFrameCircuit, framePack_eval, Frame.encodeBits_wire]
  rcases w with (o | q) | ⟨(_ | j), i, s⟩ <;>
    simp [Frame.encode, Frame.initial, initialWireCircuit, initialCellCircuit_eval] <;> rfl

theorem initialFrameCircuit_count (n r : ℕ) :
    (initialFrameCircuit n r).net.count ≤ Fintype.card (FrameWire n r) := by
  apply (framePack_count (C := 1) _ ?_).trans (Nat.mul_one _).le
  rintro ((o | q) | ⟨(_ | j), i, s⟩) <;> simp [initialWireCircuit, initialCellCircuit_count]

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedVerifierBudget.lean
section

/-! # Polynomial resource bounds for the full signed verifier clock -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

/-- On radius `r < n^100`, a per-tick polynomial in `n+r+2` stays polynomial in
`n` after summing the entire clock. This also accounts for guesses, the
initial row, and both occurrences of the final decoder check. -/
theorem verifierBudget_le {n h cost check P a C b : ℕ} (hn : 1 ≤ n)
    (stepCost : Fin (n^100) → ℕ) (hh : h ≤ 100*(n+2)^3)
    (hcheck : check ≤ P*(n+2)^a)
    (hstep : ∀ r, stepCost r ≤ C*(n + r.val + 2)^b)
    (hcost : cost ≤ Fintype.card (FrameWire n (n^100)) +
      (∑ r, stepCost r) + 2*(check+1)) :
    n + (h+n^100) + cost + 1 ≤
      (3000 + C*4^b + 2*P*3^a) * n^(100*(4+a+b)) := by
  let T := n^100
  let D := 100*(4+a+b)
  let Q := n^D
  have comp (k : ℕ) (hk : k ≤ D) : n^k ≤ Q := Nat.pow_le_pow_right hn hk
  have hnT : n ≤ T := by simpa [T] using Nat.pow_le_pow_right hn (show 1 ≤ 100 by decide)
  have hT : 1 ≤ T := hn.trans hnT
  have hQ : 1 ≤ Q := by simpa using comp 0 (Nat.zero_le D)
  have htQ : T ≤ Q := comp 100 (by dsimp [D]; omega)
  have h2Q : T^2 ≤ Q := by
    dsimp only [T]
    rw [← pow_mul]
    exact comp _ (by dsimp [D]; omega)
  have h3Q : n^3 ≤ Q := comp 3 (by dsimp [D]; omega)
  have haQ : n^a ≤ Q := comp a (by dsimp [D]; omega)
  have hbQ : T^(b+1) ≤ Q := by
    dsimp only [T]
    rw [← pow_mul]
    exact comp _ (by dsimp [D]; omega)
  have nsmall : n+2 ≤ 3*n := by omega
  have hguess : h ≤ 2700*Q := calc
    h ≤ 100*(3*n)^3 := hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nsmall _))
    _ = 2700*n^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h3Q
  have hparse : check ≤ P*3^a*Q := calc
    check ≤ P*(3*n)^a := hcheck.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nsmall _))
    _ = P*3^a*n^a := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ haQ
  have hf : Fintype.card (FrameWire n (n^100)) ≤ 23*Q := calc
    _ = 3+(n+1)+(n+1)*((2*T+1)*3) := frameWire_card _ _
    _ ≤ 3+(T+1)+(T+1)*((2*T+1)*3) := by gcongr
    _ ≤ 23*T^2 := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ h2Q
  have hrs (r : Fin (n^100)) : n+r.val+2 ≤ 4*T := by
    have hr : r.val < T := r.isLt
    omega
  have hs : (∑ r, stepCost r) ≤ C*4^b*Q := calc
    _ ≤ ∑ _ : Fin (n^100), C*(4*T)^b :=
      Finset.sum_le_sum fun r _ => (hstep r).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hrs r) _))
    _ = T * (C*(4*T)^b) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    _ = C*4^b*T^(b+1) := by rw [mul_pow, pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hbQ
  have hnQ := hnT.trans htQ
  change n + (h + T) + cost + 1 ≤ (3000 + C*4^b + 2*P*3^a)*Q
  nlinarith only [hcost, hguess, hparse, hf, hs, hnQ, htQ, hQ]

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedFrameCircuit.lean
section

/-! # Boolean circuit for one complete signed-machine tableau row

The table lookup uses the old control state and tape heads. Each candidate
transition computes one requested bit of the narrower row, and the priority
lookup selects the first matching instruction. An unmatched rule or a one
bit on a forced tick halts the run with zero. A halted run accepts only
subsequent zero padding.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram

open SignedMachine ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork
variable {a n r : ℕ}

private def haltBit (o : Output) (w : FrameWire n r) : BooleanNetwork a 1 :=
  constant ((Frame.halted n r o).encode w)

private def moveBit (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (j : Fin n) (p : Bool)
    (w : FrameWire n r) : BooleanNetwork a 1 :=
  match w with
  | .inl (.inl _) => constant false
  | .inl (.inr state) => A.state j p state
  | .inr (t,i,s) => cellUpdateNet (fun t k s => prev (.inr (t,k,s)))
      (A.inputMove j p) (A.workMove j p) (A.workWrite j p) W.tapeActive t i s

private def rowBit (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1)
    (j : Fin n) (w : FrameWire n r) : BooleanNetwork a 1 :=
  let immediate := mux (A.out j .zero) (haltBit .zero w)
    (mux (A.out j .pos) (haltBit .pos w) (haltBit .neg w))
  let d := moveBit prev W A j false w
  let b := moveBit prev W A j true w
  mux (A.kind j 0) (mux choice (haltBit .zero w) immediate)
    (mux (A.kind j 1) (mux choice (haltBit .zero w) d) (mux choice b d))

/-- A circuit for one requested output bit of a machine tick, including
previously halted configurations and a missing table row. -/
def frameTickBit (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1)
    (w : FrameWire n r) : BooleanNetwork a 1 :=
  mux (prev (.inl (.inl .zero))) (haltBit .zero w) <|
    mux (prev (.inl (.inl .pos))) (mux choice (haltBit .zero w) (haltBit .pos w)) <|
      mux (prev (.inl (.inl .neg))) (mux choice (haltBit .zero w) (haltBit .neg w))
        (lookupBitNet W (fun j => rowBit prev W A choice j w) ((Frame.halted n r .zero).encode w))

/-- The complete new row is collected in the same one-hot wire format as
the preceding configuration. -/
def frameStepNet (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1) :
    BooleanNetwork a (Fintype.card (FrameWire n r)) :=
  framePack (frameTickBit prev W A choice)

/-- Soundness of the state/head key tests is needed only when the old
configuration is running. The encoded program contains bounded states. -/
def Frame.lookupAgrees (f : Frame n (r+1)) (t : Table n) (x : Fin a → Bool)
    (W : LookupSignals n a) : Prop :=
  ∀ q, f.control = .inr q → ∃ hq : q < n+1,
    W.Agrees x t ⟨q,hq⟩ (f.cells none (Cell.center (r+1)))
      (fun j => f.cells (some j) (Cell.center (r+1)))

private theorem moveBit_eval (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (x : Fin a → Bool) (t : Table n)
    (f : Frame n (r+1)) (ha : A.Agrees x t)
    (hp : ∀ w, (prev w).eval x 0 = f.encode w)
    (ht : ∀ j, (W.tapeActive j).eval x 0 = decide (j.val < t.tapes.val))
    (j : Fin n) (p : Bool) (w : FrameWire n r) :
    (moveBit prev W A j p w).eval x 0 =
      (f.advance (((t.row j).next p).transition t.tapes)).encode w := by
  rcases w with (o | state) | ⟨tape,i,s⟩
  · simp [moveBit, Frame.encode, Frame.advance]
  · simp [moveBit, Frame.encode, Frame.advance, Move.transition, ha.state, Fin.ext_iff]
  · exact eval_cellUpdateNet _ _ _ _ _ x f ((t.row j).next p) t.tapes
      (fun t k s => hp (.inr (t,k,s)))
      (ha.inputMove j p) (ha.workMove j p) (ha.workWrite j p) ht tape i s

private theorem rowBit_eval (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1)
    (x : Fin a → Bool) (t : Table n) (f : Frame n (r+1)) (ha : A.Agrees x t)
    (hp : ∀ w, (prev w).eval x 0 = f.encode w)
    (ht : ∀ j, (W.tapeActive j).eval x 0 = decide (j.val < t.tapes.val))
    (j : Fin n) (w : FrameWire n r) :
    (rowBit prev W A choice j w).eval x 0 =
      (f.applyAction (choice.eval x 0) (some ((t.row j).action t.tapes))).encode w := by
  have hm := moveBit_eval prev W A x t f ha hp ht j
  simp only [rowBit, eval_mux, haltBit, eval_constant, ha.kind, ha.out, hm, Row.action]
  by_cases h₀ : (t.row j).kind = 0
  · cases ho : (t.row j).out <;> cases hc : choice.eval x 0 <;> simp [h₀,Frame.applyAction]
  · by_cases h₁ : (t.row j).kind = 1 <;> cases hc : choice.eval x 0 <;> simp [h₀,h₁,Frame.applyAction]

theorem frameTickBit_eval (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1)
    (x : Fin a → Bool) (t : Table n) (f : Frame n (r+1))
    (ha : A.Agrees x t) (hp : ∀ w, (prev w).eval x 0 = f.encode w)
    (hw : f.lookupAgrees t x W) (w : FrameWire n r) :
    (frameTickBit prev W A choice w).eval x 0 = (f.tick t (choice.eval x 0)).encode w := by
  cases hctrl : f.control with
  | inl o =>
    cases o <;> cases hb : choice.eval x 0 <;>
      simp [frameTickBit, hp, Frame.encode, hctrl, haltBit, Frame.tick, hb]
  | inr q =>
    obtain ⟨hq, hqa⟩ := hw q hctrl
    let q' : Fin (n+1) := ⟨q,hq⟩
    let u := f.cells none (Cell.center (r+1))
    let v := fun j => f.cells (some j) (Cell.center (r+1))
    have key := firstRow_action t q' u v
    change (f.lookup t q).map Rule.action = _ at key
    have hn (o : Output) : (prev (.inl (.inl o))).eval x 0 = false := by
      rw [hp]
      simp [Frame.encode, hctrl]
    simp only [frameTickBit, eval_mux, hn, Bool.false_eq_true, ite_false, Frame.tick, hctrl, key]
    rw [lookupBitNet_eval _ _ _ _ t q' u v hqa]
    cases firstRow t q' u v with
    | none => simp only [Option.map_none, Option.getD_none, Frame.applyAction]
    | some j =>
      simp only [Option.map_some, Option.getD_some]
      exact rowBit_eval prev W A choice x t f ha hp hqa.tape j w

/-- Bitwise correctness for all three symbol codes, every state code and every
halting result of the complete successor row. -/
theorem frameStepNet_eval (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1)
    (x : Fin a → Bool) (t : Table n) (f : Frame n (r+1))
    (ha : A.Agrees x t) (hp : ∀ w, (prev w).eval x 0 = f.encode w)
    (hw : f.lookupAgrees t x W) (w : FrameWire n r) :
    (frameStepNet prev W A choice).eval x ((Fintype.equivFin (FrameWire n r)) w) =
      (f.tick t (choice.eval x 0)).encode w := by
  rw [frameStepNet, framePack_eval]
  exact frameTickBit_eval prev W A choice x t f ha hp hw w

/-- Vector form for composing successive rows of the tableau. -/
theorem frameStepNet_eval_encodeBits (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1)
    (x : Fin a → Bool) (t : Table n) (f : Frame n (r+1))
    (ha : A.Agrees x t) (hp : ∀ w, (prev w).eval x 0 = f.encode w)
    (hw : f.lookupAgrees t x W) :
    (frameStepNet prev W A choice).eval x = (f.tick t (choice.eval x 0)).encodeBits := by
  funext i
  obtain ⟨w, rfl⟩ := (Fintype.equivFin _).surjective i
  rw [Frame.encodeBits_wire]
  exact frameStepNet_eval prev W A choice x t f ha hp hw w

private theorem moveBit_count (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) {C : ℕ}
    (hp : ∀ w, (prev w).net.count ≤ C) (hw : W.Bounded C) (ha : A.Bounded C)
    (j : Fin n) (p : Bool) (w : FrameWire n r) :
    (moveBit prev W A j p w).net.count ≤ 24*(C+1) := by
  rcases w with (o | state) | ⟨tape,i,s⟩
  · simp only [moveBit, count_constant]; omega
  · exact (ha.state j p state).trans (by omega)
  · exact count_cellUpdateNet (fun t k s => prev (.inr (t,k,s)))
      (A.inputMove j p) (A.workMove j p) (A.workWrite j p) W.tapeActive C
      (fun t k s => hp (.inr (t,k,s))) (ha.inputMove j p) (ha.workMove j p)
      (ha.workWrite j p) hw.tape tape i s

private theorem rowBit_count (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1) {C : ℕ}
    (hp : ∀ w, (prev w).net.count ≤ C) (hw : W.Bounded C) (ha : A.Bounded C)
    (hc : choice.net.count ≤ C) (j : Fin n) (w : FrameWire n r) :
    (rowBit prev W A choice j w).net.count ≤ 160*(C+1) := by
  have h0 := moveBit_count prev W A hp hw ha j false w
  have h1 := moveBit_count prev W A hp hw ha j true w
  have hk0 := ha.kind j 0
  have hk1 := ha.kind j 1
  have ho0 := ha.out j .zero
  have hop := ha.out j .pos
  simp only [rowBit, count_mux, haltBit, count_constant]
  omega

/-- Explicit gate cost per output bit, including priority search over the table. -/
def frameTickBitBudget (n C : ℕ) : ℕ := lookupBitBudget n C (160*(C+1)) + 60*(C+1)

theorem frameTickBit_count (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1) {C : ℕ}
    (hp : ∀ w, (prev w).net.count ≤ C) (hw : W.Bounded C) (ha : A.Bounded C)
    (hc : choice.net.count ≤ C) (w : FrameWire n r) :
    (frameTickBit prev W A choice w).net.count ≤ frameTickBitBudget n C := by
  have h := lookupBitNet_count W _ ((Frame.halted n r .zero).encode w) hw
    (fun j => rowBit_count prev W A choice hp hw ha hc j w)
  have h0 := hp (.inl (.inl .zero))
  have hpos := hp (.inl (.inl .pos))
  have hneg := hp (.inl (.inl .neg))
  simp only [frameTickBitBudget, frameTickBit, count_mux, haltBit, count_constant]
  omega

/-- A polynomial number of Boolean gates realizes all the new cells and the
control simultaneously whenever its one-bit input tests have bounded size. -/
theorem frameStepNet_count (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1) {C : ℕ}
    (hp : ∀ w, (prev w).net.count ≤ C) (hw : W.Bounded C) (ha : A.Bounded C)
    (hc : choice.net.count ≤ C) :
    (frameStepNet prev W A choice).net.count ≤
      Fintype.card (FrameWire n r) * frameTickBitBudget n C := by
  apply framePack_count
  exact frameTickBit_count prev W A choice hp hw ha hc

end SignedProgram

end

end SpectralBooks
end LinearAlgebra
end OAI

end

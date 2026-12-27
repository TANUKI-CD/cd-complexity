-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellSparseExteriorUnique
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.FragmentRows
import OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder
import OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.DiagonalCompletedReader

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentCables.lean
section

/-! # The actual crossing cables in the public fragment stream

A positive cable triple at a sparse ID is read on each of the two passes.
Its relative address is the start of the corresponding supplied word in
that endpoint's cell. The absolute data address uses the cell-bank base
in the current host memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs BorderVNP.Cube RoutingISA ParseBatchSort
open scoped Classical

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (l : HostScatter.Layout) (mem : ℕ → ℕ)

/-- The four words of a real crossing-end descriptor, at the actual native
base for its receiving cell. -/
noncomputable def actualQuad (side : Bool) (e : N.CrossingEdge cell) : Quad :=
  let c := (endpointCell N cell side e).val
  let start := endpointRow N cell edgeID portID side e
  ⟨c,start,mem (l.cells+2*c+1)+start,N.width e.val⟩

/-- Geometry semantics of the two cable passes on a concrete post-write
memory. Every occupied and vacant sparse ordinal is accounted for. -/
structure CableRows : Prop where
  /-- The loops visit the complete sparse geometry rectangle. -/
  count : l.count = m
  /-- Each real crossing end reads its true ordinal, span and bank pointer. -/
  crossing : ∀ side (e : N.CrossingEdge cell), cable l mem side (edgeID e.val).val =
    if 0 < N.width e.val then some (actualQuad N cell edgeID portID l mem side e) else none
  /-- Internal wires and vacant ordinals contribute no fragment. -/
  unused : ∀ side (i : Fin m), i ∉ Set.range (CableTriples.wireOrd N cell edgeID) →
    cable l mem side i.val = none

variable {s d k w J A : ℕ} (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
    {old : Fin J → Fin s} {ports : Fin A → Fin n} {origin : ℕ} {geo : ℕ → ℕ}

private theorem ordinal_val (c : Fin C) (u : Supplied N cell c) (j : Fin (suppliedWidth N cell c u)) :
    (suppliedOrdinal N cell c edgeID portID u j).val =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) u + j.val := by
  dsimp only [suppliedOrdinal,CellSlabs.ordinal,Equiv.ofBijective,Equiv.coe_fn_mk,CellSlabs.start]
  apply congrArg (· + j.val)
  exact Finset.sum_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)

/-- The full typed cable image follows from the exported geometry fields and
preservation of their five cable words per sparse slot through later writes. -/
theorem CableRows.ofImage (rep : Represents N cell aux siteID edgeID portID F x)
    (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (img : Image F old ports x origin geo) (triples : l.cables = origin)
    (ends : l.relative = (bases origin m C J).ends) (count : l.count = m)
    (keep : ∀ a, origin ≤ a → a < origin+5*m → mem a = geo a) :
    CableRows N cell edgeID portID l mem := by
  have col (i : Fin m) (j : Fin 3) :
      mem (l.cables+3*i.val+j.val) = CableTriples.get (CableTriples.row F x i) j := by
    rw [triples,Nat.mul_comm 3,keep _ (by omega) (by have := i.isLt; have := j.isLt; omega)]
    exact img.cable i j
  have off (i : Fin m) (j : Fin 2) :
      mem (l.relative+2*i.val+j.val) =
        value fun b => (SuppliedOffsets.frame F).eval x (.inl (endpoint i j),b) := by
    rw [ends,Nat.mul_comm 2,keep _ (by dsimp [bases]; omega) (by dsimp [bases]; have := i.isLt; have := j.isLt; omega)]
    exact img.endAt i j
  refine ⟨count,?_,?_⟩
  · intro side e
    let i := edgeID e.val
    have raw := CableTriples.row_crossing N cell aux siteID edgeID portID F rep codes e
    change CableTriples.row F x i = _ at raw
    have wid : l.width mem i.val = (CableTriples.row F x i).width := col i 2
    by_cases nz : 0 < N.width e.val
    · rw [ite_eq_left nz]
      rw [ite_eq_right (Nat.ne_of_gt nz)] at raw
      have src : l.cell mem i.val false = (cell (N.src e.val)).val :=
        (col i 0).trans (congrArg (fun z => CableTriples.get z 0) raw)
      have dst : l.cell mem i.val true = (cell (N.dst e.val)).val :=
        (col i 1).trans (congrArg (fun z => CableTriples.get z 1) raw)
      have width : l.width mem i.val = N.width e.val := wid.trans (congrArg Cube.LabelIndex.Cable.width raw)
      have ne : l.cell mem i.val false ≠ l.cell mem i.val true := by
        rw [src,dst]
        exact fun h => e.property (Fin.ext h)
      have atCell : l.cell mem i.val side = (endpointCell N cell side e).val := by cases side; exact src; exact dst
      let z : Fin (N.width e.val) := ⟨0,nz⟩
      have atStart : mem (l.relative+2*i.val+side.toNat) = endpointRow N cell edgeID portID side e := by
        cases side
        · refine (off i 0).trans ?_
          exact Nat.add_right_cancel ((SuppliedOffsets.source_lane N cell aux siteID edgeID portID F rep fit e z).trans
            (ordinal_val N cell edgeID portID _ (.inl ⟨e,.inl rfl⟩) z))
        · refine (off i 1).trans ?_
          exact Nat.add_right_cancel ((SuppliedOffsets.dest_lane N cell aux siteID edgeID portID F rep fit e z).trans
            (ordinal_val N cell edgeID portID _ (.inl ⟨e,.inr rfl⟩) z))
      change cable l mem side i.val = _
      simp only [cable,ne,width,Nat.ne_of_gt nz,false_or,ite_false,HostScatter.Layout.dest,atCell,atStart,actualQuad]
    · have zero : N.width e.val = 0 := Nat.eq_zero_of_not_pos nz
      rw [ite_eq_left zero] at raw
      have h : l.width mem i.val = 0 := wid.trans (congrArg Cube.LabelIndex.Cable.width raw)
      change cable l mem side i.val = _
      simp [cable,h,nz]
  · intro side i empty
    have h := CableTriples.row_unused N cell aux siteID edgeID portID F rep codes i empty
    have zero : l.width mem i.val = 0 := (col i 2).trans (congrArg (fun z => CableTriples.get z 2) h)
    simp [cable,zero]

variable {N cell edgeID portID l mem}
variable (rows : CableRows N cell edgeID portID l mem)

include rows

/-- In the bounded loop a positive fragment is equivalent to one genuine
crossing cable at that sparse ID, with its exact supplied data pointer. -/
theorem cable_some_iff {i : ℕ} (hi : i < l.count) (side : Bool) (q : Quad) :
    cable l mem side i = some q ↔ ∃ e : N.CrossingEdge cell,
      (edgeID e.val).val = i ∧ 0 < N.width e.val ∧ q = actualQuad N cell edgeID portID l mem side e := by
  let j : Fin m := ⟨i,rows.count ▸ hi⟩
  constructor
  · intro found
    by_cases hit : j ∈ Set.range (CableTriples.wireOrd N cell edgeID)
    · obtain ⟨e,he⟩ := hit
      have idEq : (edgeID e.val).val = i := congrArg Fin.val he
      have lookup := rows.crossing side e
      rw [idEq,found] at lookup
      split at lookup <;> rename_i nz
      · exact ⟨e,idEq,nz,Option.some.inj lookup⟩
      · contradiction
    · exact False.elim (by have dead := rows.unused side j hit; change cable l mem side i = none at dead; rw [found] at dead; contradiction)
  · rintro ⟨e,rfl,h,rfl⟩
    rw [rows.crossing,ite_eq_left h]

/-- Every positive physical cable end occurs in its pass, at exactly its
true slab start and current cell-bank base. -/
theorem cablePass_cover (side : Bool) (e : N.CrossingEdge cell) (nz : 0 < N.width e.val) :
    actualQuad N cell edgeID portID l mem side e ∈ (List.range l.count).filterMap (cable l mem side) := by
  apply List.mem_filterMap.mpr
  exact ⟨(edgeID e.val).val,List.mem_range.mpr (rows.count ▸ (edgeID e.val).isLt),
    (rows.crossing side e).trans (ite_eq_left nz)⟩

/-- The selected endpoints are visited in sparse cable order in each pass.
Inside any receiving cell their entire bit intervals are ordered. -/
theorem cablePass_ordered (side : Bool) (c : ℕ) :
    ((List.range l.count).filterMap (cable l mem side)).Pairwise
      (fun a b => a.cell = c → b.cell = c → a.start+a.width ≤ b.start) := by
  apply List.pairwise_filterMap.mpr
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro i j hi hj lt a ha b hb ac bc
  obtain ⟨e,ei,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hi) side a).mp ha
  obtain ⟨f,fj,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hj) side b).mp hb
  apply endpointRow_le N cell edgeID portID side side e f (Fin.ext (ac.trans bc.symm))
  exact Nat.add_lt_add_left ((ei.trans_lt lt).trans_eq fj.symm) _

/-- Every source fragment precedes every destination fragment that enters
the same receiving cell, independently of their sparse edge IDs. -/
theorem source_dest_ordered (c : ℕ) {a b : Quad}
    (ha : a ∈ (List.range l.count).filterMap (cable l mem false))
    (hb : b ∈ (List.range l.count).filterMap (cable l mem true))
    (ac : a.cell = c) (bc : b.cell = c) : a.start+a.width ≤ b.start := by
  obtain ⟨i,hi,hi'⟩ := List.mem_filterMap.mp ha
  obtain ⟨j,hj,hj'⟩ := List.mem_filterMap.mp hb
  obtain ⟨e,_,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hi) false a).mp hi'
  obtain ⟨f,_,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hj) true b).mp hj'
  exact endpoint_source_before_dest N cell edgeID portID e f (Fin.ext (ac.trans bc.symm))

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentCableMemory.lean
section

/-! # The cable geometry image after an actual host-scatter run

The occupied and vacant cable rows are both read-only metadata of the
host program. Their preservation follows already from separation of each
write from its inputs, including when distinct output intervals overlap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open BorderVNP.Cube RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {l : HostScatter.Layout} {before after : ℕ → ℕ}

/-- The physical interval occupied by all cable triples and both endpoint
offsets is in the host's immutable input. -/
theorem cableRectangle_input (relative : l.relative = l.cables+3*l.count) {a : ℕ}
    (lo : l.cables ≤ a) (hi : a < l.cables+5*l.count) : l.Input before a := by
  by_cases triple : a < l.cables+3*l.count
  · let i := (a-l.cables)/3
    have bound : i < l.count := by dsimp [i]; omega
    have pos : a = l.cables+3*i ∨ a = l.cables+3*i+1 ∨ a = l.cables+3*i+2 := by
      dsimp [i]; omega
    refine ⟨i,bound,false,Or.inl ?_⟩
    rcases pos with h | h | h <;> simp [HostScatter.Layout.rowReads,h]
  · let i := (a-l.relative)/2
    have bound : i < l.count := by dsimp [i]; omega
    have pos : a = l.relative+2*i ∨ a = l.relative+2*i+1 := by dsimp [i]; omega
    rcases pos with h | h
    · exact ⟨i,bound,false,Or.inl (by simp [HostScatter.Layout.rowReads,h])⟩
    · exact ⟨i,bound,true,Or.inl (by simp [HostScatter.Layout.rowReads,h])⟩

/-- A frozen post-run image reads every word of the cable geometry from
the original geometry block. -/
theorem cableRectangle_frozen (frozen : l.Frozen before after)
    (relative : l.relative = l.cables+3*l.count) {a : ℕ}
    (lo : l.cables ≤ a) (hi : a < l.cables+5*l.count) : after a = before a :=
  frozen a (cableRectangle_input relative lo hi)

private theorem prefix_frozen {w : ℕ} (fit : l.Fits w before) {i : ℕ} (hi : i ≤ l.count) :
    l.Frozen before (l.prefix before i) := by
  induction i with
  | zero => exact fun _ _ => rfl
  | succ i ih =>
    have h := ih (Nat.le_of_succ_le hi)
    exact (h.copyEnd fit hi false).copyEnd fit hi true

/-- Every concrete native host-scatter execution preserves every physical
geometry word, for all scanned sparse IDs including holes. -/
theorem cableRectangle_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : readings pub 0 = l.frame) (frame : l.Frame (readings m))
    (frameFit : l.frame+94 < 2^w) (headerFit : readings m (l.frame+63)+8 < 2^w)
    {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}
    (run : Runs pub macros HostScatter.program s m es t mt)
    (relative : l.relative = l.cables+3*l.count) {a : ℕ}
    (lo : l.cables ≤ a) (hi : a < l.cables+5*l.count) : readings mt a = readings m a := by
  have exec := HostScatter.program_all_runs pub macros l s m fit hf frame frameFit headerFit run
  rw [exec.2.2.2]
  exact cableRectangle_frozen (prefix_frozen fit (le_refl _)) relative lo hi

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentDestinations.lean
section

/-! # Disjoint native host writes from the supplied slabs of the real network

Within a cell, each source or destination uses its own sparse supplied row.
Distinct cells use disjoint physical banks of the public stride.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses BorderVNP.Cube


variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {edgeID : N.Edge ↪ Fin m} {portID : P ↪ Fin n}
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)

include rows in
private theorem owned_geometry {i : ℕ} (hi : i < l.count) {side : Bool} (owned : l.Owned mem i side) :
    ∃ e : N.CrossingEdge cell, (edgeID e.val).val = i ∧ l.width mem i = N.width e.val ∧
      l.dest mem i side = mem (l.cells+2*(endpointCell N cell side e).val+1)+endpointRow N cell edgeID portID side e := by
  let q : Quad := ⟨l.cell mem i side,mem (l.relative+2*i+side.toNat),l.dest mem i side,l.width mem i⟩
  have found : cable l mem side i = some q := by simp [cable,owned.1,owned.2.1,q]
  obtain ⟨e,atID,_,eq⟩ := (cable_some_iff rows hi side q).mp found
  exact ⟨e,atID,congrArg Quad.width eq,congrArg Quad.source eq⟩

private theorem earlier_bank (origin stride : ℕ) (room : ∀ c : Fin C, suppliedSize N cell c ≤ stride)
    (s t : Bool) (e f : N.CrossingEdge cell) (lt : endpointCell N cell s e < endpointCell N cell t f) :
    origin+(endpointCell N cell s e).val*stride+endpointRow N cell edgeID portID s e+N.width e.val ≤
      origin+(endpointCell N cell t f).val*stride+endpointRow N cell edgeID portID t f := by
  have fit := (endpointRow_fits N cell edgeID portID s e).trans (room _)
  have cells := Nat.mul_le_mul_right stride (show (endpointCell N cell s e).val+1 ≤ (endpointCell N cell t f).val from lt)
  rw [Nat.add_mul,Nat.one_mul] at cells
  omega

private theorem distinct_rows {s t : Bool} {i k : ℕ} (hi : i < m) (hk : k < m)
    (ne : (i,s) ≠ (k,t)) : (if s then m else 0)+i ≠ (if t then m else 0)+k := by
  intro eq
  cases s <;> cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true] at eq
  · exact ne (congrArg (fun z : ℕ => (z,false)) (by omega))
  · omega
  · omega
  · exact ne (congrArg (fun z : ℕ => (z,true)) (by omega))

include rows in
/-- Native writes at any two distinct owned endpoints are disjoint. Both
the within-cell order and the extent of each supplied word are derived
from the true sparse cable rows and the real final network. -/
theorem separate_destinations (origin stride : ℕ)
    (banks : ∀ c : Fin C, mem (l.cells+2*c.val+1) = origin+c.val*stride)
    (room : ∀ c : Fin C, suppliedSize N cell c ≤ stride) : l.SeparateDestinations mem := by
  intro i hi s hs k hk t ht ne
  obtain ⟨e,ei,wi,di⟩ := owned_geometry rows hi hs
  obtain ⟨f,fk,wk,dk⟩ := owned_geometry rows hk ht
  change _+_ ≤ _ ∨ _+_ ≤ _
  rw [wi,wk,di,dk,banks,banks]
  rcases lt_trichotomy (endpointCell N cell s e) (endpointCell N cell t f) with lower | same | upper
  · exact Or.inl (earlier_bank origin stride room s t e f lower)
  · have diff := distinct_rows (rows.count ▸ hi) (rows.count ▸ hk) ne
    rw [← ei,← fk] at diff
    rcases lt_or_gt_of_ne diff with lower | upper
    · have h := endpointRow_le N cell edgeID portID s t e f same lower
      rw [same]
      exact Or.inl (by omega)
    · have h := endpointRow_le N cell edgeID portID t s f e same.symm upper
      rw [same]
      exact Or.inr (by omega)
  · exact Or.inr (earlier_bank origin stride room t s f e upper)

include rows in
/-- The native chooser returns an increasing sparse embedding together with
its pointwise agreement with the physical edge IDs. The destination of every
positive crossing lane in that traversal is the canonical evaluator address. -/
theorem chosen_dest_lane {M K : ℕ} (ord : N.CrossingEdge cell ≃ Fin M) (row : Fin M ↪o Fin K)
    (loc : ∀ e, (row (ord e)).val = (edgeID e.val).val) (c : Fin C) (u : Boundary N cell c)
    (side : Bool) (here : endpointCell N cell side u.val = c) (j : Fin (N.width u.val.val)) :
    l.dest mem (row (ord u.val)).val side+j.val =
      mem (l.cells+2*c.val+1)+(suppliedOrdinal N cell c edgeID portID (.inl u) j).val := by
  let i := (edgeID u.val.val).val
  let q : Quad := ⟨l.cell mem i side,mem (l.relative+2*i+side.toNat),l.dest mem i side,l.width mem i⟩
  have hit := (rows.crossing side u.val).trans (ite_eq_left (Nat.zero_lt_of_lt j.isLt))
  have eq : q = actualQuad N cell edgeID portID l mem side u.val := by
    unfold cable at hit
    split at hit
    · contradiction
    · exact Option.some.inj hit
  have dest := congrArg Quad.source eq
  change l.dest mem i side = mem (l.cells+2*(endpointCell N cell side u.val).val+1)+endpointRow N cell edgeID portID side u.val at dest
  rw [loc]
  change l.dest mem i side+j.val = _
  rw [dest,here,Nat.add_assoc,endpointRow_at N cell edgeID portID c side u.val here]
  exact congrArg (_ + ·) (ordinal_val N cell edgeID portID c (.inl u) j).symm

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentBoundaryRead.lean
section

/-! # Decoding every actual crossing-wire lane of a supplied cell

The native fragment has an absolute pointer to the same bit whose local
address is the canonical typed supplied ordinal of the evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses BorderVNP.Cube RoutingISA.SparseExterior

open scoped Classical

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {edgeID : N.Edge ↪ Fin m} {portID : P ↪ Fin n}
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)
    (supplied : ℕ → ℕ) (deliveries : List Row) (data : ℕ → ℕ → Bool)

include rows

/-- Each actual crossing bit occurs in the complete three-pass stream of
its cell, at its evaluator ordinal and at the host's absolute data pointer. -/
theorem spans_boundary_lane (c : Fin C) (u : Boundary N cell c) (j : Fin (N.width u.val.val)) :
    let pos := (suppliedOrdinal N cell c edgeID portID (.inl u) j).val
    ∃ s ∈ spans (stream l mem supplied deliveries) data c.val, ∃ i : Fin s.bits.length,
      s.start+i.val = pos ∧ s.source+i.val = mem (l.cells+2*c.val+1)+pos ∧ s.bits[i.val] = data c.val pos := by
  intro pos
  obtain ⟨side,here⟩ : ∃ side : Bool, endpointCell N cell side u.val = c := by
    rcases u.property with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let q := actualQuad N cell edgeID portID l mem side u.val
  have hq := cablePass_cover rows side u.val (Nat.zero_lt_of_lt j.isLt)
  have member : q ∈ stream l mem supplied deliveries := by
    apply List.mem_append_left
    cases side
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ hq
  have atCell : q.cell = c.val := congrArg Fin.val here
  have atBit : q.start+j.val = pos := by
    rw [show q.start = endpointRow N cell edgeID portID side u.val from rfl,
      endpointRow_at N cell edgeID portID c side u.val here]
    exact (ordinal_val N cell edgeID portID c (.inl u) j).symm
  have len : (q.span data).bits.length = q.width := by simp [Quad.span]
  have loc := (stream_located l mem supplied deliveries q member).2
  refine ⟨q.span data,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨member,by simp [atCell]⟩,rfl⟩,
    ⟨j.val,j.isLt.trans_eq len.symm⟩,atBit,?_,?_⟩
  · change q.source+j.val = _
    rw [loc,atCell,Nat.add_assoc,atBit]
  · simp [Quad.span,atCell,atBit]

/-- Reading the private expanded bank at a crossing lane yields exactly
the bit supplied to the physical evaluator at that typed address. -/
theorem expand_boundary_lane_read (c : Fin C) (u : Boundary N cell c) (j : Fin (N.width u.val.val))
    (tail : List Bool) :
    let pos := (suppliedOrdinal N cell c edgeID portID (.inl u) j).val
    let ss := spans (stream l mem supplied deliveries) data c.val
    Ordered (supplied c.val) 0 ss → (expand (supplied c.val) tail 0 ss)[pos]? = some (data c.val pos) := by
  intro pos ss order
  obtain ⟨s,hs,i,addr,_,bit⟩ := spans_boundary_lane rows supplied deliveries data c u j
  have read := expand_span_read (supplied c.val) tail order (show s ∈ ss from hs) i
  simpa only [Nat.sub_zero,addr,bit] using read

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentPadding.lean
section

/-! # Grouped port coverage in the complete physical sparse stream

Crossing-cable words precede every grouped external port in a cell. Hence the
live delivery pass completely determines which lanes of a grouped port are
represented, and the private sparse decoder inserts zero in every other lane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses BorderVNP.Cube RoutingISA.SparseExterior
open private end_le_start from OAI.Computability.BorderVNP.DiagonalPostInputMap
open scoped Classical

variable {D R V g C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    {lp : ℕ → ℕ × ℕ} (place : LivePlacement N cell edgeID portID lp)

include place in
/-- In the actual bank a crossing word is completely before any grouped port
attached to that same cell, for either orientation. -/
theorem endpoint_before_free (side : Bool) (e : N.CrossingEdge cell) (a : FreeBlock R V)
    (here : endpointCell N cell side e = cell (N.attach a)) :
    endpointRow N cell edgeID portID side e+N.width e.val ≤ (lp (a.1.val*V+a.2.val)).2 := by
  let c := cell (N.attach a)
  let first := endpointWord N cell c side e here
  let last : Supplied N cell c := .inr ⟨a,rfl⟩
  have order : suppliedRow N cell c edgeID portID first < suppliedRow N cell c edgeID portID last := by
    rw [endpointWord_id]
    change (if side then m else 0)+(edgeID e.val).val < (m+m)+(portID a).val
    have := (edgeID e.val).isLt
    cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  rw [endpointRow_at N cell edgeID portID c side e here,place a]
  exact end_le_start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) order

variable {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)

include place rows in
/-- A bit in either physical cable pass cannot alias a bit of a free word. -/
theorem cable_not_free_lane (side : Bool) {q : Quad} (hq : q ∈ (List.range l.count).filterMap (cable l mem side))
    (i : Fin q.width) (a : Σ _ : FreeBlock R V, Fin g) : q.atBit i ≠ laneAddress lp a := by
  obtain ⟨k,hk,lookup⟩ := List.mem_filterMap.mp hq
  obtain ⟨e,_,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hk) side q).mp lookup
  intro hit
  have hc := congrArg Prod.fst hit
  change (endpointCell N cell side e).val = (lp (a.1.1.val*V+a.1.2.val)).1 at hc
  have source := congrArg Prod.fst (place a.1)
  have here := Fin.ext (hc.trans source)
  have hprior := endpoint_before_free N cell edgeID portID place side e a.1 here
  have hs := congrArg Prod.snd hit
  change endpointRow N cell edgeID portID side e+i.val = (lp (a.1.1.val*V+a.1.2.val)).2+a.2.val at hs
  have hi : i.val < N.width e.val := i.isLt
  omega

variable {r w link entries desc : ℕ}
local_atom "dir" => freeDirectory R r w link V g entries desc

include rows in
/-- In the complete three-pass stream a grouped lane is present if and only
if it is a physical literal or pin port. -/
theorem stream_lane_iff (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp suppliedCell : ℕ → ℕ × ℕ) (livePlace : LivePlacement N cell edgeID portID suppliedCell)
    (supplied : ℕ → ℕ) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (a : Σ _ : FreeBlock R V, Fin g) :
    (∃ q ∈ stream l mem supplied ((dir).directory pp suppliedCell), ∃ i : Fin q.width,
      q.atBit i = laneAddress suppliedCell a) ↔ ∃ z : FreePort R r w, freeLane hg room z = a := by
  let base := fun c => mem (l.cells+2*c+1)
  have data := liveQuads_lane_iff (desc := desc) N cell edgeID portID hg room pp suppliedCell supplied base
    privateAfter livePlace counts a
  constructor
  · rintro ⟨q,memq,i,h⟩
    rcases List.mem_append.mp memq with hc | hd
    · rcases List.mem_append.mp hc with hs | ht
      · exact ((cable_not_free_lane N cell edgeID portID livePlace rows false hs i a) h).elim
      · exact ((cable_not_free_lane N cell edgeID portID livePlace rows true ht i a) h).elim
    · exact data.mp ⟨q,hd,i,h⟩
  · intro h
    obtain ⟨q,hq,i,eq⟩ := data.mpr h
    exact ⟨q,List.mem_append_right _ hq,i,eq⟩

/-- Stable bucketing retains exactly the bit positions at the selected cell. -/
theorem spans_atBit_iff (qs : List Quad) (data : ℕ → ℕ → Bool) (addr : ℕ × ℕ) :
    (∃ s ∈ spans qs data addr.1, ∃ i : Fin s.bits.length, s.start+i.val = addr.2) ↔
      ∃ q ∈ qs, ∃ j : Fin q.width, q.atBit j = addr := by
  constructor
  · rintro ⟨s,mems,i,hi⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mems
    obtain ⟨member,atCell⟩ := List.mem_filter.mp hq
    exact ⟨q,member,⟨i.val,by simpa [Quad.span] using i.isLt⟩,Prod.ext (of_decide_eq_true atCell) hi⟩
  · rintro ⟨q,hq,j,eq⟩
    have c := congrArg Prod.fst eq
    change q.cell = addr.1 at c
    refine ⟨q.span data,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,by simp [c]⟩,rfl⟩,
      ⟨j.val,by simp [Quad.span]⟩,?_⟩
    exact congrArg Prod.snd eq

include rows in
/-- After the actual sparse decoder has expanded the full physical stream,
all omitted lanes of the grouped words read zero, including exterior-field
gaps and the unused end of the final tile. -/
theorem expand_unused_lane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp suppliedCell : ℕ → ℕ × ℕ) (livePlace : LivePlacement N cell edgeID portID suppliedCell)
    (supplied : ℕ → ℕ) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (data : ℕ → ℕ → Bool) (tail : List Bool) (a : Σ _ : FreeBlock R V, Fin g)
    (unused : a ∉ Set.range (freeLane hg room)) :
    let addr := laneAddress suppliedCell a
    let qs := stream l mem supplied ((dir).directory pp suppliedCell)
    let ss := spans qs data addr.1
    Ordered (supplied addr.1) 0 ss → (expand (supplied addr.1) tail 0 ss)[addr.2]? = some false := by
  intro addr qs ss order
  have noSpan : ¬∃ s ∈ ss, ∃ i : Fin s.bits.length, s.start+i.val = addr.2 := by
    rw [spans_atBit_iff qs data addr,stream_lane_iff (desc := desc) N cell edgeID portID rows hg room
      pp suppliedCell livePlace supplied counts privateAfter a]
    exact unused
  have cap := live_base_fits N cell edgeID portID livePlace supplied counts a.1
  have hi : addr.2 < supplied addr.1 := (Nat.add_lt_add_left a.2.isLt _).trans_le cap
  have missed (s : Span) (hs : s ∈ ss) : ¬(s.start ≤ addr.2 ∧ addr.2 < s.stop) := by
    rintro ⟨lo,upper⟩
    change addr.2 < s.start+s.bits.length at upper
    exact noSpan ⟨s,hs,⟨addr.2-s.start,by omega⟩,Nat.add_sub_of_le lo⟩
  simpa only [Nat.sub_zero] using expand_gap_read (supplied addr.1) tail order (Nat.zero_le addr.2) hi missed

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentScatter.lean
section

/-! # Host-cable scattering preserves the grouped literal and pin memory

The owned endpoint writes only its true crossing-word interval. A grouped
argument lies after that interval in the same cell, or in another disjoint
fixed-stride cell bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses BorderVNP.Cube
open scoped Classical

variable {D R V g C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    {lp : ℕ → ℕ × ℕ} (place : LivePlacement N cell edgeID portID lp)
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)

include place rows in
/-- The original physical cell word of any grouped port lane survives every
owned endpoint store in any prefix of the cable scatter. -/
theorem host_prefix_free_lane (origin stride : ℕ)
    (bases : ∀ c : Fin C, mem (l.cells+2*c.val+1) = origin+c.val*stride)
    (room : ∀ c : Fin C, suppliedSize N cell c ≤ stride) (seen : ℕ) (bound : seen ≤ l.count)
    (a : Σ _ : FreeBlock R V, Fin g) :
    let pos := laneAddress lp a
    let addr := origin+pos.1*stride+pos.2
    l.prefix mem seen addr = mem addr := by
  intro pos addr
  let u := cell (N.attach a.1)
  have atCell : pos.1 = u.val := congrArg Prod.fst (place a.1)
  let capacities := fun i : ℕ => if h : i < C then suppliedSize N cell ⟨i,h⟩ else 0
  have counts (c : Fin C) : capacities c.val = suppliedSize N cell c := by simp [capacities,c.isLt]
  have cap := live_base_fits N cell edgeID portID place capacities counts a.1
  change (lp (a.1.1.val*V+a.1.2.val)).2+g ≤ capacities pos.1 at cap
  rw [atCell,counts] at cap
  have within : pos.2 < stride := (Nat.add_lt_add_left a.2.isLt _).trans_le (cap.trans (room u))
  apply l.prefix_outside
  intro i hi side owned
  let q : Quad := ⟨l.cell mem i side,mem (l.relative+2*i+side.toNat),l.dest mem i side,l.width mem i⟩
  have read : cable l mem side i = some q := ite_eq_right (not_or.mpr ⟨owned.2.1,owned.1⟩)
  obtain ⟨e,_,_,he⟩ := (cable_some_iff rows (hi.trans_le bound) side q).mp read
  let c := endpointCell N cell side e
  let start := endpointRow N cell edgeID portID side e
  have hd := congrArg Quad.source he
  have hw := congrArg Quad.width he
  change l.dest mem i side = mem (l.cells+2*c.val+1)+start at hd
  change l.width mem i = N.width e.val at hw
  rw [bases c] at hd
  change origin+pos.1*stride+pos.2 < l.dest mem i side ∨
    l.dest mem i side+l.width mem i ≤ origin+pos.1*stride+pos.2
  rw [hd,hw,atCell]
  rcases lt_trichotomy c u with less | same | greater
  · have endFits : start + N.width e.val ≤ stride := (endpointRow_fits N cell edgeID portID side e).trans (room c)
    have advance := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt (show c.val < u.val from less))
    rw [Nat.succ_mul] at advance
    exact Or.inr (by omega)
  · have before := endpoint_before_free N cell edgeID portID place side e a.1 same
    change start+N.width e.val ≤ (lp (a.1.1.val*V+a.1.2.val)).2 at before
    have up : (lp (a.1.1.val*V+a.1.2.val)).2 ≤ pos.2 := Nat.le_add_right ..
    rw [same]
    exact Or.inr (by omega)
  · have advance := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt (show u.val < c.val from greater))
    rw [Nat.succ_mul] at advance
    exact Or.inl (by omega)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentEndData.lean
section

/-! # The true supplied bits indexed by the numeric fragment operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Inherited Cube.Physical
open private supplied_at delivered from OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery

open scoped Classical

variable {D C m n : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (ports : Ports bits) (ends : Bool → LiveBit N cell → Bool)

/-- The total numeric reader used by the fragment producer agrees with the
typed final-cell operand on its actual cell and slot range. -/
noncomputable def endData (c k : ℕ) : Bool :=
  if hc : c<C then
    let v : Fin C := ⟨c,hc⟩
    if hk : k<suppliedSize N cell v then Placement.endSupply N cell v edgeID portID ports ends ⟨k,hk⟩ else false
  else false

theorem endData_at (c : Fin C) (k : Fin (suppliedSize N cell c)) :
    endData N cell edgeID portID ports ends c.val k.val = Placement.endSupply N cell c edgeID portID ports ends k := by
  simp [endData,c.isLt,k.isLt]

/-- The canonical endpoint value may differ at the two ends of a crossing. -/
theorem endData_endpoint (side : Bool) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    endData N cell edgeID portID ports ends (endpointCell N cell side e).val
      (endpointRow N cell edgeID portID side e+j.val) = ends side ⟨e,j⟩ := by
  let c := endpointCell N cell side e
  let u := endpointWord N cell c side e rfl
  have h := supplied_at N cell c edgeID portID ports ends u j
  have off := ordinal_val N cell edgeID portID c u j
  change (suppliedOrdinal N cell c edgeID portID u j).val = endpointRow N cell edgeID portID side e+j.val at off
  rw [←off,endData_at,h]
  change ends (decide (cell (N.src e.val) ≠ endpointCell N cell side e)) ⟨e,j⟩ = ends side ⟨e,j⟩
  cases side <;> simp [endpointCell,e.property]

variable {R V g : ℕ} (G : Network D (FreeBlock R V) (fun _ => g)) (atCell : G.Site → Fin C)
    (ei : G.Edge ↪ Fin m) (pi : FreeBlock R V ↪ Fin n) {lp : ℕ → ℕ × ℕ}
    (place : LivePlacement G atCell ei pi lp)

include place in
/-- The receiver slot of a grouped word is the true typed evaluator ordinal. -/
theorem placedOrdinal (c : Fin C) (p : {p : FreeBlock R V // atCell (G.attach p) = c}) (j : Fin g) :
    laneAddress lp ⟨p.val,j⟩ = (c.val,(suppliedOrdinal G atCell c ei pi (.inr p) j).val) := by
  rcases p with ⟨p,h⟩
  subst c
  change ((lp _).1,(lp _).2+j.val) = _
  rw [place p]
  exact Prod.ext rfl (ordinal_val G atCell ei pi (atCell (G.attach p)) (.inr ⟨p,rfl⟩) j).symm

include place in
/-- The physical address of every grouped lane reads the indicated external bit. -/
theorem endData_group (input : Ports (fun _ : FreeBlock R V => g)) (routed : Bool → LiveBit G atCell → Bool)
    (a : Σ _ : FreeBlock R V, Fin g) :
    let pos := laneAddress lp a
    endData G atCell ei pi input routed pos.1 pos.2 = input a.1 a.2 := by
  rcases a with ⟨p,j⟩
  intro pos
  have addr := placedOrdinal G atCell ei pi place (atCell (G.attach p)) ⟨p,rfl⟩ j
  change endData _ _ _ _ _ _ (laneAddress lp ⟨p,j⟩).1 (laneAddress lp ⟨p,j⟩).2 = _
  rw [addr,endData_at]
  exact supplied_at G atCell (atCell (G.attach p)) ei pi input routed (.inr ⟨p,rfl⟩) j

/-- Every finite supplied index is a lane of exactly the type used by the
physical translator, independent of which finite enumeration is synthesized. -/
theorem suppliedOrdinal_surj {A : Type} (loc : N.Site → A) (c : A) (k : Fin (suppliedSize N loc c)) :
    ∃ (u : Supplied N loc c) (j : Fin (suppliedWidth N loc c u)), suppliedOrdinal N loc c edgeID portID u j = k := by
  let ord := CellSlabs.ordinal (suppliedRow N loc c edgeID portID) (suppliedWidth N loc c)
  exact ⟨(ord.symm k).1,(ord.symm k).2,ord.apply_symm_apply k⟩

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentValues.lean
section

/-! # Full restored evaluator bank and report tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

/-- The decoder copies the original report suffix after restoring all logical slots. -/
theorem expand_append_tail (width : ℕ) (tail : List Bool) (pos : ℕ) (ss : List Span) :
    expand width tail pos ss = expand width [] pos ss ++ tail := by
  induction ss generalizing pos with
  | nil => simp [expand]
  | cons s ss ih => simp [expand,ih,List.append_assoc]

end RoutingISA.SparseExterior

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited BorderVNP.Cube
open Cube.Physical RoutingISA.SparseExterior
open scoped Classical

variable {D R r w link V g C m n entries desc : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ) (supplied : ℕ → ℕ)
    (place : LivePlacement N cell edgeID portID lp) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (input : FreePort R r w → Bool) (ends : Bool → LiveBit N cell → Bool)

local_atom "bank" => fillFree hg room input (fun _ => false)
local_atom "data" => endData N cell edgeID portID bank ends
local_atom "dir" => freeDirectory R r w link V g entries desc
local_atom "quads" => stream l mem supplied (Layout.directory dir pp lp)

include rows place counts privateAfter in
/-- At every typed ordinal, restored bits give the true evaluator's external
argument with distinct routed crossing ends and zero in unused grouped lanes. -/
theorem expand_endSupply_bit (c : Fin C) (tail : List Bool) (k : Fin (suppliedSize N cell c))
    (order : Ordered (supplied c.val) 0 (spans quads data c.val)) :
    (expand (supplied c.val) tail 0 (spans quads data c.val))[k.val]? =
      some (Placement.endSupply N cell c edgeID portID bank ends k) := by
  obtain ⟨u,j,rfl⟩ := suppliedOrdinal_surj N edgeID portID cell c k
  rw [← endData_at]
  rcases u with u | p
  · exact expand_boundary_lane_read rows supplied _ data c u j tail order
  · let a : Σ _ : FreeBlock R V, Fin g := ⟨p.val,j⟩
    let pos := laneAddress lp a
    let k := suppliedOrdinal N cell c edgeID portID (.inr p) j
    have addr := placedOrdinal N cell edgeID portID place c p j
    change laneAddress lp a = (c.val,k.val) at addr
    by_cases h : a ∈ Set.range (freeLane hg room)
    · obtain ⟨z,hz⟩ := h
      have read := expand_free_lane_read (entries := entries) (desc := desc) hg room pp lp supplied
        (live_base_fits N cell edgeID portID place supplied counts) l mem data z tail
      dsimp only at read
      rw [hz,addr] at read
      exact read order
    · have read := expand_unused_lane (desc := desc) N cell edgeID portID rows hg room pp lp place supplied
        counts privateAfter data tail a h
      dsimp only at read
      rw [addr] at read
      have b := endData_group N cell edgeID portID place bank ends a
      change (data) (laneAddress lp a).1 (laneAddress lp a).2 = (bank) a.1 a.2 at b
      rw [addr] at b
      have zero : (bank) a.1 a.2 = false := Function.extend_apply' _ _ _ h
      exact (read order).trans (congrArg some (b.trans zero).symm)

include rows place counts privateAfter in
/-- Exact payload seen by the private field evaluator after sparse decoding,
including its original full report tail. -/
theorem expand_endSupply (c : Fin C) (tail : List Bool)
    (order : Ordered (supplied c.val) 0 (spans quads data c.val)) :
    expand (supplied c.val) tail 0 (spans quads data c.val) =
      List.ofFn (Placement.endSupply N cell c edgeID portID bank ends) ++ tail := by
  rw [expand_append_tail]
  apply congrArg (· ++ tail)
  have hn := expand_length [] (spans quads data c.val) order
  simp only [Nat.zero_add,List.length_nil,Nat.add_zero] at hn
  replace hn := hn.trans (counts c)
  apply List.ext_getElem (by simpa only [List.length_ofFn] using hn)
  intro i hi hbound
  let j : Fin (suppliedSize N cell c) := ⟨i,hi.trans_eq hn⟩
  have h := expand_endSupply_bit (desc := desc) N cell edgeID portID rows hg room pp lp supplied place
    counts privateAfter input ends c [] j order
  exact (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)).trans (List.getElem_ofFn ..).symm

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentSourceWords.lean
section

/-! # Reading the actual sparse source operands in the receiving team's memory

The physical directory uses one absolute source pointer per interval. Crossing
bits at that pointer must be the selected end of the routed assignment; the
two free fields must be the actual substituted bit and programmed literal.
Each owner only reads the spans of its assigned cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory BorderVNP.Cube Cube.Physical
open RoutingISA RoutingISA.SparseExterior VPVNP.BurstRAM
open scoped Classical

variable {D R r w link V g C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (input : FreePort R r w → Bool) (ends : Bool → LiveBit N cell → Bool)

/-- Physical source-word readback at the actual owner of each cell. Only bits
present in the chronological fragment stream require a memory read. -/
structure SourceWords (mem : Fin C → ℕ → ℕ) : Prop where
  crossing : ∀ (side : Bool) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)),
    let c := endpointCell N cell side e
    mem c (origin+c.val*stride+endpointRow N cell edgeID portID side e+j.val) = (ends side ⟨e,j⟩).toNat
  free : ∀ z : FreePort R r w,
    let a := freeLane hg room z
    let c := cell (N.attach a.1)
    mem c (origin+c.val*stride+(laneAddress lp a).2) = (input z).toNat

local_atom "bank" => fillFree hg room input (fun _ => false)
local_atom "data" => endData N cell edgeID portID bank ends

/-- Protected subsequent stores transport true source readbacks without
requiring any protected address in another team's memory. -/
theorem SourceWords.protected {before after : Fin C → ℕ → ℕ}
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends before)
    (placement : LivePlacement N cell edgeID portID lp)
    (keep : ∀ c, ∀ j < suppliedSize N cell c, after c (origin+c.val*stride+j) = before c (origin+c.val*stride+j)) :
    SourceWords N cell edgeID portID hg room lp origin stride input ends after := by
  constructor
  · intro side e j c
    let k := endpointRow N cell edgeID portID side e
    have hk : k+j.val < suppliedSize N cell c :=
      (Nat.add_lt_add_left j.isLt _).trans_le (endpointRow_fits N cell edgeID portID side e)
    have move := keep c (k+j.val) hk
    rw [←Nat.add_assoc] at move
    exact move.trans (words.crossing side e j)
  · intro z a c
    have addr := placedOrdinal N cell edgeID portID placement c ⟨a.1,rfl⟩ a.2
    have fit : (laneAddress lp a).2 < suppliedSize N cell c := by rw [addr]; exact Fin.isLt _
    exact (keep c _ fit).trans (words.free z)

variable {W entries desc : ℕ} (pp : ℕ → ℕ × ℕ) (supplied : ℕ → ℕ)
    (placement : LivePlacement N cell edgeID portID lp)
    (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    {l : HostScatter.Layout} {geo : ℕ → ℕ} (rows : CableRows N cell edgeID portID l geo)
    (bases : ∀ c : Fin C, geo (l.cells+2*c.val+1) = origin+c.val*stride)
    {actual : Fin C → Memory W}
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends (fun c => readings (actual c)))

local_atom "dir" => freeDirectory R r w link V g entries desc
local_atom "quads" => stream l geo supplied (Layout.directory dir pp lp)

include rows placement counts privateAfter bases words in
/-- Every physical source word in a selected cell's span list contains the
Boolean bit of that cell's canonical supplied evaluator operand. -/
theorem spans_source_reads (c : Fin C) : ∀ s ∈ spans quads data c.val, s.Reads (actual c) := by
  intro s mems
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mems
  obtain ⟨hit,own⟩ := List.mem_filter.mp mq
  have hc : q.cell = c.val := of_decide_eq_true own
  apply Quad.span_reads
  intro j
  have cross (side : Bool) (inPass : q ∈ (List.range l.count).filterMap (cable l geo side)) :
      (actual c (q.source+j.val)).val = ((data) q.cell (q.start+j.val)).toNat := by
    obtain ⟨k,hk,source⟩ := List.mem_filterMap.mp inPass
    obtain ⟨e,_,_,eq⟩ := (cable_some_iff rows (List.mem_range.mp hk) side q).mp source
    subst q
    let v := endpointCell N cell side e
    have name : v = c := Fin.ext hc
    subst c
    change readings (actual v) (geo (l.cells+2*v.val+1)+endpointRow N cell edgeID portID side e+j.val) =
      ((data) v.val (endpointRow N cell edgeID portID side e+j.val)).toNat
    rw [bases]
    exact (words.crossing side e j).trans (congrArg Bool.toNat (endData_endpoint N cell edgeID portID bank ends side e j).symm)
  rcases List.mem_append.mp hit with h | h
  · rcases List.mem_append.mp h with h | h
    · exact cross false h
    · exact cross true h
  · let base := fun c => geo (l.cells+2*c+1)
    have loc := (stream_located l geo supplied (Layout.directory dir pp lp) q (List.mem_append_right _ h)).2
    obtain ⟨z,address⟩ := (liveQuads_atBit_iff hg room pp lp supplied base privateAfter
      (live_base_fits N cell edgeID portID placement supplied counts) (q.atBit j)).mp
      ⟨q,(show q ∈ liveQuads (dir) pp lp supplied base from h),j,rfl⟩
    let a := freeLane hg room z
    let v := cell (N.attach a.1)
    have owner := congrArg Prod.fst address
    have disp := congrArg Prod.snd address
    change (lp (a.1.1.val*V+a.1.2.val)).1 = q.cell at owner
    change (laneAddress lp a).2 = q.start+j.val at disp
    have hv := congrArg Prod.fst (placement a.1)
    change (lp (a.1.1.val*V+a.1.2.val)).1 = v.val at hv
    have hcell := Fin.ext ((hv.symm.trans owner).trans hc)
    have atBit := endData_group N cell edgeID portID placement bank ends a
    rw [address] at atBit
    change (data) q.cell (q.start+j.val) = (bank) a.1 a.2 at atBit
    have bit := fillFree_read hg room input (fun _ => false) z
    change (bank) a.1 a.2 = input z at bit
    rw [atBit,bit,loc,hc,bases,Nat.add_assoc,←disp,←hcell]
    exact words.free z

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentPublishedReads.lean
section

/-! # All sparse source reads of the actual native fragment emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses
open RoutingISA RoutingISA.SparseExterior Cube.Physical

variable {D R r w link V g m n C entries desc W : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    (head base : ℕ) (old : Memory W) (geo : ℕ → ℕ) (actual : Fin C → Memory W)
    (hg : 0<g) (room : r*(2*w+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (place : LivePlacement N cell edgeID portID lp)
    (input : FreePort R r w → Bool) (ends : Bool → LiveBit N cell → Bool)

local_atom "f" => FragmentRows.Layout.fromFrame head geo
local_atom "bank" => fillFree hg room input (fun _ => false)
local_atom "data" => endData N cell edgeID portID bank ends
local_atom "dir" => freeDirectory R r w link V g entries desc
local_atom "published" => readings (Directory.ISA.publish old head base (Layout.directory dir pp lp))

include place in
/-- The canonical per-cell source operand proof for the exact stream read
by the actual native emitter from the published seven-word delivery directory. -/
theorem published_span_reads (c : Fin C)
    (rows : CableRows N cell edgeID portID (f).host geo)
    (counts : ∀ v : Fin C, geo ((f).supplied+v.val) = suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, geo ((f).supplied+(pp j.val).1) ≤ (pp j.val).2)
    (bases : ∀ v : Fin C, geo ((f).host.cells+2*v.val+1) = origin+v.val*stride)
    (read : SourceWords N cell edgeID portID hg room lp origin stride input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^W)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^W)
    (ptr : geo (head+8)=published (head+8)) (num : geo (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → geo addr=published addr) :
    ∀ s ∈ spans ((f).stream geo) data c.val, s.Reads (actual c) := by
  rw [FragmentRows.stream_from_published old head base dir pp lp geo original apart rowRoom words ptr num kept]
  exact spans_source_reads N cell edgeID portID hg room lp origin stride input ends pp
    (fun v => geo ((f).supplied+v)) place counts privateAfter rows bases read c

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSparseValues.lean
section

/-! # The actual signed sparse cell driver reads the original geometric end assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.SparseExterior RoutingISA.CompactMachine Cube.Physical CellSparse
open scoped Classical

variable {D R r literalWidth link V g m n entries desc w : ℕ}
variable (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
variable (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
variable (head base : ℕ) (old : Memory w) (mem : ℕ → ℕ)
local_atom "f" => FragmentRows.Layout.fromFrame head mem
variable (fits : (FragmentRows.Layout.fromFrame head mem).Fits w mem)
variable (cells : arena.fragments.cells=(FragmentRows.Layout.fromFrame head mem).cells)
variable (rows : CableRows N cell edgeID portID (FragmentRows.Layout.fromFrame head mem).host mem)
variable (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
variable (place : LivePlacement N cell edgeID portID lp)
local_atom "supplied" => (fun c : ℕ => mem (FragmentRows.Layout.supplied f+c))
variable (counts : ∀ c, mem ((FragmentRows.Layout.fromFrame head mem).supplied+c.val)=suppliedSize N cell c)
variable (privateAfter : ∀ j : Fin entries, mem ((FragmentRows.Layout.fromFrame head mem).supplied+(pp j.val).1) ≤ (pp j.val).2)
variable (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
local_atom "bank" => fillFree hg room input (fun _ => false)
local_atom "data" => endData N cell edgeID portID bank ends
local_atom "dir" => freeDirectory R r literalWidth link V g entries desc
local_atom "published" => readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))

include rows place counts privateAfter in
/-- The return of the physical serializer for a true global cell restores its precise
typed supply and report tail. This uses the compact seven-word directory that the
original-site and live data passes published, even when a supplied lane is unused. -/
theorem emitted_owned_values (c : Fin arena.fragments.cells) (dense : ℕ) (tail : List Bool)
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : mem (head+8)=published (head+8)) (num : mem (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → mem addr=published addr)
    (order : Ordered (supplied c.val) 0 (spans ((f).stream mem) data c.val)) :
    (emittedOwned arena f mem fits cells c data dense (supplied c.val) tail).field.values =
      List.ofFn (Placement.endSupply N cell c edgeID portID bank ends) ++ tail := by
  have actual := FragmentRows.stream_from_published old head base dir pp lp mem original apart rowRoom words ptr num kept
  change expand (supplied c.val) tail 0 (spans ((f).stream mem) data c.val) = _
  rw [actual] at order ⊢
  exact expand_endSupply (desc:=desc) N cell edgeID portID rows hg room pp lp supplied place counts privateAfter input ends c tail order

include rows place counts privateAfter in
/-- The private machine on the true physically compressed burst has the signed
sum of the original cell's sparse terms on its complete end vector and report tail. -/
theorem emitted_owned_value (c : Fin arena.fragments.cells) (dense : ℕ) (tail : List Bool)
    (directory : CellSparse.Directory) (privateWires length : ℕ) (hw : 0 < w)
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : mem (head+8)=published (head+8)) (num : mem (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → mem addr=published addr)
    (order : Ordered (supplied c.val) 0 (spans ((f).stream mem) data c.val)) (profile : directory.ProfileWidths) :
    let field := (emittedOwned arena f mem fits cells c data dense (supplied c.val) tail).field
    SparseExterior.clock w directory privateWires field ≤ length^25 →
      (∑ o ∈ choices SparseExterior.driver length (CompactFrame.pack w (Packet.input directory privateWires field.bytes)), o.2.value) =
        (⟨directory,privateWires,List.ofFn (Placement.endSupply N cell c edgeID portID bank ends) ++ tail⟩ : CellInput).weight := by
  intro field paid
  have trueData := emitted_owned_values (desc := desc) arena N cell edgeID portID head base old mem fits cells rows
    hg room pp lp place counts privateAfter input ends c dense tail original apart rowRoom words ptr num kept order
  have value := SparseExterior.cell_value directory privateWires field hw profile paid
  change field.values = _ at trueData
  rw [trueData] at value
  exact value

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveOwnedReportInputs.lean
section

/-! # Original private banks at the actual positive program's owned sparse calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.CellDispatch DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 "size" => placedSize N state
local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "atRow" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw
local_atom "num" => (fun (u : Fin T) (i : Fin (R.cells u).length) => R.order ⟨u,i⟩)
local notation3 "supply" c => pathSupply N cell edgeID portID owners slot ports q c

private theorem castBits {m n : ℕ} (h : m=n) (a : Fin n → Bool) :
    List.ofFn (a ∘ Fin.cast h) = List.ofFn a := by
  subst n
  rfl

/-- The assignment attached to this original report cell consists of exactly
its original raw choices, including the staged bits after the cable lanes. -/
theorem assignedAt_privateBits (u : Fin T) (i : Fin (R.cells u).length) :
    List.ofFn ((atRow u i).assignment) = List.ofFn (raw (num u i)) := by
  let c := num u i
  let widths := Packing.FinalReports.bank_sizes N cell progs c
  let g := privateWires N cell size c (raw c)
  let st := privateStaging N cell size c (raw c)
  change List.ofFn (Fin.append (g ∘ Fin.cast widths.1) (st ∘ Fin.cast widths.2.1))=List.ofFn (raw c)
  rw [List.ofFn_fin_append,castBits,castBits,← List.ofFn_fin_append]
  exact congrArg List.ofFn Fin.append_castAdd_natAdd

/-- The boundary attached to the report row is the full supplied bit vector
of this very cell in the original routed assignment. -/
theorem assignedAt_boundary (u : Fin T) (i : Fin (R.cells u).length) :
    (atRow u i).boundary=List.ofFn (supply (num u i)) :=
  castBits (Packing.FinalReports.bank_sizes N cell progs (num u i)).2.2 _

/-- Recover the raw private bank width from the actual source assignment,
including cells having an empty private bank. -/
theorem assignedAt_width (u : Fin T) (i : Fin (R.cells u).length) :
    (atRow u i).privateWires=externalBase N cell (num u i) size := by
  have words := R.assignedAt_privateBits N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
  simpa only [List.length_ofFn] using congrArg List.length words

variable (reports : NativeReports (R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw))

local_atom "observed" => (fun (u : Fin T) (i : Fin (R.cells u).length) =>
  (reports u).val.get (Fin.cast (((assignedRows_length (reports u)).trans (List.length_ofFn (f := atRow u))).symm) i))

variable {dim box lanes selectors symbols w order : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver order w) (p : ∀ u,(S u).Prefix)
    (team : Fin C → Fin T) (base : Fin T → ℕ)
    (table : ∀ u,OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (PositiveTeam.ownerWord team))
    (owned : ∀ u (i : Fin (R.cells u).length), team (R.order ⟨u,i⟩)=u)
local notation3 "J" => PositiveTeam.joinOwnedRows S p team base table

/-- The report checker's physical arguments before its private bit guesses.
The first equality comes from the native sparse translator at the final
typed return. The second equality identifies its original sorted packet,
the spliced binding rows and the decoded routed supply with the actual
frozen cell. These data can vary with every report and preparation. -/
structure NativeCallInputs where
  /-- Global sparse calls in the receiving team's real compact serializer. -/
  typed : Fin T → ℕ → CellInput
  /-- Actual generated cells at the particular final states of the preparations. -/
  published : ∀ u,((S u).generated (p u)).cell=typed u
  /-- The typed call from the restored original packet and its source-weight bindings. -/
  restored : ∀ u (i : Fin (R.cells u).length),
    typed u (num u i).val=⟨(atRow u i).augmented,(atRow u i).privateWires,
      (atRow u i).boundary++(observed u i).bits⟩

variable (X : NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p)

include owned X in
/-- Locate the original row using the global owner word in the true final
dispatch table, then read its exact cell input on its receiving team. -/
theorem joined_cell_at (u : Fin T) (i : Fin (R.cells u).length) :
    (J).cells (num u i)=⟨(atRow u i).augmented,(atRow u i).privateWires,
      (atRow u i).boundary++(observed u i).bits⟩ := by
  rw [PositiveTeam.joined_owned_input,owned u i,X.published]
  exact X.restored u i

include owned X in
/-- Each actual positive private input has exactly as many digits as the
original source at that global cell number. -/
theorem joined_width (c : Fin C) : ((J).cells c).privateWires=externalBase N cell c size := by
  obtain ⟨⟨u,i⟩,rfl⟩ := R.order.surjective c
  exact (congrArg CellInput.privateWires (R.joined_cell_at N cell siteID edgeID portID state owners slot ports owner
    bottom q raw reports S p team base table owned X u i)).trans
      (R.assignedAt_width N cell siteID edgeID portID state owners slot ports owner bottom q raw u i)

local_atom "widths" => R.joined_width N cell siteID edgeID portID state owners slot ports owner bottom q raw reports
  S p team base table owned X

include owned X in
/-- A bijection on all bit choices of the installed private generators and
all original raw cable/staging assignments, without checking the guards. -/
noncomputable def privateBankEquiv :
    (J).Private ≃ ((c : Fin C) → Fin (externalBase N cell c size) → Bool) :=
  (J).bankEquiv (Equiv.refl _) (fun c => externalBase N cell c size) widths

local_atom "E" => R.privateBankEquiv N cell siteID edgeID portID state owners slot ports owner bottom q raw reports
  S p team base table owned X

/-- A physical inverse image contains every digit of the input raw assignment,
in its original order. -/
theorem privateBankEquiv_bits (a : (c : Fin C) → Fin (externalBase N cell c size) → Bool) (c : Fin C) :
    List.ofFn ((E).symm a c)=List.ofFn (a c) := by
  have seen (j : Fin ((J).cells c).privateWires) :=
    (J).bankEquiv_read (Equiv.refl _) (fun c => externalBase N cell c size) widths ((E).symm a) c j
  have same : (E).symm a c = a c ∘ Fin.cast (widths c) := by
    funext j
    have hj := seen j
    change (E) ((E).symm a) c (Fin.cast (widths c) j)=(E).symm a c j at hj
    rw [Equiv.apply_symm_apply] at hj
    exact hj.symm
  rw [same,castBits]

/-- The original candidate private bits and arbitrary physical report rows
give the joined input image on the genuine positive preparation endpoints.
The row numbering is precisely the compact directory's global enumeration. -/
noncomputable def reportImageOfNativeInputs : (J).ReportImage ((E).symm raw) allRows reports := by
  let number := (Equiv.sigmaCongrRight (fun u => finCongr (List.length_ofFn (f := atRow u)))).trans R.order
  have entry (u : Fin T) (i : Fin (allRows u).length) : (allRows u).get i=atRow u (Fin.cast List.length_ofFn i) :=
    List.get_ofFn _ _
  refine ⟨number,?_,?_,?_⟩
  · intro u i
    rw [entry]
    exact congrArg CellInput.directory (R.joined_cell_at N cell siteID edgeID portID state owners slot ports owner bottom q raw
      reports S p team base table owned X u (Fin.cast List.length_ofFn i))
  · intro u i
    rw [entry]
    exact (R.privateBankEquiv_bits N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p team
      base table owned X raw (number ⟨u,i⟩)).trans (R.assignedAt_privateBits N cell siteID edgeID portID state owners slot
        ports owner bottom q raw u (Fin.cast List.length_ofFn i)).symm
  · intro u i
    rw [entry]
    exact congrArg CellInput.external (R.joined_cell_at N cell siteID edgeID portID state owners slot ports owner bottom q raw
      reports S p team base table owned X u (Fin.cast List.length_ofFn i))

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPreparedBankTransport.lean
section

/-! # Choosing all issued cell bank widths before any private core is guessed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.CellDispatch DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (old new : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 (prettyPrint := false) "ss(" a ")" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q a

/-- The proposal stays at the same actual owner and row when the private
core bits change. The received directory fixes its shape before dispatch. -/
def reportsAtCore (rr : NativeReports (ss(old))) : NativeReports (ss(new)) := fun u =>
  ⟨(rr u).val,(rr u).property.trans (congrArg eraseReportBits
    ((R.assigned_report N cell siteID edgeID portID state owners slot ports owner bottom q old u).trans
      (R.assigned_report N cell siteID edgeID portID state owners slot ports owner bottom q new u).symm))⟩

/-- Reindex the actual report returns by the original private inputs before
or after restoring the native report order. Both operations leave the
report byte stream of every issuing team exactly as received. -/
theorem reportsAtCore_physical (physical : ∀ u,List (ReportCell (layout u)))
    (same : ∀ u, eraseReportBits (physical u)=eraseReportBits (R.cells u))
    (r : (u : Fin T) → ReportAssignments (physical u)) :
    R.reportsAtCore N cell siteID edgeID portID state owners slot ports owner bottom q old new
      (R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q old physical same r) =
      R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q new physical same r := by
  funext u
  exact Subtype.ext rfl

variable (rr : NativeReports (R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q old))
    {dim box lanes selectors symbols w order : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver order w) (p : ∀ u,(S u).Prefix)
    (team : Fin C → Fin T) (base : Fin T → ℕ)
    (table : ∀ u,OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (PositiveTeam.ownerWord team))
    (owned : ∀ u (i : Fin (R.cells u).length), team (R.order ⟨u,i⟩)=u)
    (X : NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q old rr S p)

local_atom "rr₁" =>
  R.reportsAtCore N cell siteID edgeID portID state owners slot ports owner bottom q old new rr

/-- The same receiving RAM and typed calls work at every choice of the core.
Only the separately issued private input vector will supply those digits. -/
def NativeCallInputs.atCore :
    NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q new rr₁ S p where
  typed := X.typed
  published := X.published
  restored u i := X.restored u i

local_atom "banks₀" =>
  R.privateBankEquiv N cell siteID edgeID portID state owners slot ports owner bottom q old rr S p team base table owned X

/-- The private-bank permutation and every finite coordinate cast can be
fixed at one preliminary vector, then used on the actual guessed vector,
with all report digits and the native state read from that same prefix. -/
noncomputable def reportImageAtCore :
    (PositiveTeam.joinOwnedRows S p team base table).ReportImage ((banks₀).symm new) (ss(new)) rr₁ :=
  R.reportImageOfNativeInputs N cell siteID edgeID portID state owners slot ports owner bottom q new rr₁ S p team base table
    owned (NativeCallInputs.atCore R N cell siteID edgeID portID state owners slot ports owner bottom q old new rr S p X)


include owned in
/-- Build the observed report image at an arbitrary candidate from the true
native calls at the all-zero private vector. The report proposal on both
sides is the physical pre-call proposal, and the public width proof can be
chosen before this private vector. -/
noncomputable def physicalReportImage (physical : ∀ u,List (ReportCell (layout u)))
    (same : ∀ u,eraseReportBits (physical u)=eraseReportBits (R.cells u))
    (r : (u : Fin T) → ReportAssignments (physical u))
    (hw : ∀ c : Fin C,(((S (team c)).generated (p (team c))).cell c.val).privateWires=externalBase N cell c (placedSize N state))
    (receipts : NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q (fun _ _ => false)
      (R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q (fun _ _ => false) physical same r) S p) :
    let dispatch := PositiveTeam.joinOwnedRows S p team base table
    dispatch.ReportImage ((dispatch.bankEquiv (Equiv.refl _)
      (fun c => externalBase N cell c (placedSize N state)) hw).symm new) (ss(new))
      (R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q new physical same r) := by
  intro dispatch
  have observed := R.reportImageAtCore N cell siteID edgeID portID state owners slot ports owner bottom q (fun _ _ => false) new
    (R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q (fun _ _ => false) physical same r)
    S p team base table owned receipts
  rw [reportsAtCore_physical] at observed
  exact observed

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCompletedColumnFiber.lean
section

/-! # Actual ledger and lead-packet readback on the canonical inverse of the native fiber -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots TeamContraction.JointHeader
open RoutingISA RoutingISA.Evaluator CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {F : Type} [Field F] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity F D m}
    {aux : ι → F} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField G aux q k s ord} {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w pin exp : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)

local_atom "pdim" => pairedTableParameters (k+1) s
local_atom "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin pdim) (chart.pinRadius (R+1) r)

variable {axes box lanes sel sym n width : ℕ} {id : TableEntry axes box lanes sel sym → ℕ} {gen : Fragment IO}
    {X Hist : Type} [Fintype X] [Fintype Hist] {Route : Hist → Type} {Bank : Hist → Type}
    {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)
    (prep : JointBeforeCells S ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*width) → Bool) Route Report)
    (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*width) → Bool) Route Report, (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)
    (rows : ∀ i z v, PreparedCellRows S J prep banks i z v)

variable {reserve groups cap : ℕ}
    (header : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → PositiveFields reserve axes groups cap (R+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) width)
    (guard : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → Prop)
    (sound : ∀ i z v rr c, let A := (rows i z v).candidate
      (A.joined rr c (A.candidate rr c).1).privateWeight (A.candidate rr c).2 ≠ 0 → guard i z v)
    (complete : ∀ i z v, guard i z v → ((rows i z v).candidate).Completion (header i z v))
    {Term : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Hist → Type}
    [∀ i z, Fintype (Term i z)]
    (decode : ∀ i z, {v : Route z × Bank z // guard i z v} ≃ Term i z)
    (assigned : ∀ i, (Σ z, Term i z) → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)

variable {time link inner length : ℕ} {Edge : Type}
    (W : Wiring R r time ((pairedTableParameters (k+1) s+2)*pin) link inner length Edge)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000
open scoped BigOperators Classical

/-- The canonical inverse inserts exactly the guarded source's private data.
Its forced report and claim words put the original numbered team and decoded
path tally in the returning native memory. -/
noncomputable def NativeColumnFiber.ofCompletedPackets (j : Idx)
    (packetAt : ∀ i z v (hv : guard i z v), reader.CompletedPacket W (rows i z v).candidate (complete i z v hv)
      i ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j))
    (totals : ∀ i z v (hv : guard i z v) c,
      (∑ t,(complete i z v hv).rows t c) =
        ∑ t,DiagonalTallyRAM.tallyRow ((assigned i ⟨z,decode i z ⟨v,hv⟩⟩).numberScalars
          (Fintype.equivFin (G.Entry ⊕ ι))) t c) :
    NativeColumnFiber reader S J (fun i => Σ z, Term i z) assigned j := by
  apply NativeColumnFiber.ofPrepared reader S J prep banks rows header guard sound complete decode assigned j
  · intro i z v hv u
    let X := (rows i z v).candidate
    let H := complete i z v hv
    let rr := DiagonalTallyCellReports.canonicalReports X.assigned H.core
    let claim := PositiveFields.canonicalSubtotals width H.rows
    let input := packetAt i z v hv
    have pass := ((X.completed H).pass_iff rr claim).mpr ⟨rfl,rfl⟩
    exact UncheckedCandidate.Completion.teamAt X H rr claim pass u (input.layout u) (input.arena u) (input.protectedWords u)
  · intro i z v hv
    let X := (rows i z v).candidate
    let H := complete i z v hv
    let rr := DiagonalTallyCellReports.canonicalReports X.assigned H.core
    let claim := PositiveFields.canonicalSubtotals width H.rows
    let input := packetAt i z v hv
    let term := assigned i ⟨z,decode i z ⟨v,hv⟩⟩
    have pass := ((X.completed H).pass_iff rr claim).mpr ⟨rfl,rfl⟩
    exact readerAtCompletedCandidate reader (input.layout 0) (input.arena 0) W X H rr claim pass input.parameters
      input.gadgets input.teams i ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j) term
      (input.protectedWords 0) input.leadPacket (totals i z v hv)

end Diagonal

end BorderVNP
end Computability
end OAI

end

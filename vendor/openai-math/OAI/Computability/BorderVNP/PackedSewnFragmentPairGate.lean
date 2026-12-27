-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPacketDispatch
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
import Mathlib.Data.List.Chain
import OAI.Computability.BorderVNP.PackedChoiceMux
import OAI.Computability.BorderVNP.GeometryFrameEncoding

-- OAI/Computability/BorderVNP/PackedBankInheritedSiteCharges.lean
section

/-! # Charges of the actual retained site program

The site adds one flat nine-word equality and its guard for each emitted
interval. The retained program keeps its one-copy table, factor sweeps and
expanded visits. Its work area grows by the width of the previous incoming
words, in their original site-local order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- Static word input, public guard nodes, stored one-copy table and resolved
one-copy sweeps of the actual site-local sparse directory. -/
def Site.staticNodes (s : Site) : ℕ :=
  (Packet.fieldList Packet.record s.rows).length +
    (Packet.fieldList (Packet.fieldList Packet.factor) s.boxes).length +
    Directory.recordNodes s.rows + Directory.tableNodes s.boxes + Directory.blockNodes s.directory.blocks

/-- Private site bits and individual visits of the expanded repeated boxes. -/
def Site.expandedLoad (s : Site) : ℕ := s.work + s.directory.visitCount

/-- The retained block list is literally the old one, with no extra lookups
from the newly appended wiring equalities. -/
theorem Site.retain_blocks (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).directory.blocks = s.directory.blocks := by
  change Directory.resolvedRows s.boxes (s.retain n cuts).rows = Directory.resolvedRows s.boxes s.rows
  have hempty : Directory.resolvedRows s.boxes (cuts.map (Slice.record s)) = [] := by
    apply Directory.resolvedRows_wires
    intro r hr id base copies stride
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    simp [Slice.record]
  rw [s.retain_rows,Directory.resolvedRows_append,hempty,List.append_nil]

private theorem tieWords (s : Site) (cuts : List Slice) :
    ((cuts.map (Slice.record s)).flatMap Packet.record).length = 9*cuts.length := by
  induction cuts with
  | nil => rfl
  | cons c cuts ih => simp [Slice.record,Packet.record,Packet.port,ih,Nat.mul_succ]

private theorem tieGuards (s : Site) (cuts : List Slice) :
    ((cuts.map (Slice.record s)).map Record.guardMassBound).sum = 1024*cuts.length := by
  induction cuts with
  | nil => rfl
  | cons c cuts ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,ih]
    change 1024 + 1024 * cuts.length = 1024 * cuts.length + 1024
    omega

/-- Each actual emitted tie costs nine serialized words and 1,025 guard nodes.
The original row count prefix and private table packet still occur once. -/
theorem Site.staticNodes_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).staticNodes = s.staticNodes + 1034*cuts.length := by
  simp only [staticNodes,s.retain_blocks,s.retain_rows,Directory.recordNodes,Packet.fieldList,
    List.length_cons,List.flatMap_append,List.length_append,List.length_map,List.map_append,List.sum_append,
    tieWords,tieGuards]
  simp only [Site.retain]
  omega

/-- Carrying the old complete bank and factor observations adds exactly the
previous input width to the cumulative expanded budget. -/
theorem Site.expandedLoad_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).expandedLoad = s.expandedLoad + s.incoming := by
  simp only [expandedLoad,Directory.visitCount_eq,s.retain_occurrences]
  change s.work + s.incoming + s.directory.occurrences.length = _
  omega

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {ne np : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- The physical incoming array has one lane for every distinct incident cable
bit and attached external bit; the virtual site's self-loops appear once. -/
theorem incoming_eq_widths :
    incoming N v = incidentWidth N v + portWidth N v := by
  let wire := (Fintype.equivFin N.Edge).toEmbedding
  let port := (Fintype.equivFin P).toEmbedding
  have h := Fintype.card_congr (sourceOrder N wire port v)
  rw [Fintype.card_fin] at h
  simpa only [InputLane,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,incidentWidth,portWidth]
    using h.symm

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m) (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (binName : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout

variable (old : p.layout.Site) {next : ℕ} (oldID : p.layout.Edge ↪ Fin ne)
  (newID : (G e p bin perm positive first q).Edge ↪ Fin next)

/-- The actual cut-descriptor enumeration has the cardinal charged at its
owning physical site, including the retained self-loop convention. -/
theorem layerCuts_length :
    (layerCuts e p bin perm binName positive first q old oldID newID portID).length =
      tieRows (G e p bin perm positive first q) (gathered e p bin perm positive first q (.inl old)) (.inl old) := by
  rw [old_tieRows e p bin perm positive first q old]
  simp [layerCuts,LayerRow]

/-- The actual sparse site-local program installed at this inherited site fits
the same cumulative fields that are propagated by the typed adaptive history. -/
theorem Site.retain_charged (s : Site) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = Inherited.incoming p.layout old) (hs : s.staticNodes ≤ prior old) (he : s.expandedLoad ≤ payload old) :
    let cuts := layerCuts e p bin perm binName positive first q old oldID newID portID
    let out := s.retain (Inherited.incoming (G e p bin perm positive first q) (.inl old)) cuts
    out.staticNodes ≤ nextPrior e p bin perm positive first q prior (.inl old) ∧
      out.expandedLoad ≤ nextPayload e p bin perm positive first q payload (.inl old) := by
  dsimp only
  rw [s.staticNodes_retain,s.expandedLoad_retain,layerCuts_length,hin,incoming_eq_widths p.layout old]
  dsimp only [nextPrior,Sum.elim_inl,nextPayload]
  exact ⟨Nat.add_le_add hs (Nat.mul_le_mul_right _ (by decide)),Nat.add_le_add_right he _⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankBirthCharges.lean
section

/-! # Exact resource accounting when a persistent seed site is born

The frozen packet and its actual private table determine the fixed costs.
Clipped-hook equalities contribute nine words and 1,025 public guard nodes
each. All paid visits resolve to the unique local table at the selected count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse Crossing BankCharges BankPacket Shortening Shortening.StaticRows
open scoped Classical

private theorem equalityCosts (rs : List Record)
    (hr : ∀ r ∈ rs, ∃ n w s t, r = .equal n w s t) :
    (rs.flatMap Packet.record).length = 9*rs.length ∧ Directory.recordNodes rs = 1025*rs.length := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨n,w,s,t,rfl⟩ := hr r List.mem_cons_self
    obtain ⟨hword,hguard⟩ := ih (fun u hu => hr u (.tail _ hu))
    constructor
    · simp [Packet.record,Packet.port,hword,Nat.mul_succ]
    · change Directory.recordNodes ([Record.equal n w s t] ++ rs) = _
      rw [Directory.recordNodes_append,hguard]
      simp [Directory.recordNodes,Record.guardMassBound,Nat.mul_succ,Nat.add_comm]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The complete intrinsic site directory created by a frozen seed template
with appended clipped equalities. The formulas hold for all installed bit
addresses and every attained count vector. -/
theorem Site.birth_metrics (s : Site) (position : e.Entry → ℕ) (first : Fin D × Bool)
    (v : TemplateSite e) (x : (format e first v).1 → ℕ) (extra : List Record) (j : ℕ) (h : Fin e.count → ℕ)
    (hb : s.boxes = metadata e position v)
    (hr : s.rows = (format e first v).2.map (RecordCode.read x) ++ extra)
    (he : ∀ r ∈ extra, ∃ n w a b, r = .equal n w a b)
    (hx : ResolvedOperands e position first s.boxes h v x) :
    s.staticNodes = InheritedBank.staticLoad e first v + 1034*extra.length ∧
      s.expandedLoad = s.work + bankUses e j h v := by
  let rs := (format e first v).2.map (RecordCode.read x)
  let bs := Directory.resolvedRows s.boxes rs
  have none : Directory.resolvedRows s.boxes extra = [] := by
    apply Directory.resolvedRows_wires
    intro r hm id b c st
    obtain ⟨n,w,a,d,rfl⟩ := he r hm
    simp
  have blocks : s.directory.blocks = bs := by
    change Directory.resolvedRows s.boxes s.rows = _
    rw [hr,Directory.resolvedRows_append,none,List.append_nil]
  have words := encoded_words e position first v x
  change (Packet.fieldList Packet.record rs).length +
    (Packet.fieldList (Packet.fieldList Packet.factor) (metadata e position v)).length = wordCount e first v at words
  obtain ⟨hw,hg⟩ := equalityCosts extra he
  have wg : (Packet.fieldList Packet.record s.rows).length = (Packet.fieldList Packet.record rs).length + 9*extra.length := by
    rw [hr]
    simp only [Packet.fieldList,List.length_cons,List.flatMap_append,List.length_append,hw,rs]
    omega
  have g : Directory.recordNodes s.rows = guardNodes e first v + 1025*extra.length := by
    rw [hr,Directory.recordNodes_append,emitted_recordNodes,hg]
  have t : Directory.tableNodes s.boxes = stored e v := hb ▸ emitted_tableNodes e position v
  obtain ⟨hs,hv⟩ := emitted_blocks e position first s.boxes j h v x hx
  change Directory.blockNodes bs = _ at hs
  change (bs.map fun b => b.copies*b.factors.length).sum = _ at hv
  constructor
  · rw [staticNodes,wg,g,t,blocks,hs,hb,InheritedBank.staticLoad]
    omega
  · rw [expandedLoad,Directory.visitCount,blocks,hv]

namespace PaidSite

variable (position : e.Entry → ℕ) (first : Fin D × Bool) (a : Fin e.count) (v : (e.net a).Site)
  (j : ℕ) (h : Fin e.count → ℕ) (incoming : ℕ)
  (starts : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)) → ℕ)

/-- The actual intrinsic paid birth directory has its fixed sparse template
cost and the exact copy-dependent work/visit volume of the physical output. -/
theorem born_charges :
    let w := PaidBox.widths (e.net a) v
    let born := born w (h a) incoming starts (PaidBox.tableFactor e position a v)
    let site : TemplateSite e := .inr (.inr ⟨a,v⟩)
    born.staticNodes = InheritedBank.staticLoad e first site ∧ born.expandedLoad = volume e j h site := by
  intro w state site
  let x := PaidBinding.fields w (h a) 0 0 (source w (h a) starts)
  have hb : state.boxes = metadata e position site := rfl
  have hr : state.rows = (format e first site).2.map (RecordCode.read x) ++ [] := by
    simp [state,Site.rows,born,PaidBinding.fragment,x,site,format,w]
  have hx : ResolvedOperands e position first state.boxes h site x := ⟨rfl,rfl⟩
  obtain ⟨hs,he⟩ := state.birth_metrics e position first site x [] j h hb hr (by simp) hx
  refine ⟨by simpa using hs,he.trans ?_⟩
  change (h a*(∑ r,w r)+h a*(∑ r,w r)) + h a = h a*(1+2*(∑ r,w r))
  ring

end PaidSite

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankInheritedPlacedMass.lean
section

/-! # Final placement of a retained sparse history

Absolute bit addresses translate together, and the stable box prefix selects
the same one-copy private factor list. This preserves the serialized record
length, public guard nodes, resolved sweep nodes and individual visit counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

private theorem recordWordLength (r : Record) (off base : ℕ) :
    (Packet.record ((r.shift off).rebaseBox base)).length = (Packet.record r).length := by
  cases r <;> simp [Record.shift,Record.rebaseBox,Packet.record,Packet.port,Packet.fieldList,Packet.route,Function.comp_def]

private theorem guardShift (r : Record) (off : ℕ) : (r.shift off).guardMassBound = r.guardMassBound := by
  cases r <;> simp [Record.shift,Record.guardMassBound]

private theorem blocksShift (boxes : List (List Factor)) (rows : List Record) (off : ℕ) :
    Directory.resolvedRows boxes (rows.map (fun r => r.shift off)) =
      (Directory.resolvedRows boxes rows).map (fun b => {b with base := off+b.base}) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp [Directory.resolvedRows,Directory.blocks,Record.shift] at ih ⊢ <;> exact ih

/-- Word counts and all three costs of the actual final relocated records.
Each table lookup uses its true slot in the complete merged table. -/
theorem Site.placed_metrics (s : Site) (off base : ℕ) (boxes : List (List Factor))
    (valid : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (slot : ∀ i < s.boxes.length, boxes.getD (base+i) [] = s.boxes.getD i []) :
    let rows := s.placedRows off base
    let bs := Directory.resolvedRows boxes rows
    (Packet.fieldList Packet.record rows).length = (Packet.fieldList Packet.record s.rows).length ∧
      Directory.recordNodes rows = Directory.recordNodes s.rows ∧
      Directory.blockNodes bs = Directory.blockNodes s.directory.blocks ∧
      (bs.map fun b => b.copies*b.factors.length).sum = s.directory.visitCount := by
  intro rows bs
  let translated : Directory := ⟨s.boxes,s.rows.map (fun r => r.shift off),[]⟩
  have href : ∀ r ∈ translated.records, r.BoxRefFits s.boxes.length := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    have ok := valid t ht
    cases t <;> exact ok
  have relocated := translated.blocks_rebaseBoxes_of_getD boxes base href slot
  have hb : bs = s.directory.blocks.map (fun b => {b with base := off+b.base}) := by
    have he : bs = (translated.rebaseBoxes boxes base).blocks := by
      change Directory.resolvedRows boxes (s.rows.map _) = Directory.resolvedRows boxes ((s.rows.map _).map _)
      rw [List.map_map]
      rfl
    rw [he,relocated]
    exact blocksShift s.boxes s.rows off
  refine ⟨?_,?_,?_,?_⟩
  · simp [rows,Site.placedRows,Packet.fieldList,List.length_flatMap,Function.comp_def,recordWordLength]
  · simp only [rows,Site.placedRows,Directory.recordNodes,List.length_map,List.map_map,Function.comp_def,
      Record.rebaseBox_guardMassBound,guardShift]
  · rw [hb]
    simp only [Directory.blockNodes,List.map_map,Function.comp_def]
  · rw [hb]
    simp only [Directory.visitCount,List.map_map,Function.comp_def]

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnFieldRuns.lean
section

/-! # Consecutive zero and equality intervals for exterior port sewing

A partial map of old lanes to new source lanes determines a zero clamp or
an equality at every old bit. A maximal consecutive interval with constant
translation uses a single sparse record, including a contiguous interval
of unoccupied lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical

/-- One interval of the old incidence word, either copied with unit stride
from a new public interval or pinned to zero throughout. -/
structure Interval where
  /-- First occupied lane in the predecessor word. -/
  oldStart : ℕ
  /-- Number of consecutive old lanes represented by this descriptor. -/
  width : ℕ
  /-- First new source lane, or a zero clamp for this entire interval. -/
  source : Option ℕ

/-- The interval descriptions really cover the complete partial input map. -/
structure Covers {old next : ℕ} (runs : List Interval) (read : Fin old → Option (Fin next)) : Prop where
  oldFit : ∀ p ∈ runs, p.oldStart+p.width ≤ old
  newFit : ∀ p ∈ runs, ∀ j, p.source = some j → j+p.width ≤ next
  agrees : ∀ p ∈ runs, ∀ i < p.width, ∀ k : Fin old, k.val = p.oldStart+i →
    (read k).map Fin.val = p.source.map (·+i)
  covers : ∀ k : Fin old, ∃ p ∈ runs, ∃ i < p.width, k.val = p.oldStart+i

private def start {α : Type*} [DecidableEq α] (label : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | j+1 => if label (j+1) = label j then start label j else j+1

private theorem start_le {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) : start label k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold start; split <;> omega

private theorem start_mono {α : Type*} [DecidableEq α] (label : ℕ → α) : Monotone (start label) := by
  apply monotone_nat_of_le_succ
  intro k
  have h := start_le label k
  rw [start]
  split <;> omega

private theorem start_idem {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) :
    start label (start label k) = start label k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : label (k+1) = label k
    · simpa only [start,h,ite_true] using ih
    · simp only [start,h,ite_false]

private theorem label_start {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) :
    label k = label (start label k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : label (k+1) = label k
    · simpa only [start,h,ite_true] using ih
    · simp only [start,h,ite_false]

private def slope {old next : ℕ} (read : Fin old → Option (Fin next)) (k : ℕ) : Option ℤ :=
  if h : k < old then (read ⟨k,h⟩).map (fun j => (j.val : ℤ)-k) else none

private def runStart {old next : ℕ} (read : Fin old → Option (Fin next)) (k : Fin old) : Fin old :=
  ⟨start (slope read) k.val,(start_le _ k.val).trans_lt k.isLt⟩

private def interval {old next : ℕ} (read : Fin old → Option (Fin next)) (k : Fin old) : Interval :=
  ⟨(runStart read k).val,k.val+1-(runStart read k).val,(read (runStart read k)).map Fin.val⟩

/-- Exactly the final lane of each maximal consecutive constant translation
contributes a row, in increasing order of that lane. Zero-clamped runs have a single absent translation. -/
noncomputable def intervals {old next : ℕ} (read : Fin old → Option (Fin next)) : List Interval :=
  ((Finset.univ.filter (fun k : Fin old => ∀ j : Fin old, runStart read j = runStart read k → j ≤ k)).sort).map
    (interval read)

private theorem interval_agrees {old next : ℕ} (read : Fin old → Option (Fin next)) (last : Fin old)
    (i : ℕ) (hi : i < (interval read last).width) (k : Fin old) (hk : k.val = (interval read last).oldStart+i) :
    (read k).map Fin.val = (interval read last).source.map (·+i) := by
  let l := runStart read last
  have hl : l.val ≤ last.val := start_le _ _
  change i < last.val+1-l.val at hi
  change k.val = l.val+i at hk
  have hkey : start (slope read) k.val = l.val := by
    apply le_antisymm
    · exact start_mono (slope read) (by omega : k.val ≤ last.val)
    · calc
        l.val = start (slope read) l.val := (start_idem (slope read) last.val).symm
        _ ≤ start (slope read) k.val := start_mono (slope read) (by omega : l.val ≤ k.val)
  have lab := label_start (slope read) k.val
  rw [hkey] at lab
  simp only [slope,k.isLt,l.isLt,dite_true,Fin.eta] at lab
  change (read k).map Fin.val = ((read l).map Fin.val).map (·+i)
  cases ha : read k <;> cases hb : read l <;> simp_all [Option.map_some,Option.map_none]
  omega

/-- The maximal intervals are a complete in-bounds cover of the actual
partial lane map, for all widths including zero. -/
theorem intervals_cover {old next : ℕ} (read : Fin old → Option (Fin next)) : Covers (intervals read) read := by
  have getLast (p : Interval) (hp : p ∈ intervals read) : ∃ j : Fin old, interval read j = p := by
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hp
    exact ⟨j,hj⟩
  constructor
  · intro p hp
    obtain ⟨j,rfl⟩ := getLast p hp
    have h := start_le (slope read) j.val
    have hb := j.isLt
    simp only [interval,runStart]
    omega
  · intro p hp z hz
    obtain ⟨j,rfl⟩ := getLast p hp
    let l := runStart read j
    have hl : l.val ≤ j.val := start_le _ _
    have q := interval_agrees read j (j.val-l.val) (by change j.val-l.val < j.val+1-l.val; omega)
      j (by change j.val=l.val+(j.val-l.val); omega)
    rw [hz] at q
    cases hj : read j with
    | none => simp [hj] at q
    | some a =>
      simp [hj] at q
      have ha := a.isLt
      change z+(j.val+1-l.val) ≤ next
      omega
  · intro p hp
    obtain ⟨j,rfl⟩ := getLast p hp
    exact interval_agrees read j
  · intro k
    let members := Finset.univ.filter (fun j : Fin old => runStart read j = runStart read k)
    have hk : k ∈ members := by simp [members]
    let last := members.max' ⟨k,hk⟩
    have same : runStart read last = runStart read k := (Finset.mem_filter.mp (members.max'_mem ⟨k,hk⟩)).2
    have lastMem : interval read last ∈ intervals read := by
      apply List.mem_map.mpr
      refine ⟨last,(Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩),rfl⟩
      intro j hj
      exact members.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.trans same⟩)
    have hk' : k.val ≤ last.val := members.le_max' k hk
    have hl : (runStart read last).val ≤ k.val := same ▸ start_le (slope read) k.val
    refine ⟨interval read last,lastMem,k.val-(runStart read last).val,?_,?_⟩
    · change k.val-(runStart read last).val < last.val+1-(runStart read last).val
      omega
    · exact (Nat.add_sub_of_le hl).symm

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnFieldStaging.lean
section

/-! # Staging a terminal program's original input across exterior sewing

The predecessor's incidence word becomes part of its private bank. Maximal
live runs are tied to their actual source intervals and maximal vacant
runs are zero-pinned. These records force a unique filling at every
public input and retain every successful original observation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open CellSparse Inherited
open scoped BigOperators Classical
open private bits_left bits_right from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

/-- Absolute sparse equality or zero descriptor for this interval of the old input. -/
def Interval.record (s : Site) (p : Interval) : Record :=
  match p.source with
  | none => .zero 1 p.width ⟨s.work+p.oldStart,0,1⟩
  | some j => .equal 1 p.width ⟨s.work+p.oldStart,0,1⟩ ⟨s.size+j,0,1⟩

/-- The prior program is retained and its prior input is now uniquely
staged by the physical sewn interval rows. -/
def stage (s : Site) (n : ℕ) (runs : List Interval) : Site :=
  ⟨s.size,n,s.boxes,(runs.map (Interval.record s)) :: s.layers⟩

/-- The actual records appear in old-to-new order and each interval has one descriptor. -/
theorem stage_rows (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).rows = s.rows ++ runs.map (Interval.record s) := by
  simp [stage,Site.rows,List.flatten_append]

/-- Adding the staging descriptors preserves the complete ordered factor visit list. -/
theorem stage_occurrences (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).directory.occurrences = s.directory.occurrences := by
  let visit (r : Record) := match r with
    | .box id base copies stride => (List.range copies).flatMap fun i =>
      (s.boxes.getD id []).map (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))
    | _ => []
  have noVisits (p : Interval) : visit (Interval.record s p) = [] := by
    cases h : p.source <;> simp [visit,Interval.record,h]
  have empty : (runs.flatMap (fun _ => ([] : List Occurrence))) = [] := by induction runs <;> simp_all
  change (stage s n runs).rows.flatMap visit = s.rows.flatMap visit
  simp only [stage_rows,List.flatMap_append,List.flatMap_map,noVisits,empty,List.append_nil]

private theorem stage_observe (s : Site) (n : ℕ) (runs : List Interval) (bank : ℕ → Bool) :
    (stage s n runs).observe bank = if ∀ p ∈ runs, (p.record s).Valid s.boxes bank then s.observe bank else none := by
  have obs : (stage s n runs).directory.observations bank = s.directory.observations bank := by
    unfold Directory.observations
    rw [stage_occurrences]
  simp only [Site.observe,stage_rows,List.forall_mem_append,List.forall_mem_map,obs]
  change (if (∀ r ∈ s.rows, r.Valid s.boxes bank) ∧ (∀ p ∈ runs, (p.record s).Valid s.boxes bank) then
    s.directory.observations bank else none) = _
  split_ifs <;> simp_all

private theorem interval_valid (s : Site) (p : Interval) (bank : ℕ → Bool) :
    (p.record s).Valid s.boxes bank ↔ ∀ i < p.width, bank (s.work+(p.oldStart+i)) =
      (p.source.map (·+i)).elim false (fun j => bank (s.size+j)) := by
  cases h : p.source <;>
    simp only [Interval.record,h,Record.Valid,zeroValid,equalValid,Port.atBit,Nat.mul_zero,Nat.add_zero,
      Nat.mul_one,Nat.add_assoc,Option.map_none,Option.map_some,Option.elim_none,Option.elim_some]
  all_goals exact ⟨fun hh => hh 0 (by decide),fun hh _ _ => hh⟩

private theorem stages_iff (s : Site) {n : ℕ} (runs : List Interval) (read : Fin s.incoming → Option (Fin n))
    (cover : Covers runs read) (bank : ℕ → Bool) :
    (∀ p ∈ runs, (p.record s).Valid s.boxes bank) ↔ ∀ k : Fin s.incoming,
      bank (s.work+k.val) = (read k).elim false (fun j => bank (s.size+j.val)) := by
  have entry (k : Fin s.incoming) : ((read k).map Fin.val).elim false (fun j => bank (s.size+j)) =
      (read k).elim false (fun j => bank (s.size+j.val)) := by cases read k <;> rfl
  constructor
  · intro h k
    obtain ⟨p,hp,i,hi,hk⟩ := cover.covers k
    rw [← entry k,cover.agrees p hp i hi k hk,hk]
    exact (interval_valid s p bank).mp (h p hp) i hi
  · intro h p hp
    apply (interval_valid s p bank).mpr
    intro i hi
    let k : Fin s.incoming := ⟨p.oldStart+i,(Nat.add_lt_add_left hi _).trans_le (cover.oldFit p hp)⟩
    have eqn := (h k).trans (entry k).symm
    rw [cover.agrees p hp i hi k rfl] at eqn
    exact eqn

/-- For every raw bit assignment the new stage is local, including its
zero clamps, shared destination lanes and all older observations. -/
theorem stage_local (s : Site) (loc : s.Local) {n : ℕ} (runs : List Interval)
    (read : Fin s.incoming → Option (Fin n)) (cover : Covers runs read) : (stage s n runs).Local := by
  intro a b h
  have old := loc a b (fun j hj => h j (hj.trans_le (Nat.le_add_right _ _)))
  have test : (∀ p ∈ runs, (p.record s).Valid s.boxes a) ↔ ∀ p ∈ runs, (p.record s).Valid s.boxes b := by
    rw [stages_iff s runs read cover,stages_iff s runs read cover]
    apply forall_congr'
    intro k
    have l := h (s.work+k.val) ((Nat.add_lt_add_left k.isLt _).trans_le (Nat.le_add_right _ _))
    rw [l]
    cases hk : read k with
    | none => rfl
    | some j =>
      simp only [Option.elim_some]
      rw [h (s.size+j.val) (Nat.add_lt_add_left j.isLt _)]
  simp only [stage_observe,propext test,old]

/-- Exactly one predecessor incidence assignment retains the original observation. -/
theorem stage_observe_bits (s : Site) (loc : s.Local) {n : ℕ} (runs : List Interval)
    (read : Fin s.incoming → Option (Fin n)) (cover : Covers runs read)
    (g : Fin s.work → Bool) (old : Fin s.incoming → Bool) (new : Fin n → Bool) :
    (stage s n runs).observe (bits (Fin.append g old) new) =
      if old = fun k => (read k).elim false new then s.observe (bits g old) else none := by
  let b := bits (Fin.append g old) new
  have l (k : Fin s.incoming) : b (s.work+k.val) = old k :=
    (bits_left (Fin.append g old) new (k.natAdd s.work)).trans (Fin.append_right g old k)
  have r (j : Fin n) : b (s.size+j.val) = new j := bits_right (Fin.append g old) new j
  have test : (∀ p ∈ runs, (p.record s).Valid s.boxes b) ↔ old = fun k => (read k).elim false new := by
    rw [stages_iff s runs read cover,funext_iff]
    apply forall_congr'
    intro k
    rw [l]
    cases read k <;> simp [r]
  have same : s.observe b = s.observe (bits g old) := loc _ _ fun i hi => by
    change i < s.work+s.incoming at hi
    rw [show b i = Fin.append g old ⟨i,hi⟩ from bits_left _ _ ⟨i,hi⟩,bits,dite_eq_left hi]
  rw [stage_observe]
  change (if ∀ p ∈ runs, (p.record s).Valid s.boxes b then s.observe b else none) = _
  by_cases h : old = fun k => (read k).elim false new
  · rw [ite_eq_left (test.mpr h),ite_eq_left h,same]
  · rw [ite_eq_right (fun hv => h (test.mp hv)),ite_eq_right h]

/-- Summing the new private tapes gives the old site's exact field value at
the selected sources, with zero for every missing old input lane. -/
theorem stage_value {K : Type*} [AddCommMonoid K] (s : Site) (loc : s.Local) {n : ℕ} (runs : List Interval)
    (read : Fin s.incoming → Option (Fin n)) (cover : Covers runs read)
    (weight : List (Bool × Option ℕ) → K) (new : Fin n → Bool) :
    (stage s n runs).value weight new = s.value weight (fun k => (read k).elim false new) := by
  let term (w : Fin (s.work+s.incoming) → Bool) :=
    ((stage s n runs).observe (bits w new)).elim 0 weight
  change (∑ w, term w) = _
  rw [← (Fin.appendEquiv (α := Bool) s.work s.incoming).sum_comp term,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  change (∑ old, ((stage s n runs).observe (bits (Fin.append g old) new)).elim 0 weight) = _
  simp_rw [stage_observe_bits s loc runs read cover]
  rw [Finset.sum_eq_single (fun k => (read k).elim false new)]
  · simp
  · intro old _ h
    simp [h]
  · simp

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentSource.lean
section

/-! # Public interval fragments in the exterior sewing frame

The four words store the site, old start, positive width, and optional source
start. Two flags mark a live fragment and an occupied new source. Ordered
fragments are coalesced whenever the two partial translations continue.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open ParseBatchSort

/-- The enable and source-presence flags, followed by the four physical words. -/
abbrev Column (w : ℕ) := Bool ⊕ (Fin 4 × Fin w)

/-- The sparse physical rectangle with one slot for each possible fragment. -/
abbrev Pin (n w : ℕ) := Fin n × Column w

/-- A genuine fragment carries its site owner and its partial interval map. -/
structure Parsed where
  /-- Public ordinal of the site owning the predecessor interval. -/
  site : ℕ
  /-- Predecessor range and its partial translation into the new incidence word. -/
  run : Interval

/-- The scalar represented by one physical field. -/
def word {w : ℕ} (x : Column w → Bool) (k : Fin 4) : ℕ := value (fun j => x (.inr (k,j)))

/-- Decode one slot, interpreting its source word only on a sourced row. -/
def parseRow {w : ℕ} (x : Column w → Bool) : Parsed :=
  ⟨word x 0,⟨word x 1,word x 2,if x (.inl true) then some (word x 3) else none⟩⟩

/-- Enable bit of one slot of the fixed physical rectangle. -/
def active {n w : ℕ} (x : Pin n w → Bool) (i : Fin n) := x (i,.inl false)

/-- The site, old interval and optional new source stored at one physical slot. -/
def parse {n w : ℕ} (x : Pin n w → Bool) (i : Fin n) := parseRow (fun j => x (i,j))

/-- The true input list in physical order. -/
def list {n w : ℕ} (x : Pin n w → Bool) : List Parsed :=
  (List.finRange n).filterMap fun i => if active x i then some (parse x i) else none

/-- Consecutive fragments of the same site continue either a clamp or a translation. -/
def Parsed.compatible (a b : Parsed) : Prop :=
  a.site = b.site ∧ a.run.oldStart+a.run.width = b.run.oldStart ∧ a.run.source.map (·+a.run.width) = b.run.source

instance (a b : Parsed) : Decidable (a.compatible b) := by unfold Parsed.compatible; infer_instance

/-- Merge two continuing partial translations into the left-hand descriptor. -/
def Parsed.join (a b : Parsed) : Parsed := ⟨a.site,⟨a.run.oldStart,a.run.width+b.run.width,a.run.source⟩⟩

/-- Prepend a physical fragment to an already coalesced chronological list. -/
def prepend (a : Parsed) : List Parsed → List Parsed
  | [] => [a]
  | b::bs => if a.compatible b then a.join b::bs else a::b::bs

/-- The chronological list of maximal partial translations. -/
def coalesce (xs : List Parsed) : List Parsed := xs.foldr prepend []

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnFieldRunCount.lean
section

/-! # Maximal exterior staging intervals fit any genuine interval cover

Each physical row translates one old interval with a fixed displacement
or pins the entire interval to zero. It can therefore contain the final
lane of at most one maximal run of the actual partial source map.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical


private theorem cover_label {old next : ℕ} {read : Fin old → Option (Fin next)} {runs : List Interval}
    (cover : Covers runs read) (p : Interval) (hp : p ∈ runs) (k : Fin old)
    (h₁ : p.oldStart ≤ k.val) (h₂ : k.val < p.oldStart+p.width) :
    slope read k.val = p.source.map (fun j => (j : ℤ)-p.oldStart) := by
  have h := cover.agrees p hp (k.val-p.oldStart) (by omega) k (Nat.add_sub_of_le h₁).symm
  change (if h : k.val < old then (read ⟨k.val,h⟩).map (fun j => (j.val : ℤ)-k.val) else none) = _
  rw [dite_eq_left k.isLt]
  cases a : read k <;> cases b : p.source <;> simp_all
  omega

private theorem start_eq_of_constant {α : Type*} [DecidableEq α] (label : ℕ → α) (i j : ℕ) (hij : i ≤ j)
    (same : ∀ k, i ≤ k → k ≤ j → label k = label i) : start label j = start label i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h : label (j+1) = label j := (same _ (by omega) le_rfl).trans (same _ hij (by omega)).symm
    rw [start,ite_eq_left h]
    exact ih fun k hl hr => same k hl (by omega)

/-- The canonical zero/equality rows never exceed the size of any physical
interval description covering the same partial source map. -/
theorem intervals_length_le {old next : ℕ} (read : Fin old → Option (Fin next)) (runs : List Interval)
    (cover : Covers runs read) : (intervals read).length ≤ runs.length := by
  let ends := Finset.univ.filter (fun k : Fin old => ∀ j : Fin old, runStart read j = runStart read k → j ≤ k)
  have existsRow (k : Fin old) : ∃ a : Fin runs.length,
      (runs.get a).oldStart ≤ k.val ∧ k.val < (runs.get a).oldStart+(runs.get a).width := by
    obtain ⟨p,hp,i,hi,hk⟩ := cover.covers k
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp hp
    exact ⟨a,ha ▸ by omega⟩
  let assign (k : ↥ends) := (existsRow k.val).choose
  have bound (k : ↥ends) := (existsRow k.val).choose_spec
  have inj : Function.Injective assign := by
    intro a b h
    have ha := bound a
    have hb := bound b
    change (runs.get (assign a)).oldStart ≤ a.val.val ∧ a.val.val < (runs.get (assign a)).oldStart+(runs.get (assign a)).width at ha
    change (runs.get (assign b)).oldStart ≤ b.val.val ∧ b.val.val < (runs.get (assign b)).oldStart+(runs.get (assign b)).width at hb
    rw [h] at ha
    let row := runs.get (assign b)
    have mem : row ∈ runs := List.get_mem ..
    have same {i j : Fin old} (ij : i ≤ j) (ilo : row.oldStart ≤ i.val) (jhi : j.val < row.oldStart+row.width) :
        runStart read j = runStart read i := by
      apply Fin.ext
      apply start_eq_of_constant _ _ _ ij
      intro k hl hr
      let t : Fin old := ⟨k,hr.trans_lt j.isLt⟩
      exact (cover_label cover row mem t (by dsimp [t]; omega) (by dsimp [t]; omega)).trans
        (cover_label cover row mem i ilo (by omega)).symm
    have equal : runStart read a.val = runStart read b.val := by
      rcases le_total a.val b.val with h₁ | h₂
      · exact (same h₁ ha.1 hb.2).symm
      · exact same h₂ hb.1 ha.2
    have aMax := (Finset.mem_filter.mp a.property).2
    have bMax := (Finset.mem_filter.mp b.property).2
    exact Subtype.ext (le_antisymm (bMax a.val equal) (aMax b.val equal.symm))
  change (ends.sort.map (interval read)).length ≤ runs.length
  rw [List.length_map,Finset.length_sort,← Fintype.card_coe]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective assign inj

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentRuns.lean
section

/-! # Sparse endpoint characterization of the canonical exterior sewing runs

An ordered stream of contiguous fragments represents the partial predecessor-to-source
map. Its positive maximal blocks have exactly the endpoints of the canonical lane
definition. No lane-wise gate circuit is involved in the comparison.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open scoped Classical



/-- Chronological coverage of a suffix by contiguous intervals, with all starts and ends in bounds. -/
def Partition (limit : ℕ) : ℕ → List Interval → Prop
  | k, [] => k = limit
  | k, p::tail => p.oldStart = k ∧ p.oldStart+p.width ≤ limit ∧ Partition limit (p.oldStart+p.width) tail

/-- A fragment reads consecutive source lanes or clamps its entire predecessor interval to zero. -/
def Good {old next : ℕ} (read : Fin old → Option (Fin next)) (p : Interval) : Prop :=
  ∀ i < p.width, ∀ k : Fin old, k.val = p.oldStart+i →
    (read k).map Fin.val = p.source.map (·+i)

/-- The constant translation of an interval, or the unique zero-clamp label. -/
def label (p : Interval) := p.source.map (fun u => (u : ℤ)-p.oldStart)

/-- Consecutive nonempty fragments have the same label exactly when the latter starts at the
next source lane of the former, including two adjacent zero clamps. -/
theorem label_eq_iff (p q : Interval) (atNext : q.oldStart = p.oldStart+p.width) :
    label p = label q ↔ p.source.map (·+p.width) = q.source := by
  cases hp : p.source <;> cases hq : q.source <;> simp [label,hp,hq,atNext]
  omega

variable {old next : ℕ} (read : Fin old → Option (Fin next))

private theorem lane_label {p : Interval} (good : Good read p) (k : Fin old)
    (lo : p.oldStart ≤ k.val) (hi : k.val < p.oldStart+p.width) : slope read k.val = label p := by
  have h := good (k.val-p.oldStart) (by omega) k (Nat.add_sub_of_le lo).symm
  change (if h : k.val < old then (read ⟨k.val,h⟩).map (fun j => (j.val : ℤ)-k.val) else none) =
    p.source.map (fun j => (j : ℤ)-p.oldStart)
  rw [dite_eq_left k.isLt]
  cases a : read k <;> cases b : p.source <;> simp_all
  omega

/-- Canonical ends in the suffix beginning at the supplied predecessor lane. -/
private def endsFrom (atLane : ℕ) : Finset (Fin old) :=
  Finset.univ.filter fun k => atLane ≤ k.val ∧ ∀ j : Fin old, runStart read j = runStart read k → j ≤ k

private theorem ext_interval {p q : Interval} (a : p.oldStart=q.oldStart) (b : p.width=q.width)
    (c : p.source=q.source) : p=q := by
  cases p; cases q; simp_all

private theorem canon_suffix (runs : List Interval) (atLane : ℕ) (tiles : Partition old atLane runs)
    (positive : ∀ p ∈ runs, 0 < p.width) (good : ∀ p ∈ runs, Good read p)
    (separate : runs.IsChain (fun p q => label p ≠ label q))
    (first : atLane < old → start (slope read) atLane = atLane) :
    ((endsFrom read atLane).sort.map (interval read)) = runs := by
  induction runs generalizing atLane with
  | nil =>
    have h : endsFrom read atLane = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have low := (Finset.mem_filter.mp hk).2.1
      change atLane=old at tiles
      omega
    simp [h]
  | cons p tail ih =>
    obtain ⟨hp,cap,tiled⟩ := tiles
    subst atLane
    have pw := positive p List.mem_cons_self
    let f : Fin old := ⟨p.oldStart,by omega⟩
    let z : Fin old := ⟨p.oldStart+p.width-1,by omega⟩
    have zlo : p.oldStart ≤ z.val := by dsimp [z]; omega
    have zhi : z.val < p.oldStart+p.width := by dsimp [z]; omega
    have zend : z.val+1 = p.oldStart+p.width := by dsimp [z]; omega
    have gp := good p List.mem_cons_self
    have key (k : Fin old) (lo : p.oldStart ≤ k.val) (hi : k.val < p.oldStart+p.width) :
        runStart read k = f := by
      apply Fin.ext
      change start (slope read) k.val = p.oldStart
      apply (start_eq_of_constant (slope read) p.oldStart k.val lo ?_).trans (first f.isLt)
      intro j low high
      let u : Fin old := ⟨j,high.trans_lt k.isLt⟩
      exact (lane_label read gp u low (high.trans_lt hi)).trans
        (lane_label read gp f le_rfl (by dsimp [f]; omega)).symm
    have zk := key z zlo zhi
    have fresh (h : p.oldStart+p.width < old) : start (slope read) (p.oldStart+p.width) = p.oldStart+p.width := by
      cases tail with
      | nil => change p.oldStart+p.width = old at tiled; omega
      | cons q rs =>
        obtain ⟨atNext,qcap,_⟩ := tiled
        have qw := positive q (List.mem_cons_of_mem p List.mem_cons_self)
        have distinct := (List.isChain_cons_cons.mp separate).1
        let j : Fin old := ⟨p.oldStart+p.width,h⟩
        have right := lane_label read (good q (List.mem_cons_of_mem p List.mem_cons_self)) j
          (by change q.oldStart ≤ p.oldStart+p.width; omega)
          (by change p.oldStart+p.width < q.oldStart+q.width; omega)
        have different : slope read (z.val+1) ≠ slope read z.val := by
          rw [zend,show slope read (p.oldStart+p.width)=label q from right,lane_label read gp z zlo zhi]
          exact Ne.symm distinct
        rw [←zend,start,ite_eq_right different]
    have last (j : Fin old) (hj : runStart read j = runStart read z) : j ≤ z := by
      by_contra hn
      have large : p.oldStart+p.width ≤ j.val := by change ¬ j.val ≤ z.val at hn; omega
      have past := start_mono (slope read) large
      rw [fresh (large.trans_lt j.isLt)] at past
      have hkey : start (slope read) j.val = p.oldStart := congrArg Fin.val (hj.trans zk)
      omega
    have union : endsFrom read p.oldStart = insert z (endsFrom read (p.oldStart+p.width)) := by
      ext k
      simp only [endsFrom,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · rintro ⟨low,atEnd⟩
        by_cases high : p.oldStart+p.width ≤ k.val
        · exact .inr ⟨high,atEnd⟩
        · have stop := atEnd z (zk.trans (key k low (by omega)).symm)
          exact .inl (Fin.ext (by change z.val ≤ k.val at stop; omega))
      · rintro (rfl|⟨high,atEnd⟩)
        · exact ⟨zlo,last⟩
        · exact ⟨by omega,atEnd⟩
    have sorted : (endsFrom read p.oldStart).sort = z :: (endsFrom read (p.oldStart+p.width)).sort := by
      rw [union]
      apply Finset.sort_insert
      · intro k hk
        exact zhi.le.trans (Finset.mem_filter.mp hk).2.1
      · intro hz
        exact Nat.not_le_of_lt zhi (Finset.mem_filter.mp hz).2.1
    have desc : interval read z = p := by
      have src := gp 0 pw f (by simp [f])
      rw [interval,zk]
      apply ext_interval
      · rfl
      · change z.val+1-p.oldStart = p.width; omega
      · cases H : p.source <;> simpa [H] using src
    rw [sorted,List.map_cons,desc]
    exact congrArg (p :: ·) (ih _ tiled (fun u hu => positive u (List.mem_cons_of_mem p hu))
      (fun u hu => good u (List.mem_cons_of_mem p hu)) separate.tail fresh)

/-- A positive chronological partition with different adjacent translations is exactly the
canonical ordered interval list of the actual lane map. Empty predecessors yield the empty list. -/
theorem canonical_of_partition (runs : List Interval) (tiles : Partition old 0 runs)
    (positive : ∀ p ∈ runs, 0 < p.width) (good : ∀ p ∈ runs, Good read p)
    (separate : runs.IsChain (fun p q => label p ≠ label q)) :
    runs = intervals read := by
  have e : endsFrom read 0 = Finset.univ.filter
      (fun k : Fin old => ∀ j : Fin old, runStart read j = runStart read k → j ≤ k) := by
    ext k; simp [endsFrom]
  rw [←canon_suffix read runs 0 tiles positive good separate (fun _ => rfl),e,intervals]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentNormalize.lean
section

/-! # Coalescing compatible fragments in one physical site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open scoped Classical

/-- Site-local action of one sparse predecessor record on the already compacted suffix. -/
def prependRun (p : Interval) : List Interval → List Interval
  | [] => [p]
  | q::qs => if p.oldStart+p.width = q.oldStart ∧ p.source.map (·+p.width) = q.source then
      ⟨p.oldStart,p.width+q.width,p.source⟩ :: qs else p::q::qs

/-- Chronological interval list obtained by merging only adjacent continuing words. -/
def localRuns (xs : List Interval) := xs.foldr prependRun []

variable {old next : ℕ} (read : Fin old → Option (Fin next))

/-- Joining two continuing descriptors retains their entire partial lane map. -/
private theorem join_good {p q : Interval} (pg : Good read p) (qg : Good read q)
    (atNext : p.oldStart+p.width = q.oldStart) (src : p.source.map (·+p.width) = q.source) :
    Good read ⟨p.oldStart,p.width+q.width,p.source⟩ := by
  intro i hi k hval
  change i < p.width+q.width at hi
  change k.val = p.oldStart+i at hval
  by_cases pre : i < p.width
  · exact pg i pre k hval
  · have h := qg (i-p.width) (by omega) k (by omega)
    change (read k).map Fin.val = p.source.map (·+i)
    rw [←src] at h
    cases a : p.source <;> simp only [a,Option.map_none,Option.map_some] at h ⊢
    · exact h
    · exact h.trans (congrArg some (by omega))

private structure Maximal (k : ℕ) (runs : List Interval) : Prop where
  tiles : Partition old k runs
  positive : ∀ p ∈ runs, 0 < p.width
  good : ∀ p ∈ runs, Good read p
  separate : runs.IsChain (fun p q => label p ≠ label q)

private theorem prepend_maximal (p : Interval) (tail : List Interval)
    (room : p.oldStart+p.width ≤ old) (positive : 0 < p.width) (pg : Good read p)
    (h : Maximal read (p.oldStart+p.width) tail) :
    Maximal read p.oldStart (prependRun p tail) := by
  cases tail with
  | nil =>
    exact ⟨⟨rfl,room,h.tiles⟩,by simpa [prependRun] using positive,by simpa [prependRun] using pg,List.isChain_singleton _⟩
  | cons q qs =>
    obtain ⟨loc,qroom,tiled⟩ := h.tiles
    have qw := h.positive q List.mem_cons_self
    have qg := h.good q List.mem_cons_self
    by_cases comp : p.oldStart+p.width=q.oldStart ∧ p.source.map (·+p.width)=q.source
    · rw [prependRun,ite_eq_left comp]
      let r := (⟨p.oldStart,p.width+q.width,p.source⟩ : Interval)
      have endEq : r.oldStart+r.width = q.oldStart+q.width := by dsimp [r]; omega
      have rg := join_good read pg qg comp.1 comp.2
      have labelEq : label r = label q := (label_eq_iff p q loc).2 comp.2
      refine ⟨⟨rfl,endEq ▸ qroom,endEq ▸ tiled⟩,?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · change 0 < p.width+q.width; omega
        · exact h.positive z (List.mem_cons_of_mem q hz)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact rg
        · exact h.good z (List.mem_cons_of_mem q hz)
      · cases qs with
        | nil => exact List.isChain_singleton _
        | cons a rest =>
          have chain := List.isChain_cons_cons.mp h.separate
          exact List.isChain_cons_cons.mpr ⟨labelEq ▸ chain.1,chain.2⟩
    · rw [prependRun,ite_eq_right comp]
      refine ⟨⟨rfl,room,h.tiles⟩,?_,?_,List.isChain_cons_cons.mpr ⟨?_,h.separate⟩⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact positive
        · exact h.positive z hz
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact pg
        · exact h.good z hz
      · exact fun eqn => comp ⟨loc.symm,(label_eq_iff p q loc).mp eqn⟩

private theorem normalize_maximal (xs : List Interval) (k : ℕ) (tiles : Partition old k xs)
    (positive : ∀ p ∈ xs, 0<p.width) (good : ∀ p ∈ xs, Good read p) :
    Maximal read k (localRuns xs) := by
  induction xs generalizing k with
  | nil => exact ⟨tiles,by simp [localRuns],by simp [localRuns],List.isChain_nil⟩
  | cons p ps ih =>
    obtain ⟨loc,room,rest⟩ := tiles
    subst k
    exact prepend_maximal read p (localRuns ps) room (positive p List.mem_cons_self) (good p List.mem_cons_self)
      (ih _ rest (fun q hq => positive q (List.mem_cons_of_mem p hq)) (fun q hq => good q (List.mem_cons_of_mem p hq)))

/-- The site-local sparse merge returns exactly the canonical ordered zero and equality intervals. -/
theorem localRuns_eq (xs : List Interval) (tiles : Partition old 0 xs)
    (positive : ∀ p ∈ xs, 0 < p.width) (good : ∀ p ∈ xs, Good read p) :
    localRuns xs = intervals read := by
  have h := normalize_maximal read xs 0 tiles positive good
  exact canonical_of_partition read _ h.tiles h.positive h.good h.separate

/-- Dropping width-zero reservations preserves the exact starting positions and coverage.
This includes a zero-size predecessor and any number of consecutive empty slots. -/
theorem Partition.filter_positive (xs : List Interval) (k : ℕ) (h : Partition old k xs) :
    Partition old k (xs.filter fun p => decide (0<p.width)) := by
  induction xs generalizing k with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨loc,room,rest⟩ := h
    by_cases pos : 0<p.width
    · simp only [List.filter_cons,decide_eq_true pos,ite_true]
      exact ⟨loc,room,ih _ rest⟩
    · have eqn : p.oldStart+p.width=k := by omega
      simp only [List.filter_cons,decide_eq_false pos,Bool.false_eq_true,ite_false]
      exact eqn ▸ ih _ rest

/-- For an unfiltered physical directory, first remove the empty slots. The positive
fragments then merge to the canonical rows even if two continuations surrounded empty slots. -/
theorem filter_localRuns_eq (xs : List Interval) (tiles : Partition old 0 xs)
    (good : ∀ p ∈ xs, Good read p) : localRuns (xs.filter (fun p => decide (0<p.width))) = intervals read :=
  localRuns_eq read _ (Partition.filter_positive _ _ tiles)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    (fun p h => good p (List.mem_filter.mp h).1)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentProjection.lean
section

/-! # Site projections of the sorted exterior sewing stream

The chronological merge never crosses an owner boundary. For a stream sorted
by site, retaining one site's merged intervals gives exactly the local merge
of its input intervals, including the case of an absent owner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

/-- The intervals belonging to one owner, in their original order. -/
def siteRuns (v : ℕ) (L : List Parsed) : List Interval :=
  L.filterMap (fun x => if x.site = v then some x.run else none)

private theorem siteRuns_cons (v : ℕ) (a : Parsed) (L : List Parsed) :
    siteRuns v (a::L) = if a.site = v then a.run :: siteRuns v L else siteRuns v L := by
  by_cases h : a.site = v <;> simp [siteRuns,h]

private theorem siteRuns_empty (v : ℕ) (L : List Parsed) (absent : ∀ a ∈ L, a.site ≠ v) :
    siteRuns v L = [] := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [siteRuns_cons,ite_eq_right (absent a List.mem_cons_self)]
    exact ih fun b hb => absent b (List.mem_cons_of_mem a hb)

private theorem prepend_sites (a : Parsed) (L : List Parsed) :
    List.Sublist ((prepend a L).map Parsed.site) (a.site :: L.map Parsed.site) := by
  cases L with
  | nil => simp [prepend]
  | cons b L =>
    by_cases h : a.compatible b
    · simp only [prepend,ite_eq_left h,List.map_cons,Parsed.join]
      exact List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))
    · simp [prepend,h]

private theorem coalesce_sites (L : List Parsed) :
    List.Sublist ((coalesce L).map Parsed.site) (L.map Parsed.site) := by
  induction L with
  | nil => exact List.Sublist.refl _
  | cons a L ih => exact (prepend_sites a (coalesce L)).trans (ih.cons_cons a.site)

private theorem project_prepend (v : ℕ) (a : Parsed) (L : List Parsed)
    (sorted : (a::L).Pairwise (fun x y => x.site ≤ y.site)) :
    siteRuns v (prepend a L) =
      if a.site = v then prependRun a.run (siteRuns v L) else siteRuns v L := by
  cases L with
  | nil =>
    by_cases ha : a.site = v <;> simp [siteRuns,prepend,prependRun,ha]
  | cons b L =>
    by_cases ha : a.site = v
    · by_cases hb : b.site = v
      · by_cases h : a.run.oldStart+a.run.width = b.run.oldStart ∧ a.run.source.map (·+a.run.width) = b.run.source
        · have hc : a.compatible b := ⟨ha.trans hb.symm,h⟩
          simp [prepend,hc,siteRuns_cons,Parsed.join,ha,hb,prependRun,h]
        · have hc : ¬ a.compatible b := fun hab => h hab.2
          simp [prepend,hc,siteRuns_cons,ha,hb,prependRun,h]
      · have ab : a.site ≠ b.site := fun eq => hb (eq.symm.trans ha)
        have hc : ¬ a.compatible b := fun h => ab h.1
        have lt : v < b.site := lt_of_le_of_ne (ha ▸ (List.pairwise_cons.mp sorted).1 b List.mem_cons_self) (Ne.symm hb)
        have absent : siteRuns v (b::L) = [] := by
          apply siteRuns_empty
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hb
          · exact (lt.trans_le ((List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 x hx)).ne'
        rw [prepend,ite_eq_right hc,siteRuns_cons,ite_eq_left ha,absent,ite_eq_left ha,prependRun]
    · by_cases hc : a.compatible b
      · have hb : b.site ≠ v := fun eq => ha (hc.1.trans eq)
        simp [prepend,hc,siteRuns_cons,Parsed.join,ha,hb]
      · simp [prepend,hc,siteRuns_cons,ha]

/-- Projecting the coalesced owner-sorted stream gives the independently
coalesced interval list of each owner. -/
theorem project_coalesce (v : ℕ) (L : List Parsed)
    (sorted : L.Pairwise (fun a b => a.site ≤ b.site)) :
    siteRuns v (coalesce L) = localRuns (siteRuns v L) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hs : (a :: coalesce L).Pairwise (fun x y => x.site ≤ y.site) := by
      apply (List.pairwise_map (R := (· ≤ ·))).mp
      exact (List.pairwise_map.mpr sorted).sublist ((coalesce_sites L).cons_cons a.site)
    change siteRuns v (prepend a (coalesce L)) = _
    rw [project_prepend v a _ hs,ih (List.pairwise_cons.mp sorted).2,siteRuns_cons]
    by_cases ha : a.site = v <;> simp [ha,localRuns]

/-- Restricting the physical sparse merge to one site returns the exact canonical
zero and equality rows for its actual partial lane map, in increasing endpoint order. -/
theorem coalesce_intervals {old next : ℕ} (v : ℕ) (L : List Parsed) (read : Fin old → Option (Fin next))
    (sorted : L.Pairwise (fun a b => a.site ≤ b.site)) (tiles : Partition old 0 (siteRuns v L))
    (positive : ∀ p ∈ siteRuns v L, 0 < p.width) (good : ∀ p ∈ siteRuns v L, Good read p) :
    siteRuns v (coalesce L) = intervals read :=
  (project_coalesce v L sorted).trans (localRuns_eq read _ tiles positive good)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentJoin.lean
section

/-! # Joining the physical retained-wire and exterior-port fragment lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open Crossing VPVNP.VerifierNetwork

variable {σ : Type} [Fintype σ] {n m w : ℕ}
variable (left : Frame σ (Pin n w)) (right : Frame σ (Pin m w))

private def selectJoined (p : Pin (n+m) w) : Pin n w ⊕ Pin m w :=
  Fin.addCases (fun i => Sum.inl (i,p.2)) (fun j => Sum.inr (j,p.2)) p.1

/-- The complete physical operand list has the wire rectangle followed by the retained
port rectangle, with a common input valuation and exactly the sum of their gate counts. -/
noncomputable def joinFrame : Frame σ (Pin (n+m) w) := (parallelFrame left right).select selectJoined

theorem joinFrame_size : (joinFrame left right).size = left.size + right.size := by simp [joinFrame]

private def row {a : ℕ} (x : Pin a w → Bool) (i : Fin a) := if active x i then some (parse x i) else none

/-- The raw parser visits both real arrays without adding or dropping any enabled rows. -/
theorem joinFrame_list (x : σ → Bool) :
    list ((joinFrame left right).eval x) = list (left.eval x) ++ list (right.eval x) := by
  let z := (joinFrame left right).eval x
  have l (i : Fin n) (c : Column w) : z (Fin.castAdd m i,c) = left.eval x (i,c) := by
    simp [z,joinFrame,selectJoined]
  have r (i : Fin m) (c : Column w) : z (Fin.natAdd n i,c) = right.eval x (i,c) := by
    simp [z,joinFrame,selectJoined]
  have leftRow (i : Fin n) : row z (Fin.castAdd m i) = row (left.eval x) i := by
    unfold row active parse
    simp only [l]
  have rightRow (i : Fin m) : row z (Fin.natAdd n i) = row (right.eval x) i := by
    unfold row active parse
    simp only [r]
  change (List.finRange (n+m)).filterMap (row z) = (List.finRange n).filterMap (row (left.eval x)) ++
    (List.finRange m).filterMap (row (right.eval x))
  have indices : List.finRange (n+m) = (List.finRange n).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd n) := by
    rw [← List.ofFn_id,List.ofFn_add,List.ofFn_eq_map,List.ofFn_eq_map]
    rfl
  rw [indices,List.filterMap_append,List.filterMap_map,List.filterMap_map]
  exact congrArg₂ (·++·) (congrArg (List.filterMap · (List.finRange n)) (funext leftRow))
    (congrArg (List.filterMap · (List.finRange m)) (funext rightRow))

/-- Filtering the common gate list to a real host commutes with the two physical passes. -/
theorem joinFrame_siteRuns (x : σ → Bool) (v : ℕ) :
    siteRuns v (list ((joinFrame left right).eval x)) =
      siteRuns v (list (left.eval x)) ++ siteRuns v (list (right.eval x)) := by
  simp only [joinFrame_list,siteRuns,List.filterMap_append]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentPairSpec.lean
section

/-! # Two-fragment boundary of the sparse coalescing circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

/-- Decode a candidate slot when it is enabled. -/
def read {w : ℕ} (x : Column w → Bool) : Option Parsed := if x (.inl false) then some (parseRow x) else none

/-- The two exclusive ends of a true descriptor fit the public address width. -/
def Parsed.Fits (w : ℕ) (a : Parsed) : Prop :=
  a.run.oldStart+a.run.width < 2^w ∧ ∀ j, a.run.source = some j → j+a.run.width < 2^w

/-- The endpoints of a joined descriptor are those of its last fragment. -/
theorem Parsed.join_fits {a b : Parsed} (same : a.compatible b) {w : ℕ} (hb : b.Fits w) : (a.join b).Fits w := by
  obtain ⟨_,old,source⟩ := same
  constructor
  · change a.run.oldStart + (a.run.width+b.run.width) < _
    rw [←Nat.add_assoc,old]
    exact hb.1
  · intro j h
    change a.run.source = some j at h
    rw [h,Option.map_some] at source
    exact (Nat.add_assoc j a.run.width b.run.width).symm ▸ hb.2 _ source.symm

/-- The pair update moves a coalesced right-hand run to its true leftmost slot. -/
def absorb (a b : Option Parsed) : Option Parsed × Option Parsed :=
  match a,b with
  | some p,some q => if p.compatible q then (some (p.join q),none) else (a,b)
  | _,_ => (a,b)

/-- Correct observable rows of one pair frame, on every physical in-bounds input. -/
def PairSpec {w : ℕ} (p : Frame (Bool × Column w) (Bool × Column w)) : Prop :=
  ∀ x, (∀ b : Bool, ∀ a ∈ read (fun j => x (b,j)), a.Fits w) →
    let l := read (fun j => x (false,j))
    let r := read (fun j => x (true,j))
    (read (fun j => p.eval x (false,j)),read (fun j => p.eval x (true,j))) = absorb l r

/-- Every maximal run produced by the sparse fold fits when its original fragments fit. -/
theorem coalesce_fits {xs : List Parsed} {w : ℕ} (h : ∀ r ∈ xs, r.Fits w) : ∀ r ∈ coalesce xs, r.Fits w := by
  induction xs with
  | nil => simp [coalesce]
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    change ∀ r ∈ prepend a (coalesce xs), r.Fits w
    generalize eqn : coalesce xs = bs at ht ⊢
    cases bs with
    | nil => simpa only [prepend,List.mem_singleton,forall_eq] using ha
    | cons b bs =>
      by_cases e : a.compatible b
      · simp only [prepend,ite_eq_left e,List.mem_cons,forall_eq_or_imp]
        exact ⟨Parsed.join_fits e (ht b (List.mem_cons_self ..)),fun r hr => ht r (List.mem_cons_of_mem _ hr)⟩
      · simpa only [prepend,ite_eq_right e,List.mem_cons,forall_eq_or_imp] using And.intro ha ht

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentCanonical.lean
section

/-! # Canonical zero source word for a clamped physical interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n w : ℕ}

private def zeroClamp (z : Pin n w) : Expr (Pin n w) :=
  match z.2 with
  | .inr (k,j) => if k = 3 then .and (.input (z.1,.inl true)) (.input (z.1,.inr (k,j))) else .input z
  | .inl _ => .input z

/-- A clamp writes a physical zero operand into its unused source position. -/
noncomputable def canonical (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  (Frame.initial id).step zeroClamp

/-- Only the existing source bits need one gate each to clear clamped words. -/
theorem canonical_size : (canonical n w).size ≤ n*(2+4*w)*3 := by
  have h (z : Pin n w) : (zeroClamp z).size ≤ 3 := by
    rcases z with ⟨i,c|⟨k,j⟩⟩
    · change 1 ≤ 3; decide
    · by_cases h : k=3 <;> simp [zeroClamp,h,StatementCircuit.Expr.size]
  simpa only [canonical,Frame.initial_size,Nat.zero_add,Pin,Column,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin] using Frame.step_size_le (Frame.initial (id : Pin n w → _)) zeroClamp 3 h

private theorem flags (x : Pin n w → Bool) (i : Fin n) (b : Bool) :
    (canonical n w).eval x (i,.inl b) = x (i,.inl b) := by
  simp [canonical,zeroClamp,StatementCircuit.Expr.eval]

private theorem values (x : Pin n w → Bool) (i : Fin n) (k : Fin 4) :
    word (fun j => (canonical n w).eval x (i,j)) k =
      if k=3 ∧ x (i,.inl true)=false then 0 else word (fun j => x (i,j)) k := by
  have zero : ∀ w, value (fun _ : Fin w => false) = 0 := by
    intro w
    induction w with
    | zero => rfl
    | succ w ih => simpa [value] using ih
  by_cases hk : k=3 <;> cases hb : x (i,.inl true) <;>
    simp [word,canonical,zeroClamp,StatementCircuit.Expr.eval,hk,hb,zero]

/-- Every nonsourced output has a literal numerical zero in its source column. -/
theorem canonical_clamp (x : Pin n w → Bool) (i : Fin n) (clamp : (canonical n w).eval x (i,.inl true)=false) :
    word (fun j => (canonical n w).eval x (i,j)) 3 = 0 := by
  rw [flags] at clamp
  simp [values,clamp]

/-- Clearing the ignored physical operand preserves the entire decoded chronology. -/
theorem canonical_list (x : Pin n w → Bool) : list ((canonical n w).eval x) = list x := by
  apply List.filterMap_congr
  intro i _
  simp only [active,parse,parseRow,flags,values]
  have h₀ : (0 : Fin 4) ≠ 3 := by decide
  have h₁ : (1 : Fin 4) ≠ 3 := by decide
  have h₂ : (2 : Fin 4) ≠ 3 := by decide
  by_cases h : x (i,.inl true) = true <;> simp [h,h₀,h₁,h₂]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentPairGate.lean
section

/-! # Gate circuit joining two exterior partial translations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord from OAI.Computability.BorderVNP.GeometryFrameEncoding

namespace PairGate

/-- Two physical fragment slots. -/
abbrev Raw (w : ℕ) := Bool × Column w

/-- The two slots together with the three sums for the old end, merged width and source end. -/
abbrev Mid (w : ℕ) := Raw w ⊕ (Fin 3 × Fin w)

variable {w : ℕ}

/-- An operand of the address adder. -/
def inputWord (b : Bool) (k : Fin 4) (j : Fin w) : Expr (Raw w) := .input (b,.inr (k,j))

/-- Offset fields advance by the left width. The width field adds the two widths. -/
def sumBit (k : Fin 3) (j : Fin w) : Expr (Raw w) :=
  addWord (inputWord false k.succ) (inputWord (decide (k = 1)) 2) j

/-- Preserve each original pin beside the sums. -/
def loadBit : Mid w → Expr (Raw w)
  | .inl p => .input p
  | .inr (k,j) => sumBit k j

/-- Stage the address sums before comparing their binary values. -/
noncomputable def loaded (w : ℕ) : Frame (Raw w) (Mid w) := (Frame.initial id).step loadBit

/-- A live or source-presence flag on the comparison bus. -/
def flag (b t : Bool) : Expr (Mid w) := .input (.inl (b,.inl t))

/-- One original binary field on the comparison bus. -/
def rawWord (b : Bool) (k : Fin 4) (j : Fin w) : Expr (Mid w) := .input (.inl (b,.inr (k,j)))

/-- An address sum on the comparison bus. -/
def sumWord (k : Fin 3) (j : Fin w) : Expr (Mid w) := .input (.inr (k,j))

/-- Both intervals are clamps, or the right translation starts where the left one ends. -/
def sameSource : Expr (Mid w) :=
  .or (.and (.not (flag false true)) (.not (flag true true)))
    (.and (flag false true) (.and (flag true true) (eqWord (sumWord 2) (rawWord true 3))))

/-- Live adjacent intervals of a single site continuing the same partial translation. -/
def merge : Expr (Mid w) :=
  .and (flag false false) (.and (flag true false)
    (.and (eqWord (rawWord false 0) (rawWord true 0))
      (.and (eqWord (sumWord 0) (rawWord true 1)) sameSource)))

/-- The merged width goes into the left slot and the absorbed right slot is disabled. -/
def outputBit : Raw w → Expr (Mid w)
  | (true,.inl false) => .and (flag true false) (.not merge)
  | (false,.inr (k,j)) =>
    if k = 2 then mux merge (sumWord 1 j) (rawWord false k j) else rawWord false k j
  | p => .input (.inl p)

end PairGate

/-- One physical two-slot coalescing circuit. -/
noncomputable def pair (w : ℕ) : Frame (Bool × Column w) (Bool × Column w) :=
  (PairGate.loaded w).step PairGate.outputBit

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeScatterReturnedPaddingFamily
import OAI.Computability.BorderVNP.DiagonalScheduledEmissionOwners
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.DiagonalCompletedColumnFiber
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalRoutedOriginalOwnerWords
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader
import OAI.Computability.BorderVNP.DiagonalAdmittedSourceCuts

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalLocalSparseReportLaunch.lean
section

/-! # The sparse and report clocks on one actual native report proposal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry FragmentRows TypedTaskBuilder CellDispatch
open Packing.BundleDirectory DiagonalTallyCellReports.ReportDirectory

variable {E I P A : Type} [Fintype P] [Fintype A] {w n : ℕ}
    {arena : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {ncells : arena.fragments.cells=f.cells}
    (e : SparseEmission arena f orig fit ncells) {r : ℕ} (u : Fin (r+1)) {frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    (rows : (i : Fin ((arena.controlRows u.val frame offsets ctl live ports).toLayout.before (readings e.output) arena.cube.cells)) →
       SparseCell arena f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (arena.controlRows u.val frame offsets ctl live ports).toLayout (readings e.output) i.val)
    (pub : Arg → Word w) (built : Memory w)
    (dir : Packing.Directory.Layout)
    (places : ℕ → Placed (Fin dir.entries)) (geom : ℕ → ℕ) (extra : ℕ → List Record)
set_option quotPrecheck false
local_atom "a" => arena.cube
local_atom "rows₀" => arena.controlRows u.val frame offsets ctl live ports
local_atom "mem" => readings e.output
local_atom "bank" => readings orig
local_atom "cells" => e.globalCells (team:=u.val) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

variable {p d R H B : ℕ}
    (D : LengthDeclaration arena.cube.n arena.cube.header.d)
    (label : Fin arena.cube.cells → Label (arena.cube.n+1) arena.cube.header.d)
    (recv : A → Fin arena.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
local_atom "owner" => scheduledCellOwner arena.cube D label assigned

variable {J : ℕ} (L : ReportLayout) (home : Fin J → Fin arena.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    (tape : ℕ → Bool) (position : ℕ → ℕ)
local_atom "baseRow" => sourceCell L home payload eb supply privateWidth digits
local_atom "sample" => fun c : Fin arena.cube.cells => (baseRow c.val).withTape tape (position c.val)

include ownerOrder in
omit [Fintype A] in
set_option maxHeartbeats 1800000 in
/-- On this particular native report proposal, the physical private-entry table
pays for the placed opaque boxes and the source report rows. The same increasing
global owner scan supplies the scanner input, for all sampled count and use
bits and the corresponding per-cell tape positions. -/
theorem SparseReportSources.localLaunch
    (src : SparseCallInput pub built) (roster : ProducedRoster arena rows₀ mem places geom extra src)
    (fp : (pub 0).val=frame) (image : readings built=(rows₀).toLayout.published mem)
    (ownedRows : src.owned=fun j => cells (globalCell (rows₀).toLayout mem j))
    (typed : src.tasks=fun j => (SparseExterior.supplementalRow rows₀ mem src.layout cells places geom extra j).typed)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin arena.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port f.host bank)
    (pp lp : ℕ → ℕ × ℕ)
    (physicalRows : (List.range f.count).map (f.row bank)=dir.directory pp lp)
    (located : RowLocations (dir.directory pp lp) (Fin.val : Fin arena.cube.cells → ℕ) recv incoming)
    (boxRows : dir.OriginalBoxRows pp (fun c : Fin arena.cube.cells => places c.val))
    (bundleEntry : Fin J ↪ Fin dir.entries) (sentTo : ∀ j, (pp (bundleEntry j).val).1=(home j).val)
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ arena.cube.header.blocks*(arena.cube.h*arena.cube.b))
    (template : LiveWords.Template E I (Fin dir.entries) ns (arena.cube.cells+1))
    (site : Fin ns → Fin (arena.cube.cells+1)) (arg : E → ℕ) (emit : Fin ns → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (template.directory site arg emit))
    (pubRoom : (arena.cube.cells+1)+template.atoms.length+(arena.cube.cells+1) ≤ 2^p)
    (descRoom : (arena.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(arena.cube.cells+1) ≤ 2^d)
    (cursor : Fin arena.cube.cells → LocalReportCursor)
    (base : Fin arena.cube.cells → ℕ) (source : Fin arena.cube.cells → ℕ → ℕ)
    (rowTail : ∀ j, (rows j).tail.length=(baseRow (rows j).number.val).tailWidth)
    (counts : ∀ c : Fin arena.cube.cells, (places c.val).reports.length=L.gadgets)
    (fieldDigits : ∀ c : Fin arena.cube.cells, ∀ g ∈ (places c.val).reports, g.length=L.countWidth)
    (body : ∀ c < (rows₀).cells, (rows₀).owner mem c=(rows₀).team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ dir.description)
    (owners : ∀ c : Fin arena.cube.cells, (rows₀).owner mem c.val=owner c)
    (bind : ∀ c, owner c=u.val → extra c.val=bindingRows (((sample) c).bundles) (cursor c))
    (bundles : ∀ c, owner c=u.val → bundleInputs w L dir.description (((sample) c).bundles) (cursor c) (base c) (source c))
    (marked : ((c : {c : Fin arena.cube.cells // owner c=u.val}) × UsePositions (((sample) c.val).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B)
    {buf : Memory w} {q : ReportCursor}
    (seed : PreparedReportInput pub buf
      (sourceCells L home payload u.val ((rows₀).owner mem) eb supply privateWidth digits) q dir.description) :
    ∃ S : SparseReportSources (Fin dir.entries) E I P a D label recv incoming assigned u.val dir.description p d R H B src f bank rows₀ mem,
      S.LocalReadback (team:=u) geom places extra cells (sample)
        (sourceCells L home payload u.val ((rows₀).owner mem) eb supply privateWidth digits)
        (((List.range arena.cube.cells).filter (fun c => decide ((rows₀).owner mem c=u.val))).map
          (fun c => (baseRow c).withTape tape (position c))) ∧
      PreparedReportInput pub buf (S.reportRows (team:=u)) q dir.description := by
  let hidden := dir.privateBitDelivery pp lp _ boxRows.entry Fin.valEmbedding recv incoming located boxRows.received literal descriptionFits
  have groupCount (c : Fin arena.cube.cells) : (((sample) c).bundles).length=(sourceRows home c.val).length := by
    simp only [ReportCell.withTape,tapeBundles_length,sourceCell,List.length_map]
  let reports := dir.reportBitDelivery pp lp home _ groupCount bundleEntry sentTo recv incoming located literal descriptionFits
  have tails (j) : (rows j).tail.length=(((sample) (rows j).number).tailWidth) :=
    (rowTail j).trans (ReportCell.withTape_tailWidth ..).symm
  let S := SparseReportSources.ofEmitted e rows ownerOrder pub built places geom extra D label recv incoming assigned
    src roster fp image ownedRows typed N host edge port ord cables (physicalRows ▸ located) pairBound template site arg emit
    shape pubRoom descRoom L (sample) cursor base source tails counts fieldDigits hidden reports body owners bind bundles marked
  let atCell := fun c => (baseRow c).withTape tape (position c)
  have scanned := S.reportRows_scan (team:=u) atCell ((rows₀).owner mem) owners (fun _ _ => rfl)
  have shape : eraseReportBits (sourceCells L home payload u.val ((rows₀).owner mem) eb supply privateWidth digits) =
      eraseReportBits (S.reportRows (team:=u)) := by
    rw [scanned]
    exact (eraseReportBits_localTapes _ baseRow (fun _ => tape) position).symm
  refine ⟨S,⟨rfl,rfl,rfl,rfl,rfl,heq_of_eq rfl,heq_of_eq scanned,heq_of_eq shape⟩,?_⟩
  exact S.preparedAtLocalTapes (team:=u) baseRow ((rows₀).owner mem) owners seed (fun _ => tape) position (fun _ _ => rfl)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPreparedBundleRows.lean
section

/-! # The bundle inputs of each actual row of a prepared native report scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA VPVNP.BurstRAM
open private originalInputs from OAI.Computability.BorderVNP.DiagonalScheduledEmissionOwners

variable {l : ReportLayout} {w description : ℕ}

/-- The report cursor advances through exactly the earlier rows of this local scan. -/
def previousReportCursor (cs : List (ReportCell l)) (q : ReportCursor) (i : ℕ) : ReportCursor :=
  (cs.take i).foldl (fun previous cell => cell.after previous) q

/-- The numeric memory immediately before a row is the ordered image of the
preceding compiled cell writes. -/
def previousReportMemory (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  cellImages (cs.take i) q m

private theorem cellInput_get (cs : List (ReportCell l)) (q : ReportCursor) (base : ℕ) (m : ℕ → ℕ)
    (inputs : cellInputs w description cs q base m) (i : Fin cs.length) :
    (cs.get i).Input (previousReportCursor cs q i.val) w (base+6*i.val) description (previousReportMemory cs q m i.val) := by
  induction cs generalizing q base m with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,previousReportCursor,previousReportMemory,List.take_zero,
        List.foldl_nil,cellImages,List.get_cons_zero] using inputs.1
    · have after := ih (c.after q) (base+6) (c.image q m) inputs.2 j
      simpa only [Fin.val_succ,previousReportCursor,previousReportMemory,List.take_succ_cons,List.foldl_cons,cellImages,
        List.get_cons_succ',Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm 6 (6*j.val)] using after

/-- Extract the actual native private-bundle scanner inputs at any compact
row, with the same count image and six-word bundle pointer as the compiler. -/
theorem PreparedReportInput.bundleAt {pub : Arg → Word w} {mem : Memory w} {cs : List (ReportCell l)} {q : ReportCursor}
    (seed : PreparedReportInput pub mem cs q description) (i : Fin cs.length) :
    let c := cs.get i
    let prev := previousReportCursor cs q i.val
    bundleInputs w l description c.bundles (c.localStart prev) (l.bundleTable+6*c.first)
      ((c.countFrame prev).image .count (previousReportMemory cs q (readings mem) i.val)) :=
  (cellInput_get cs q l.headers (readings mem) (originalInputs seed) i).1.bundles

open RoutingISA.TypedTaskBuilder

/-- The source reports visited by the actual local owner scan, indexed using
the global cell determined by the running count. -/
noncomputable def visitedReportRows (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l) :=
  List.ofFn fun i : Fin (rows.before raw rows.cells) => atCell (globalCell rows.toLayout raw i.val)

/-- This compact list is exactly the increasing restriction of all global
cells to the processor's local owner word. -/
theorem visitedReportRows_scan (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l) :
    visitedReportRows rows raw atCell =
      ((List.range rows.cells).filter fun c => decide (rows.owner raw c=rows.team)).map atCell := by
  rw [←globalCell_prefix rows.toLayout raw rows.cells le_rfl]
  simp only [visitedReportRows,List.map_ofFn,Function.comp_def]

/-- Each physically owned global cell occurs at the index given by the owner
prefix counter, even when a different team proposed different owners. -/
theorem visitedReportRows_owned (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (c : ℕ) (realCell : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    let cs := visitedReportRows rows raw atCell
    ∃ j : Fin cs.length, j.val=rows.before raw c ∧ cs.get j=atCell c := by
  have member : c ∈ ((List.range rows.cells).filter fun x => decide (rows.owner raw x=rows.team)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr realCell,by simp only [owned,decide_true]⟩
  rw [←globalCell_prefix rows.toLayout raw rows.cells le_rfl,List.mem_ofFn] at member
  obtain ⟨i,address⟩ := member
  have previous := (global_spec rows.toLayout raw i.isLt).2.2
  change globalCell rows.toLayout raw i.val=c at address
  rw [address] at previous
  let cs := visitedReportRows rows raw atCell
  let j : Fin cs.length := ⟨i.val,by simpa only [cs,visitedReportRows,List.length_ofFn] using i.isLt⟩
  have selected : cs.get j = atCell c := by
    simpa only [cs,j,visitedReportRows,List.get_eq_getElem,List.getElem_ofFn] using congrArg atCell address
  exact ⟨j,previous.symm,selected⟩

/-- A prepared scanner yields the compiler's actual bundle inputs at the
local prefix length of each owned global ordinal. -/
theorem PreparedReportInput.ownedBundleAt {pub : Arg → Word w} {mem : Memory w} {q : ReportCursor}
    (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (seed : PreparedReportInput pub mem (visitedReportRows rows raw atCell) q description)
    (c : ℕ) (realCell : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    let cs := visitedReportRows rows raw atCell
    let previous := previousReportCursor cs q (rows.before raw c)
    let r := atCell c
    bundleInputs w l description r.bundles (r.localStart previous) (l.bundleTable+6*r.first)
      ((r.countFrame previous).image .count (previousReportMemory cs q (readings mem) (rows.before raw c))) := by
  let cs := visitedReportRows rows raw atCell
  obtain ⟨j,previous,selected⟩ := visitedReportRows_owned rows raw atCell c realCell owned
  have native := seed.bundleAt j
  change bundleInputs w l description (cs.get j).bundles ((cs.get j).localStart (previousReportCursor cs q j.val))
    (l.bundleTable+6*(cs.get j).first) (((cs.get j).countFrame (previousReportCursor cs q j.val)).image .count
      (previousReportMemory cs q (readings mem) j.val)) at native
  rw [selected,previous] at native
  exact native

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPhysicalSparseReportRead.lean
section

/-! # Identifying the signed report recovered by the native sparse packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation CellSparse CellSparse.Packet
open private record_append from OAI.Computability.BorderVNP.CellGeneratorDepth

/-- Decode an arbitrary actual sparse-report return at its native ordinal.
Both the counters and the raw digits refer to this very returning state. -/
theorem returned_report_binding {w description : ℕ} {l : ReportLayout}
    {cs : List (ReportCell l)} {q : ReportCursor} {pub : Arg → Word w} {m : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    {mac : TeamOpcode.Macros w 8} {s : Bank w} (r : Returns prepareCellReports pub mac s m) :
    let rows := ((assignedReportReturnEquiv seed mac s).symm r).val
    ∀ i : Fin rows.length, rows[i.val].BindingReadback
      ((rows.take i.val).foldl (fun a c => c.after a) q) (readings r.val.2.2) := by
  intro rows i
  have actual := assignedReportReturn_bindingReadback alloc seed mac s ((assignedReportReturnEquiv seed mac s).symm r) i
  rwa [Equiv.apply_symm_apply] at actual

/-- On a shared returned report RAM, the sparse cell's entire physical
suffix is the sampled count and use string, including unused zero digits. -/
theorem ReportCell.BindingReadback.sparseTail {w : ℕ} {mem : Memory w} {l : ReportLayout}
    {report : ReportCell l} {cursor : ReportCursor}
    (readback : report.BindingReadback cursor (readings mem))
    {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {data : ℕ → ℕ → Bool} {i : ℕ}
    (c : FragmentRows.SparseCell a f mem data i) (global : c.number.val=report.number)
    (tailBase : a.before.tailWidths=l.tailWidths)
    (bank : readings mem (f.host.cells+2*c.number.val+1)=report.external)
    (supply : readings mem (f.supplied+c.number.val)=report.supplied) : c.tail=report.bits := by
  have len := c.tailLength
  rw [tailBase,global,readback.width] at len
  have same : c.tail.length=report.bits.length := len.symm.trans report.bits_length.symm
  apply List.ext_getElem same
  intro j hj hj'
  have observed := readback.bits ⟨j,by simpa using hj'⟩
  have physical := c.reports j hj
  rw [bank,supply] at physical
  rw [List.getElem_map] at observed
  have flags : c.tail[j].toNat=report.bits[j].toNat := physical.symm.trans observed
  cases h : c.tail[j] <;> cases h' : report.bits[j] <;> simp_all

/-- Recover the binding rows from the native supplement source and its two
published counters. The decoder uses only the builder's input memory. -/
def readBindingRows (mem : ℕ → ℕ) (supp ctr : ℕ) : List Record :=
  let fields := List.ofFn (fun j : Fin (mem (ctr+1)) => mem (supp+j.val))
  ((list readRecord (mem ctr :: fields)).map Prod.fst).getD []

/-- Read the actual source record sequence before the task builder splices
it onto a private directory. No prior decoded record sequence is required. -/
theorem ReportCell.SupplementStored.readBindingRows {l : ReportLayout} {c : ReportCell l}
    {q : ReportCursor} {mem : ℕ → ℕ} (stored : c.SupplementStored q mem) :
    readBindingRows mem (l.supplement+c.number*l.supplementStride) (l.counters+2*c.number) =
      bindingRows c.bundles (c.localStart q) := by
  let rs := bindingRows c.bundles (c.localStart q)
  obtain ⟨resident,recordCount,wordCount⟩ := stored
  have fields : List.ofFn (fun j : Fin (mem (l.counters+2*c.number+1)) =>
      mem (l.supplement+c.number*l.supplementStride+j.val)) = rs.flatMap record := by
    apply List.ext_getElem (by simpa only [List.length_ofFn] using wordCount)
    intro j hj hr
    rw [List.getElem_ofFn]
    exact resident ⟨j,hr⟩
  have parsed : list readRecord (rs.length :: rs.flatMap record) = some (rs,[]) := by
    simpa only [fieldList,List.append_nil] using list_append record readRecord record_append rs []
  change DiagonalTallyCellReports.readBindingRows _ _ _=rs
  unfold DiagonalTallyCellReports.readBindingRows
  rw [fields,recordCount]
  change ((list readRecord (rs.length :: rs.flatMap record)).map Prod.fst).getD [] = rs
  rw [parsed]
  rfl

/-- Uniqueness of the variable-length record sequence in the real typed
packet. Actual record and word counts are separate native address fields. -/
private theorem records_eq {xs ys : List Record} (count : xs.length=ys.length)
    (body : xs.flatMap record=ys.flatMap record) : xs=ys := by
  let d (rows : List Record) : Directory := ⟨[],rows,[]⟩
  have equal : words (d xs) 0=words (d ys) 0 := by simp [words,d,fieldList,count,body]
  have decoded := congrArg parse equal
  rw [parse_words,parse_words] at decoded
  exact congrArg (fun p : ℕ × Directory => p.2.records) (Option.some.inj decoded)

/-- The supplement retained through the true argument-building prefix
contains exactly the ordered bindings written by the chosen report. -/
theorem ReportCell.SupplementStored.mergeRows {w table controls i : ℕ} {Slot : Type}
    {o : CellPacket.Supplement.Batch.Owned Slot} {m : Memory w}
    {l : ReportLayout} {c : ReportCell l} {q : ReportCursor}
    (saved : c.SupplementStored q (readings m))
    (merge : Evaluator.ScheduleClock.MergeFields o table controls i m)
    (counter : o.layout.counters=l.counters+2*c.number)
    (source : o.layout.supplement=l.supplement+c.number*l.supplementStride) :
    o.extra=bindingRows c.bundles (c.localStart q) := by
  obtain ⟨bits,rc,wc⟩ := saved
  have count := merge.privateCount
  have len := merge.privateWords
  rw [counter,rc] at count
  rw [counter,wc] at len
  apply records_eq count.symm
  apply List.ext_getElem len.symm
  intro j hj hj'
  have first := merge.original.supp ⟨j,hj⟩
  rw [source] at first
  exact first.symm.trans (bits ⟨j,hj'⟩)

end DiagonalTallyCellReports

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.SparseExterior RoutingISA.CompactMachine Cube.Physical CellSparse
open DiagonalTallyCellReports
open scoped Classical

variable {D R r literalWidth link V g m n entries desc w : ℕ}
variable (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
variable (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
variable (head base : ℕ) (old returned : Memory w)
local_atom "f" => FragmentRows.Layout.fromFrame head (readings returned)
variable (fits : (FragmentRows.Layout.fromFrame head (readings returned)).Fits w (readings returned))
variable (cells : arena.fragments.cells=(FragmentRows.Layout.fromFrame head (readings returned)).cells)
variable (rows : CableRows N cell edgeID portID (FragmentRows.Layout.fromFrame head (readings returned)).host (readings returned))
variable (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
variable (place : LivePlacement N cell edgeID portID lp)
local_atom "supplied" => (fun c : ℕ => (readings returned) (FragmentRows.Layout.supplied f+c))
variable (counts : ∀ c, (readings returned) ((FragmentRows.Layout.fromFrame head (readings returned)).supplied+c.val)=suppliedSize N cell c)
variable (privateAfter : ∀ j : Fin entries, (readings returned) ((FragmentRows.Layout.fromFrame head (readings returned)).supplied+(pp j.val).1) ≤ (pp j.val).2)
variable (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
local_atom "bank" => fillFree hg room input (fun _ => false)
local_atom "data" => endData N cell edgeID portID bank ends
local_atom "dir" => freeDirectory R r literalWidth link V g entries desc
local_atom "published" => readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))

include rows place counts privateAfter in
/-- The compact source attached to an actual native cell restores its routed
bank followed by exactly the bits selected by the physical report scan. -/
theorem owned_report_values {ordinal : ℕ} (c : FragmentRows.SparseCell arena f returned data ordinal)
    {l : ReportLayout} (report : ReportCell l) (cursor : ReportCursor)
    (readback : report.BindingReadback cursor (readings returned))
    (global : c.number.val=report.number) (tailBase : arena.before.tailWidths=l.tailWidths)
    (external : (readings returned) ((f).host.cells+2*c.number.val+1)=report.external)
    (width : (readings returned) ((f).supplied+c.number.val)=report.supplied)
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : (readings returned) (head+8)=published (head+8)) (num : (readings returned) (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → (readings returned) addr=published addr) :
    (c.owned (fit:=fits) (cells:=cells)).field.values =
      List.ofFn (Placement.endSupply N cell c.number edgeID portID bank ends) ++ report.bits := by
  have actual := emitted_owned_values (entries:=entries) (desc:=desc) arena N cell edgeID portID head base old (readings returned)
    fits cells rows hg room pp lp place counts privateAfter input ends c.number
    ((readings returned) ((f).host.cells+2*c.number.val+1)) c.tail original apart rowRoom words ptr num kept c.ordered
  exact actual.trans (congrArg (List.append _) (readback.sparseTail c global tailBase external width))

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalVisitedReportWidths.lean
section

/-! # Recovering each returned sparse tail width on the local report owner scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TypedTaskBuilder DiagonalTallyAllocation

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- The real signed report return published the unfilled row's tail width at
its original global number for every choice of its count and use bits. -/
theorem returned_report_width (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (ret : Returns prepareCellReports pub mac s m) (i : Fin cs.length) :
    readings ret.val.2.2 (l.tailWidths+cs[i].number)=cs[i].tailWidth := by
  let chosen := (assignedReportReturnEquiv seed mac s).symm ret
  let j : Fin chosen.val.length := ⟨i.val,i.isLt.trans_eq chosen.length.symm⟩
  have actual := returned_report_binding alloc seed ret j
  have same := chosen.row_eq i
  have ordinal := congrArg ReportCell.number same
  have number : chosen.val[j].number=cs[i].number := ordinal
  have width : chosen.val[j].tailWidth=cs[i].tailWidth :=
    (congrArg ReportCell.tailWidth same).trans (ReportCell.withTape_tailWidth ..)
  exact (congrArg (fun k => readings ret.val.2.2 (l.tailWidths+k)) number.symm).trans (actual.width.trans width)

/-- The word indexed by an owned global number on the actual report return
holds the width of the selected source row. -/
theorem returned_owned_width (layout : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (numbers : ∀ c, (atCell c).number=c) (csEq : cs=visitedReportRows layout raw atCell)
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (ret : Returns prepareCellReports pub mac s m) (c : ℕ) (realCell : c<layout.cells)
    (owned : layout.owner raw c=layout.team) :
    readings ret.val.2.2 (l.tailWidths+c)=(atCell c).tailWidth := by
  subst cs
  obtain ⟨i,_,selected⟩ := visitedReportRows_owned layout raw atCell c realCell owned
  have width := returned_report_width alloc seed ret i
  change readings ret.val.2.2 (l.tailWidths+((visitedReportRows layout raw atCell).get i).number)=
    ((visitedReportRows layout raw atCell).get i).tailWidth at width
  rwa [selected,numbers] at width

/-- The actual native report return determines its chronological count and use
stream, padded with false only beyond the last requested digit. -/
noncomputable def PreparedReportInput.returnedTape (seed : PreparedReportInput pub m cs q description)
    (ret : Returns prepareCellReports pub mac s m) (k : ℕ) : Bool :=
  let chosen := (assignedReportReturnEquiv seed mac s).symm ret
  let tape := (reportAssignmentEquiv cs).symm chosen
  if h : k < (reportBits cs).length then tape ⟨k,h⟩ else false

/-- Offset of the first chosen bit of the indicated global cell on this
one native team, following every preceding local row in chronological order. -/
def returnedTapePosition (layout : CellControlRows.Layout) (raw : ℕ → ℕ) (source : List (ReportCell l)) (c : ℕ) : ℕ :=
  ((source.take (layout.before raw c)).map ReportCell.tailWidth).sum

/-- Stable compact enumeration of the proposed global source cells reconstructs
the exact returned assignment, including all digits of rejected private reports. -/
theorem PreparedReportInput.returnedVisitedRows (layout : CellControlRows.Layout) (raw : ℕ → ℕ)
    (atCell : ℕ → ReportCell l) (order : cs=visitedReportRows layout raw atCell)
    (seed : PreparedReportInput pub m cs q description) (ret : Returns prepareCellReports pub mac s m) :
    visitedReportRows layout raw (fun c => (atCell c).withTape (seed.returnedTape ret)
      (returnedTapePosition layout raw cs c)) = ((assignedReportReturnEquiv seed mac s).symm ret).val := by
  let chosen := (assignedReportReturnEquiv seed mac s).symm ret
  have length : cs.length = layout.before raw layout.cells := by
    rw [order,visitedReportRows,List.length_ofFn]
  apply List.ext_getElem
  · simpa only [visitedReportRows,List.length_ofFn] using length.symm.trans chosen.length.symm
  · intro i hi hi'
    have inRange : i<cs.length := hi'.trans_eq chosen.length
    let j : Fin cs.length := ⟨i,inRange⟩
    have native := chosen.row_eq j
    change chosen.val[i]=cs[i].withTape (seed.returnedTape ret) ((cs.take i).map ReportCell.tailWidth).sum at native
    have range : i<layout.before raw layout.cells := j.isLt.trans_eq length
    have cell : cs[i]=atCell (globalCell layout.toLayout raw i) := by
      calc
        cs[i] = (visitedReportRows layout raw atCell)[i]'(order ▸ inRange) := getElem_congr_coll order
        _ = _ := by simp only [visitedReportRows,List.getElem_ofFn]
    have pos := (global_spec layout.toLayout raw range).2.2
    simp only [visitedReportRows,List.getElem_ofFn]
    rw [native,cell]
    exact congrArg ((atCell _).withTape _) (congrArg (fun k => ((cs.take k).map ReportCell.tailWidth).sum) pos)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedSparseReportClock.lean
section

/-! # Transport the actually returned report source to the native post-scan roster -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory TypedTaskBuilder

variable {Site E I P A : Type} [Fintype P] {w : ℕ} {a : CubeArena.Layout}
    {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {assigned : ℕ → ℕ}
    {r description p d R H B : ℕ} {team : Fin (r+1)} {pub : Arg → Word w} {m : Memory w}
    {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ} {l : CellControlRows.Layout} {mem : ℕ → ℕ}

variable {inputs : A → ℕ}
    (S : SparseReportSources Site E I P a D label recv inputs assigned team.val description p d R H B src f bank l mem)

local_atom "owner" => scheduledCellOwner a D label assigned

/-- Recover an original native roster on the very same fields used in the
report charge, and identify its compact array with the private report return. -/
theorem SparseReportSources.LocalReadback.returnedRoster {arena : SignedTaskArena.Layout}
    (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (submitted : ℕ → SparseExterior.Owned) {L : ReportLayout} (atCell : ℕ → ReportCell L)
    {cs : List (ReportCell L)} {q : ReportCursor} {buf : Memory w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
    (rawSeed : PreparedReportInput pub buf cs q description) (ret : Returns prepareCellReports pub mac reg buf)
    (ordered : cs=visitedReportRows l mem atCell)
    (roster : ProducedRoster arena l mem p geom extra src)
    (seed : PreparedReportInput pub buf (S.reportRows (team:=team)) q description) :
    let selected := fun c : ℕ => (atCell c).withTape (rawSeed.returnedTape ret) (returnedTapePosition l mem cs c)
    S.LocalReadback (team:=team) geom p extra submitted (fun c => selected c.val) cs
        (((List.range l.cells).filter (fun c => decide (l.owner mem c=l.team))).map selected) →
      ProducedRoster arena l mem S.places S.geometry S.extra src ∧
      PreparedReportInput pub buf (S.reportRows (team:=team)) q description ∧
      S.LocalReadback (team:=team) geom p extra submitted (fun c => selected c.val) cs
        ((assignedReportReturnEquiv rawSeed mac reg).symm ret).val := by
  intro selected source
  have actual := (visitedReportRows_scan l mem selected).symm.trans (rawSeed.returnedVisitedRows l mem atCell ordered ret)
  refine ⟨?_,seed,?_⟩
  · rw [source.placedEq,source.geometryEq,source.extraEq]
    exact roster
  · rw [←actual]
    exact source

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedSparseCell.lean
section

/-! # Sparse cell launch from the actual returned weighted-use report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation
open scoped Classical

private theorem six_at {l : ReportLayout} (m : ℕ → ℕ) (cs : List (ReportCell l)) (base : ℕ)
    (input : CellPacket.WordsAt m base (cs.flatMap ReportCell.headerWords)) (i : Fin cs.length) :
    CellPacket.WordsAt m (base+6*i.val) cs[i.val].headerWords := by
  induction cs generalizing base with
  | nil => exact i.elim0
  | cons c tail ih =>
    change CellPacket.WordsAt m base (c.headerWords++tail.flatMap ReportCell.headerWords) at input
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using input.left
    · have rest := ih (base+c.headerWords.length) input.right j
      have len : c.headerWords.length=6 := rfl
      simpa only [List.getElem_cons_succ,Fin.val_succ,len,Nat.mul_succ,Nat.add_assoc,
        Nat.add_left_comm,Nat.add_comm] using rest

/-- A genuine report return preserves the initial six-word header of every
owned cell, in its original team-local ordinal. -/
theorem returned_report_header {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)}
    {q : ReportCursor} {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (input : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length) :
    let rows := (assignedReportReturnEquiv seed mac s).symm r
    CellPacket.WordsAt (readings r.val.2.2) (pre.six+6*i.val)
      (rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)).headerWords := by
  intro rows
  let e := assignedReportReturnEquiv seed mac s
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have alloc' : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  rw [same] at alloc'
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [show assignedReportReturnEquiv seed mac s rows=r from e.apply_symm_apply r,prepareWrites_image] at image
  have head := six_at (readings m) cs l.headers input i
  rw [alloc.headers] at head
  have saved := congrArg ReportCell.headerWords (rows.row_eq i)
  rw [ReportCell.withTape_headerWords] at saved
  rw [saved]
  intro j
  have hj : j.val<6 := j.isLt
  have hi := i.isLt.trans_le alloc.owned_le
  have band : pre.merged≤pre.six ∧ pre.six+6*pre.bound.cells≤pre.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]
    omega
  have last : post.start≤post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have frame : l.frame+35<pre.six := by
    have := alloc.frameBefore
    have := alloc.bankBefore
    simp only [BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,BeforeTasks.counters,
      BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  rw [image]
  refine (writes_outside _ _ _ ?_).trans (head j)
  intro z hz
  rw [prepareWrites,List.mem_append] at hz
  rcases hz with yes|yes
  · rcases alloc'.outsideMiddle z yes with lo|upper
    · exact Or.inr (lo.trans (by omega))
    · exact Or.inl (by have := alloc.preBefore; omega)
  · obtain rfl := List.mem_singleton.mp yes
    exact Or.inr (by change l.frame+35+1 ≤ pre.six+6*i.val+j.val; omega)

/-- Construct the original compact sparse row on the scanner's own returned
memory, at its actual global ordinal. Its suffix is chosen by the native
execution. The initial record header supplies both six-word fields. -/
noncomputable def sparseCellOfReportReturn {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)}
    {q : ReportCursor} {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (a : SignedTaskArena.Layout) (banks : CellBanks.Layout) (f : FragmentRows.Layout) (data : ℕ → ℕ → Bool)
    (alloc : ReportAllocation a.before a.after banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (input : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length) (c : Fin a.fragments.cells) :
    let mem := r.val.2.2
    let rows := (assignedReportReturnEquiv seed mac s).symm r
    let row := rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)
    c.val=row.number →
    readings mem (f.host.cells+2*c.val+1)=row.external →
    readings mem (f.supplied+c.val)=row.supplied →
    banks.bankStart=a.cube.cellBank → banks.stride=a.cube.cellStride →
    SparseExterior.Ordered row.supplied 0 (Diagonal.ExternalSew.Fragments.spans (f.stream (readings mem)) data c.val) →
    (∀ span ∈ Diagonal.ExternalSew.Fragments.spans (f.stream (readings mem)) data c.val, span.Reads mem) →
    (SparseExterior.encode row.supplied row.bits 0
      (Diagonal.ExternalSew.Fragments.spans (f.stream (readings mem)) data c.val)).length≤a.fragments.stride →
    FragmentRows.SparseCell a f mem data i.val := by
  intro mem rows row num addr width start stride ordered sources extent
  let e := assignedReportReturnEquiv seed mac s
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have alloc' : ReportAllocation a.before a.after banks l (cellsOfTape cs tape) q := alloc.tape _ _
  rw [same] at alloc'
  have recv := alloc'.receiving row (List.getElem_mem _)
  have read := returned_report_binding alloc seed r ⟨i.val,i.isLt.trans_eq rows.length.symm⟩
  have six := returned_report_header alloc seed input r i
  refine ⟨c,row.bits,?_,?_,?_,?_,?_,width ▸ ordered,sources,?_,width ▸ extent⟩
  · rw [addr,recv.1,CellBanks.Layout.bank,start,stride,num]
  · rw [width,ReportCell.bits_length,←stride]
    exact recv.2
  · simpa only [Nat.add_zero,ReportCell.headerWords,List.getElem_cons_zero,num] using six ⟨0,(by decide : 0<6)⟩
  · rw [width]
    exact six ⟨2,(by decide : 2<6)⟩
  · rw [←alloc.widths,num,ReportCell.bits_length]
    exact read.width
  · intro j hj
    rw [addr,width]
    change readings mem (row.external+row.supplied+j)=row.bits[j].toNat
    have bits : CellPacket.WordsAt (readings mem) (row.external+row.supplied) (row.bits.map Bool.toNat) := read.bits
    simpa only [List.getElem_map] using bits ⟨j,by simpa using hj⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReportSupplyPreserved.lean
section

/-! # The true input prefix of a receiving cell survives every report store -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation

variable {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

private theorem ReportAllocation.unique_number (alloc : ReportAllocation pre post banks l cs q)
    {c v : ReportCell l} (hc : c∈cs) (hv : v∈cs) (number : c.number=v.number) : c=v := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hv
  obtain ⟨rows,names⟩ := alloc.owned
  have agree : rows i=rows j := Fin.ext ((names i).symm.trans (number.trans (names j)))
  exact congrArg cs.get (rows.injective agree)

private theorem ReportAllocation.before_tail (alloc : ReportAllocation pre post banks l cs q)
    {c v : ReportCell l} (hc : c∈cs) (hv : v∈cs) (j : Fin c.supplied) (s : ReportWrite)
    (writer : s.within (v.external+v.supplied) (v.external+v.supplied+v.tailWidth)) :
    c.external+j.val<s.address ∨ s.address+s.data.length≤c.external+j.val := by
  have jSmall := j.isLt
  obtain ⟨lo,hi⟩ := writer
  rcases lt_trichotomy c.number v.number with earlier|same|later
  · obtain ⟨start,size⟩ := alloc.receiving c hc
    obtain ⟨next,_⟩ := alloc.receiving v hv
    have endLe := Nat.mul_le_mul_right banks.stride earlier
    rw [Nat.succ_mul] at endLe
    simp only [CellBanks.Layout.bank] at start next
    omega
  · obtain rfl := alloc.unique_number hc hv same
    omega
  · obtain ⟨start,size⟩ := alloc.receiving v hv
    obtain ⟨next,_⟩ := alloc.receiving c hc
    have endLe := Nat.mul_le_mul_right banks.stride later
    rw [Nat.succ_mul] at endLe
    simp only [CellBanks.Layout.bank] at start next
    omega

/-- Every counted or weighted use entry is appended after the supplied
bits of its own bank. No other owned cell can overwrite this input range. -/
theorem ReportAllocation.suppliedPrefix (alloc : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (owned : c∈cs) (j : Fin c.supplied) :
    ∀ s∈prepareWrites cs q, c.external+j.val<s.address ∨ s.address+s.data.length≤c.external+j.val := by
  have ready := (alloc.banksOrdered c owned).1
  rw [alloc.widths] at ready
  change c.external+c.supplied+c.tailWidth ≤ pre.start at ready
  have index := j.isLt
  have bank := (alloc.receiving c owned).1
  have frame := alloc.frameBefore
  have mid : pre.start≤pre.limit := by rw [pre.footprint]; omega
  have packed : post.start≤post.packed ∧ post.packed≤post.refs ∧ post.refs≤post.descriptors := by
    simp only [AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,
      AfterTasks.lookupRows]
    omega
  intro z hz
  rw [prepareWrites,List.mem_append] at hz
  rcases hz with body|last
  · rcases cellWrites_range cs q z body with stream|⟨v,hv,cell⟩
    · simp only [cursorRange,ReportWrite.within,alloc.initial] at stream
      left
      have := alloc.preBefore
      omega
    · simp only [cellRange] at cell
      rcases cell with supp|counters|width|tail
      · left
        have low := supp.1
        rw [alloc.supplement] at low
        simp only [BeforeTasks.supplement,BeforeTasks.tailWidths] at low
        omega
      · left
        have low := counters.1
        rw [alloc.counters] at low
        simp only [BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths] at low
        omega
      · left
        have low := width.1
        rw [alloc.widths] at low
        change pre.start+v.number≤z.address at low
        omega
      · exact alloc.before_tail owned hv j z tail
  · obtain rfl := List.mem_singleton.mp last
    right
    change l.frame+35+1≤c.external+j.val
    simp only [CellBanks.Layout.bank] at bank
    omega

/-- On any returning report path, all originally supplied values in an
owned cell are exactly the words in memory before sampling its report. -/
theorem returned_report_supply {w description : ℕ} {pub : Arg → Word w} {m : Memory w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m)
    (i : Fin cs.length) (j : Fin cs[i.val].supplied) :
    readings r.val.2.2 (cs[i.val].external+j.val)=readings m (cs[i.val].external+j.val) := by
  let e := assignedReportReturnEquiv seed mac s
  let rows := e.symm r
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have newAlloc : ReportAllocation pre post banks l rows.val q := same ▸ alloc.tape _ _
  let i' : Fin rows.val.length := Fin.cast rows.length.symm i
  let row := rows.val[i'.val]
  have addr := congrArg ReportCell.external (rows.row_eq i)
  change row.external=cs[i.val].external at addr
  have size := congrArg ReportCell.supplied (rows.row_eq i)
  change row.supplied=cs[i.val].supplied at size
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [show assignedReportReturnEquiv seed mac s rows=r from e.apply_symm_apply r,prepareWrites_image] at image
  rw [image,←addr]
  exact writes_outside _ _ _ (newAlloc.suppliedPrefix row (List.getElem_mem _) (j.cast size.symm))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedHostSupply.lean
section

/-! # The scattered endpoint and free-literal words after the signed report scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports DiagonalTallyAllocation
open FiniteEvaluator CompactMachine

/-- The public controls and the actual report scanner after an owned return. The
returned report may serve a fit proof before its sparse argument writer is run. -/
structure ReportsThrough {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- The host copies and public cell controls start at the returning owned registers and memory. -/
  controls : Returns SignedPrep.controls pub mac s m
  /-- The cell report scanner starts from that actual control return. -/
  reports : Returns prepareCellReports pub mac controls.val.2.1 controls.val.2.2

variable {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (V : ReportsThrough pub mac s m) {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- Every supplied source word remains exactly the one copied by the
host from its selected packet or singleton. This compares the actual
intermediate host image with the actual memory after both later blocks. -/
theorem ReportsThrough.report_host_word (a : CubeArena.Layout) (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (placed : OpenSuffix.Placement H a pre (pub 0).val (readings m))
    (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (i : Fin cs.length) (j : Fin cs[i.val].supplied) :
    readings V.reports.val.2.2 (cs[i.val].external+j.val) =
      OpenSuffix.hostImage (pub 0).val (readings m) (cs[i.val].external+j.val) := by
  rw [returned_report_supply alloc seed V.reports i j]
  have member : cs[i.val]∈cs := List.getElem_mem _
  have low := (alloc.banksOrdered cs[i.val] member).1
  rw [alloc.widths] at low
  change cs[i.val].external+cs[i.val].supplied+cs[i.val].tailWidth≤pre.start at low
  have below : cs[i.val].external+j.val<pre.start := by have bound := j.isLt; omega
  have window : pre.start ≤ pre.four ∧ pre.start≤pre.six ∧ pre.start≤pre.ranges ∧ pre.start≤pre.bundleTable := by
    simp only [BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,
      BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  apply HostScatter.read_host_after_controls H ready V.controls.property
  · exact Or.inl (below.trans_le (placed.ranges ▸ window.2.2.1))
  · exact Or.inl (below.trans_le (placed.bundles ▸ window.2.2.2))
  · rw [CellControlRows.Layout.outputs,placed.four,placed.six,ready.controlBase,seed.framePointer]
    have frame := alloc.frameBefore
    have bank := (alloc.receiving cs[i.val] member).1
    simp only [CellBanks.Layout.bank] at bank
    omega


/-- Discard the argument return from an already completed signed visit. -/
def Visits.throughReports {n b h copies symbols : ℕ} {id : TableEntry n b h copies symbols → ℕ}
    (V : Visits id pub mac s m) : ReportsThrough pub mac V.owned.val.2.1 V.owned.val.2.2 :=
  ⟨V.controls,V.reports⟩

variable {n b h copies symbols : ℕ} {id : TableEntry n b h copies symbols → ℕ}
    (visit : Visits id pub mac s m)

/-- Every supplied source word remains exactly the one copied by the
host from its selected packet or singleton. This compares the actual
intermediate host image with the actual memory after both later blocks. -/
theorem Visits.report_host_word (a : CubeArena.Layout) (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings visit.owned.val.2.2) w)
    (placed : OpenSuffix.Placement H a pre (pub 0).val (readings visit.owned.val.2.2))
    (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub visit.controls.val.2.2 cs q description)
    (i : Fin cs.length) (j : Fin cs[i.val].supplied) :
    readings visit.reports.val.2.2 (cs[i.val].external+j.val) =
      OpenSuffix.hostImage (pub 0).val (readings visit.owned.val.2.2) (cs[i.val].external+j.val) := by
  exact visit.throughReports.report_host_word a H ready placed alloc seed i j

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedReportSplice.lean
section

/-! # The native builder's ordered sidecar on every sampled report path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open private bundleCursor_tape from OAI.Computability.BorderVNP.DiagonalScheduledEmissionOwners

private theorem taped_take_cursor {l : ReportLayout} (tape : ℕ → Bool) (cs : List (ReportCell l))
    (p i : ℕ) (q : ReportCursor) :
    ((tapeCells tape p cs).take i).foldl (fun a c => c.after a) q=(cs.take i).foldl (fun a c => c.after a) q := by
  induction cs generalizing p i q with
  | nil => rfl
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have after : (c.withTape tape p).after q=c.after q := bundleCursor_tape ..
      simp only [tapeCells,List.take_succ_cons,List.foldl_cons,after,ih]

/-- Arbitrary report guesses keep the actual cumulative cursor at each
visited ordinal, even for an empty bundle list. -/
theorem ReportAssignments.take_cursor {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (i : ℕ) (q : ReportCursor) :
    (rows.val.take i).foldl (fun a c => c.after a) q=(cs.take i).foldl (fun a c => c.after a) q := by
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  rw [←same]
  exact taped_take_cursor _ cs 0 i q

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyCellReports DiagonalTallyAllocation CellSparse Packet

variable {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {a : SignedTaskArena.Layout} {banks : CellBanks.Layout} {rl : ReportLayout}
    {cs : List (ReportCell rl)} {q : ReportCursor} (alloc : ReportAllocation a.before a.after banks rl cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length)
    {f : FragmentRows.Layout} {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : FragmentRows.SparseEmission a f r.val.2.2 fit cells) (b : TypedTaskBuilder.Layout) (next : Memory w)
    (image : readings next=b.published (readings e.output))
    (low : b.frame+112≤a.fragments.limit) (control : f.control+37≤a.fragments.limit)
    (high : a.before.limit≤b.calls ∧ a.before.limit≤b.tasks)
local_atom "chosen" => (assignedReportReturnEquiv seed mac s).symm r
local_atom "row" => (chosen).val[i.val]'(i.isLt.trans_eq (chosen).length.symm)
local_atom "cursor" => ((chosen).val.take i.val).foldl (fun a c => c.after a) q

include alloc image low control high in
/-- Decode the live builder memory at the supplement and counter pointers
of this very sampled row. Both cursor and record order refer to the
actual return before fragment emission and compact task production. -/
theorem returned_binding_rows_at_builder :
    readBindingRows (readings next) (rl.supplement+(row).number*rl.supplementStride) (rl.counters+2*(row).number) =
      bindingRows (row).bundles ((row).localStart cursor) := by
  have saved := supplement_at_builder alloc seed r i e b next image low control high
  have number := congrArg ReportCell.number ((chosen).row_eq i)
  change (row).number=cs[i.val].number at number
  rw [number,(chosen).take_cursor i.val q,assigned_bindingRows (chosen) i]
  exact saved.readBindingRows

include alloc image low control high in
/-- The native typed packet appends the exact binding sequence at this
physical ordinal. This identifies every successful merged source, including
before any report guard has been tested. -/
theorem returned_typed_binding_rows {Site : Type} (o : CellPacket.Supplement.Batch.Owned Site)
    {taskBase ctlBase : ℕ} (parsed : MergeFields o taskBase ctlBase i.val next)
    (counters : o.layout.counters=rl.counters+2*(row).number)
    (supplement : o.layout.supplement=rl.supplement+(row).number*rl.supplementStride) :
    o.extra=bindingRows (row).bundles ((row).localStart cursor) := by
  have saved := supplement_at_builder alloc seed r i e b next image low control high
  have number := congrArg ReportCell.number ((chosen).row_eq i)
  change (row).number=cs[i.val].number at number
  rw [number] at counters supplement
  rw [(chosen).take_cursor i.val q,assigned_bindingRows (chosen) i]
  exact saved.mergeRows parsed counters supplement

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedHostReportBody.lean
section

/-! # Report-bound original verifier bytes after the selected host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator DiagonalTallyCellReports CellSparse.Packet.Source
open OAI.Computability.BorderVNP.DiagonalTallyCellReports (ReportAllocation.unique_number)

/-- A genuine report source on the emitted host image gives the original
verifier bytes at the same address in every returning signed report. Bounds
come from the complete native report's actual site intervals. -/
theorem Layout.host_to_report_body (a : Layout) {w description ctl : ℕ} {pub : Arg → Word w} {entry : Memory w}
    {reg : Bank w} {mac : TeamOpcode.Macros w 8} (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings entry) w)
    (placed : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings entry))
    (first : (pub 0).val+112≤a.cube.header.header) (opened : Returns OpenSuffix.code pub mac reg entry)
    {axis : Fin (a.cube.n+1)} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter (pub 0).val ctl axis) l cs q)
    (seed : PreparedReportInput pub opened.val.2.2 cs q description)
    (run : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (intervals : SiteIntervals cs description a.cube.cellStride)
    (i : Fin cs.length) (b : ReportBundle) (existsIn : b∈cs[i.val].bundles)
    (full : b.delivered l description (OpenSuffix.hostImage (pub 0).val (readings entry)))
    (room : b.SiteRoom l w description) :
    Delivered (description:=description) (readings run.val.2.2) b.header.siteSlot l.fieldWidth b.factors := by
  have hr := List.getElem_mem (l:=cs) i.isLt
  let c : Fin a.cube.cells := ⟨cs[i.val].number,alloc.bankNumber _ hr⟩
  let bank := a.cube.cellBank+c.val*a.cube.cellStride
  let start := b.header.siteSlot-bank
  obtain ⟨lower,upper⟩ := intervals _ hr b existsIn
  have base : cs[i.val].external=bank := (alloc.receiving _ hr).1
  rw [base] at lower upper
  have address : bank+start=b.header.siteSlot := by dsimp only [start]; omega
  have inBank : start+description≤a.cube.cellStride := by omega
  have original := (siteWithTally_read _ _ _ _ _ _ room.body room.descriptionRoom full).1
  have received : Delivered (description:=description) (readings opened.val.2.2) (bank+start) l.fieldWidth b.factors := by
    intro bit used
    let pos : Fin a.cube.cellStride := ⟨start+bit.val,by have := bit.isLt; omega⟩
    have kept := a.opened_host_word H ready placed first opened c pos
    change readings opened.val.2.2 (bank+(start+bit.val))=OpenSuffix.hostImage (pub 0).val (readings entry) (bank+(start+bit.val)) at kept
    rw [←Nat.add_assoc] at kept
    rw [kept,address]
    exact original bit used
  have tails (row : ReportCell l) (member : row∈cs) (same : row.number=c.val) : row.supplied+row.tailWidth≤ start := by
    have eqn : row=cs[i.val] := ReportAllocation.unique_number alloc member hr same
    rw [eqn]
    omega
  have kept := returned_opaque alloc seed run c start l.fieldWidth b.factors inBank tails received
  change Delivered (description:=description) (readings run.val.2.2) (bank+start) l.fieldWidth b.factors at kept
  rwa [address] at kept

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOwnedReportSourceWords.lean
section

/-! # Source-word authentication on all of the true owner report returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep FiniteEvaluator
open Diagonal.ExternalSew Diagonal.ExternalSew.Fragments DiagonalTallyCellReports DiagonalTallyAllocation
open scoped Classical

variable {D R r t link tiles g ne np C teams dim box lanes copies symbols w : ℕ}
    {l : Fin teams → ReportLayout} (roster : ReceivedRows l C)
    (N : Network D (FreeBlock R tiles) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin ne) (portID : FreeBlock R tiles ↪ Fin np)
    (hg : 0<g) (space : r*(2*t+R*link)≤tiles*g) (lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (input : FreePort R r t → Bool) (ends : Bool → LiveBit N cell → Bool)
    {pub : Fin teams → Arg → Word w} {mac : Fin teams → TeamOpcode.Macros w 8}
    {s : Fin teams → Bank w} {m : Fin teams → Memory w}
    (scans : ∀ u, ReportsThrough (pub u) (mac u) (s u) (m u))
    {id : TableEntry dim box lanes copies symbols → ℕ}
    (visits : ∀ u, Visits id (pub u) (mac u) (s u) (m u))
    (a : CubeArena.Layout) (H : Fin teams → OpenSuffix.Inputs)
    {pre : Fin teams → BeforeTasks} {post : Fin teams → AfterTasks} {banks : Fin teams → CellBanks.Layout}
    {q : Fin teams → ReportCursor} {description : Fin teams → ℕ}
local notation3 (prettyPrint := false) "src" c => (roster.order.symm c).1

/-- The endpoint and literal bits on the host-scatter image may be read
from the physical report return in the owning team. Ownership and the
reader’s compact ordinal use the same global bijection, including when
a team has no receiving cells. -/
theorem sourceWords_through_reports (placement : LivePlacement N cell edgeID portID lp)
    (ready : ∀ u, OpenSuffix.Ready (H u) (pub u 0).val (readings (m u)) w)
    (placed : ∀ u, OpenSuffix.Placement (H u) a (pre u) (pub u 0).val (readings (m u)))
    (alloc : ∀ u, ReportAllocation (pre u) (post u) (banks u) (l u) (roster.cells u) (q u))
    (seed : ∀ u, PreparedReportInput (pub u) (scans u).controls.val.2.2 (roster.cells u) (q u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (source : SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => OpenSuffix.hostImage (pub (src c) 0).val (readings (m (src c))))) :
    SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => readings (scans (src c)).reports.val.2.2) := by
  apply SourceWords.protected N cell edgeID portID hg space lp origin stride input ends source placement
  intro c j hj
  obtain ⟨⟨u,i⟩,rfl⟩ := roster.order.surjective c
  simp only [Equiv.symm_apply_apply]
  have number := roster.number u i
  have base := ((alloc u).receiving ((roster.cells u).get i) (List.get_mem _ _)).1
  rw [CellBanks.Layout.bank,origins,strides,number] at base
  have small : j < (roster.cells u)[i.val].supplied := hj.trans_eq (widths u i).symm
  have keep := (scans u).report_host_word a (H u) (ready u) (placed u) (alloc u) (seed u) i ⟨j,small⟩
  change (roster.cells u)[i.val].external=origin+(roster.order ⟨u,i⟩).val*stride at base
  rw [base] at keep
  let c := roster.order ⟨u,i⟩
  let who := (roster.order.symm c).1
  let after (v : Fin teams) := (scans v).reports.val.2.2
  have home : who=u := congrArg Sigma.fst (roster.order.symm_apply_apply ⟨u,i⟩)
  change readings (after who) (origin+c.val*stride+j) =
    OpenSuffix.hostImage (pub u 0).val (readings (m u)) (origin+c.val*stride+j)
  rw [congrArg after home]
  exact keep


/-- The endpoint and literal bits on the host-scatter image may be read
from the physical report return in the owning team. Ownership and the
reader’s compact ordinal use the same global bijection, including when
a team has no receiving cells. -/
theorem sourceWords_after_reports (placement : LivePlacement N cell edgeID portID lp)
    (ready : ∀ u, OpenSuffix.Ready (H u) (pub u 0).val (readings (visits u).owned.val.2.2) w)
    (placed : ∀ u, OpenSuffix.Placement (H u) a (pre u) (pub u 0).val (readings (visits u).owned.val.2.2))
    (alloc : ∀ u, ReportAllocation (pre u) (post u) (banks u) (l u) (roster.cells u) (q u))
    (seed : ∀ u, PreparedReportInput (pub u) (visits u).controls.val.2.2 (roster.cells u) (q u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (source : SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => OpenSuffix.hostImage (pub (src c) 0).val (readings (visits (src c)).owned.val.2.2))) :
    SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => readings (visits (src c)).reports.val.2.2) := by
  exact roster.sourceWords_through_reports N cell edgeID portID hg space lp origin stride input ends
    (fun u => (visits u).throughReports) a H placement ready placed alloc seed origins strides widths source

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPhysicalReportSourceWords.lean
section

/-! # The actual recovered routed assignment in all signed report memories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins Routing
open Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.Scatter Cube.NativeIntervals
open Cube.HostAddress Cube.HostScatter Cube.TeamRows Cube.Tally Scatter.Assignment
open Diagonal.Layout DiagonalTallyPacketEmit FiniteEvaluator RoutingISA.Evaluator CellMacro.Generator
open DiagonalTallyCellReports DiagonalTallyAllocation NativeAssignments
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

/-- The public owned-group processor on one simultaneous tuple of native
prefix returns, before invoking a single private checker. -/
abbrev visitedOwnedScans {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {R w : ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {s : Fin (R+1) → Bank w} {m : Fin (R+1) → Memory w}
    (v : ∀ u, SignedPrep.Visits id (pub u) (mac u) (s u) (m u)) :=
  SignedPrep.ownedHistory ar pub mac (fun u => (v u).constants.val.2.1) (fun u => (v u).constants.val.2.2)
    (fun u => (v u).owned)

variable {R r t pins link inner n W V g entries desc D C m nP M : ℕ}
    {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory W} {ib hb sb : Fin (R+1) → ℕ}
    {layout : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {teamPub : Fin (R+1) → Arg → Word W} {teamMac : Fin (R+1) → TeamOpcode.Macros W 8}
    {teamReg : Fin (R+1) → Bank W} {teamMem : Fin (R+1) → Memory W}
    (visits : ∀ u, SignedPrep.Visits id (teamPub u) (teamMac u) (teamReg u) (teamMem u))
local_atom "owned" => visitedOwnedScans (ar:=ar) visits

local_atom "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local_atom "dir" => freeDirectory R r (G.program.length+t) link V g entries desc

variable {f : ReturnedDelivery G inputPin ext wire
    (freeDirectory R r (G.program.length+t) link V g entries desc) pp lp owner origin stride H
    (fun u => G.pinLayout u (ib u) (hb u) (sb u))}
    (writer : SharedWriters f layout src) (symbols : SymbolFrame layout (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f layout src ar decl group template id count (visitedOwnedScans (ar:=ar) visits))
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group (visitedOwnedScans (ar:=ar) visits) owners (f.receivedRows layout group) q)
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin nP)
    {il : NativeIntervals.Layout} (ord : N.CrossingEdge cell ≃ Fin M) {row : Fin M ↪o Fin il.count}
    (label : Fin C → Label (ar.n+1) ar.header.d)
    {before scan : Fin (R+1) → ℕ → ℕ} {hz : ar.header.d^(ar.n+1) = il.alphabet}

set_option quotPrecheck false in
local_atom "axis" => chosen ar.b ar.s q.1
local_atom "host" => hostLayout (visitedOwnedScans (ar:=ar) visits).pub (visitedOwnedScans (ar:=ar) visits).output

variable (tab : HostTables (blocks := ar.header.blocks) (b := ar.b) (h := ar.h) (K := ar.K) (s := ar.s)
    N cell edgeID portID il ord row label (chosen ar.b ar.s q.1) group Fin.valEmbedding (visitedOwnedScans (ar:=ar) visits).pub (visitedOwnedScans (ar:=ar) visits).output origin stride before scan hz)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

variable {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports C)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {post : Fin (R+1) → AfterTasks} {beforeTasks : Fin (R+1) → BeforeTasks}
    {banks : Fin (R+1) → CellBanks.Layout} {cursor : Fin (R+1) → ReportCursor} {description : Fin (R+1) → ℕ}
local_atom "slot" => packedSlotEmbedding N cell ord label ar.header.blocks (ar.h*ar.b) cap
local notation3 (prettyPrint := false) "whereTeam" c => (roster.order.symm c).1

include writer symbols handoff receipt tab in
/-- The receiving teams read exactly the recovered physical routed bits and
substituted raw inputs, after their actual arbitrarily guessed reports have
already been stored. This applies also to rejected cell data. -/
theorem visited_report_words_at_inputs (hg : 0<g) (room : r*(2*(G.program.length+t)+R*link)≤V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ z : FreePort R r (G.program.length+t),
      let c := cell (N.attach (freeLane hg room z).1)
      owner c.val=group (label c axis))
    (pointers : ∀ u, (host u).packets=ar.header.packetBase ∧ (host u).singles=ar.singleBank)
    (baseAddr : origin=ar.cellBank) (strideAddr : stride=ar.cellStride) (cells : C≤ar.cells)
    (belongs : ∀ u (i : Fin (roster.cells u).length),group (label (roster.order ⟨u,i⟩) axis)=u)
    (ready : ∀ u, OpenSuffix.Ready (sections u) (teamPub u 0).val (readings (visits u).owned.val.2.2) W)
    (placed : ∀ u, OpenSuffix.Placement (sections u) ar (beforeTasks u) (teamPub u 0).val
      (readings (visits u).owned.val.2.2))
    (alloc : ∀ u, ReportAllocation (beforeTasks u) (post u) (banks u) (reports u) (roster.cells u) (cursor u))
    (seed : ∀ u, PreparedReportInput (teamPub u) (visits u).controls.val.2.2 (roster.cells u) (cursor u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩)) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input)
      (routedEnds N cell owners slot q) (fun c => readings (visits (whereTeam c)).reports.val.2.2) := by
  have original := native_source_words_at_inputs writer symbols handoff receipt N cell edgeID portID ord label tab cap hg
    room place input subst assigned pointers baseAddr strideAddr cells
  have eqn : hostWords label axis group (owned).pub (owned).output =
      (fun c => OpenSuffix.hostImage (teamPub (whereTeam c) 0).val (readings (visits (whereTeam c)).owned.val.2.2)) := by
    funext c
    obtain ⟨⟨u,i⟩,rfl⟩ := roster.order.surjective c
    let c := roster.order ⟨u,i⟩
    have who : (roster.order.symm c).1=u := congrArg Sigma.fst (roster.order.symm_apply_apply ⟨u,i⟩)
    have receiver : group (label c axis)=u := belongs u i
    change OpenSuffix.hostImage ((owned).pub (group (label c axis)) 0).val (readings ((owned).output (group (label c axis)))) =
      OpenSuffix.hostImage (teamPub (roster.order.symm c).1 0).val (readings (visits (roster.order.symm c).1).owned.val.2.2)
    rw [who,receiver]
    rfl
  rw [eqn] at original
  exact roster.sourceWords_after_reports N cell edgeID portID hg room lp origin stride (freeBits G input)
    (routedEnds N cell owners slot q) (a := ar) (H := sections) (visits := fun u => visits u)
    place ready placed alloc seed origins strides widths original

include writer symbols handoff receipt tab in
/-- The global receiving schedule specializes the two independent facts about
the sender's actual input lanes and the receiver's own compact cell enumeration. -/
theorem visited_report_source_words (hg : 0<g) (room : r*(2*(G.program.length+t)+R*link)≤V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ c : Fin C, owner c.val=group (label c axis))
    (pointers : ∀ u, (host u).packets=ar.header.packetBase ∧ (host u).singles=ar.singleBank)
    (baseAddr : origin=ar.cellBank) (strideAddr : stride=ar.cellStride) (cells : C≤ar.cells)
    (belongs : ∀ u (i : Fin (roster.cells u).length), owner (roster.order ⟨u,i⟩).val=u)
    (ready : ∀ u, OpenSuffix.Ready (sections u) (teamPub u 0).val (readings (visits u).owned.val.2.2) W)
    (placed : ∀ u, OpenSuffix.Placement (sections u) ar (beforeTasks u) (teamPub u 0).val
      (readings (visits u).owned.val.2.2))
    (alloc : ∀ u, ReportAllocation (beforeTasks u) (post u) (banks u) (reports u) (roster.cells u) (cursor u))
    (seed : ∀ u, PreparedReportInput (teamPub u) (visits u).controls.val.2.2 (roster.cells u) (cursor u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩)) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input)
      (routedEnds N cell owners slot q) (fun c => readings (visits (whereTeam c)).reports.val.2.2) := by
  exact visited_report_words_at_inputs visits writer symbols handoff receipt N cell edgeID portID ord label tab cap
    roster sections hg room place input subst (fun z => assigned (cell (N.attach (freeLane hg room z).1))) pointers
    baseAddr strideAddr cells (fun u i => (assigned (roster.order ⟨u,i⟩)).symm.trans (belongs u i)) ready placed alloc seed
    origins strides widths

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOneReportSourceWords.lean
section

/-! # Source words for one returned report and the other teams' host copies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep FiniteEvaluator
open Diagonal.ExternalSew Diagonal.ExternalSew.Fragments DiagonalTallyCellReports DiagonalTallyAllocation
open scoped Classical

variable {D R r t link tiles g ne np C teams w : ℕ}
    {l : Fin teams → ReportLayout} (roster : ReceivedRows l C)
    (N : Network D (FreeBlock R tiles) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin ne) (portID : FreeBlock R tiles ↪ Fin np)
    (hg : 0<g) (space : r*(2*t+R*link)≤tiles*g) (lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (input : FreePort R r t → Bool) (ends : Bool → LiveBit N cell → Bool)
    {pub : Fin teams → Arg → Word w} {mac : Fin teams → TeamOpcode.Macros w 8}
    {s : Fin teams → Bank w} {m : Fin teams → Memory w}
    (a : CubeArena.Layout) (H : Fin teams → OpenSuffix.Inputs)
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {q : ReportCursor} {description : ℕ}
local notation3 (prettyPrint := false) "src" c => (roster.order.symm c).1

/-- Other teams' native host copies already supply the endpoints and literals
needed to fit this team's reported rows. They need no local report choices. -/
theorem sourceWords_one_report (u : Fin teams) (cut : ReportsThrough (pub u) (mac u) (s u) (m u))
    (placement : LivePlacement N cell edgeID portID lp)
    (ready : ∀ v, OpenSuffix.Ready (H v) (pub v 0).val (readings (m v)) w)
    (placed : OpenSuffix.Placement (H u) a pre (pub u 0).val (readings (m u)))
    (alloc : ReportAllocation pre post banks (l u) (roster.cells u) q)
    (seed : PreparedReportInput (pub u) cut.controls.val.2.2 (roster.cells u) q description)
    (base : banks.bankStart=origin) (step : banks.stride=stride)
    (widths : ∀ i : Fin (roster.cells u).length,
      ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (source : SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => OpenSuffix.hostImage (pub (src c) 0).val (readings (m (src c))))) :
    ∃ memories : Fin teams → Memory w, memories u=cut.reports.val.2.2 ∧
      (∀ v, v≠u → readings (memories v)=OpenSuffix.hostImage (pub v 0).val (readings (m v))) ∧
      SourceWords N cell edgeID portID hg space lp origin stride input ends
        (fun c => readings (memories (src c))) := by
  classical
  have copies (v : Fin teams) : ∃ out : Memory w, readings out=OpenSuffix.hostImage (pub v 0).val (readings (m v)) := by
    obtain ⟨_,_,out,_,_,_,_,eq⟩ := HostScatter.run_fromFrame (pub v) (mac v) (s v) (m v)
      (ready v).host (ready v).frameRoom (ready v).headerRoom
    exact ⟨out,eq⟩
  let mem (v : Fin teams) := if v=u then cut.reports.val.2.2 else (copies v).choose
  have same : mem u=cut.reports.val.2.2 := by simp [mem]
  have other (v : Fin teams) (h : v≠u) :
      readings (mem v)=OpenSuffix.hostImage (pub v 0).val (readings (m v)) := by
    simpa [mem,h] using (copies v).choose_spec
  refine ⟨mem,same,other,?_⟩
  apply SourceWords.protected N cell edgeID portID hg space lp origin stride input ends source placement
  intro c j small
  obtain ⟨⟨v,i⟩,rfl⟩ := roster.order.surjective c
  simp only [Equiv.symm_apply_apply]
  by_cases h : v=u
  · subst v
    rw [same]
    have b := (alloc.receiving ((roster.cells u).get i) (List.get_mem _ _)).1
    rw [CellBanks.Layout.bank,base,step,roster.number] at b
    have within := small.trans_eq (widths i).symm
    have kept := cut.report_host_word a (H u) (ready u) placed alloc seed i ⟨j,within⟩
    change (roster.cells u)[i.val].external=origin+(roster.order ⟨u,i⟩).val*stride at b
    rwa [b] at kept
  · exact congrFun (other v h) _

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReportEmissionOwners.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Ownership after a fragment emission on a report-only suffix -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    (V : ReportsThrough pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local_atom "head" => (pub 0).val
local_atom "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local_atom "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local_atom "cols" => a.controlRows team head offsets ctl live ports

/-- The original schedule's owner number remains in the real cell-control row
through report sampling and the stable bucket. No typed task output is used. -/
theorem ReportsThrough.owners_at_emission (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings m))
    (ready : OpenSuffix.Ready H head (readings m) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (who : ℕ → ℕ) (source : ∀ c : Fin a.cube.cells,readings m (a.cube.hostDirectory+2*c.val)=who c.val) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=who c.val := by
  intro c
  let x := a.cube.hostDirectory+2*c.val
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have lt := c.isLt
  have bankEnd := a.open_table_order.2.1
  have floor := room.primary
  have above := room.controlEnd
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have order := a.sparse_order room.cells
  have cover : (f).control=ctl := ptr
  have cut := e.original x (by rw [cover]; dsimp only [x]; omega) (.inl (inside.trans_le (order.1.trans order.2.1)))
  have frame : l.frame=head := seed.framePointer.symm
  have reports := ScheduleClock.report_return_before_cells seed alloc V.reports (x:=x) inside (by dsimp only [x]; omega)
  have image : readings V.controls.val.2.2=(H).image head (readings m) :=
    ((OpenSuffix.run (H) ready).sound V.controls.property).2
  have clear := a.open_image_low owner header position x inside (by dsimp only [x]; omega)
  exact cut.trans ((congrArg Fin.val reports).trans ((congrFun image x).trans (clear.trans (source c))))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

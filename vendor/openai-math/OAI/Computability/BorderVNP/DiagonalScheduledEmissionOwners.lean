-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsBundle
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.DiagonalCalendarFundedReportIntervals
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.CubeScatterReturnedPaddingFamily
import OAI.Computability.BorderVNP.DiagonalNativeTerminalCell
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.DiagonalOwnedReportReconstruction
import OAI.Computability.BorderVNP.DiagonalAdmittedSourceCuts

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockReports.lean
section

/-! # The clock of an arbitrary native report choice

The report input is measured before its private choices. Its count fields
occupy the public geometry array, its original sidecar descriptions are
delivered by the real incoming bits, and each expanded occurrence uses a
distinct original power slot. These same quantities charge every returning
choice of count and use bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyCellReports BorderVNP.Cube.TeamRowClock
open private tapeOriginal from OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
open private tape_map from OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

private theorem bundleTicks_tape (l : ReportLayout) (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle)
    (q : LocalReportCursor) : bundleTicks l (tapeBundles a p bs) q=bundleTicks l bs q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih =>
    change 1+b.cost l q+bundleTicks l (tapeBundles a (p+b.useCount) bs) (q.advance b)=_
    rw [ih]
    rfl

private theorem bundleCursor_tape (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) (q : ReportCursor) :
    (tapeBundles a p bs).foldl ReportCursor.afterBundle q=bs.foldl ReportCursor.afterBundle q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih => exact ih (p+b.useCount) (q.afterBundle b)

/-- Changing only the count and use bits leaves each native report loop's
instruction allowance unchanged, including its cursor for the next cell. -/
theorem cellTicks_tape {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l)) (q : ReportCursor) :
    cellTicks (tapeCells a p cs) q=cellTicks cs q := by
  induction cs generalizing p q with
  | nil => rfl
  | cons c cs ih =>
    have after : (c.withTape a p).after q=c.after q := bundleCursor_tape ..
    have work : (c.withTape a p).work q=c.work q := by
      unfold ReportCell.work ReportCell.prefixCost
      simp only [ReportCell.bits_length,ReportCell.withTape_tailWidth]
      change _+(c.countFrame q).cost .count+bundleTicks l (tapeBundles a (p+l.gadgets*l.countWidth) c.bundles)
        (c.localStart q)+_+_ = _
      rw [bundleTicks_tape]
    simp only [tapeCells,cellTicks,work,after,ih]

/-- Every actual native report return fits the original report array's
instruction count, independent of the values read from its private tape. -/
theorem report_return_original {w description : ℕ} {l : ReportLayout} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s m} {cs : List (ReportCell l)} {q : ReportCursor}
    (seed : PreparedReportInput pub m cs q description) (x : Returns prepareCellReports pub mac s m) :
    traceCost x.val.1 ≤ prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots := by
  let tape := (reportReturnEquiv seed mac s).symm x
  have bound := (reportReturnEquiv_spec seed mac s tape).2.1
  simpa only [tape,Equiv.apply_symm_apply,cellsOfTape,cellTicks_tape] using bound

/-- Charge the actual returning trace by the disjoint source description
bits, the true report-field capacities, and the individually indexed
original weighted uses. These source bounds hold before its tape is chosen. -/
theorem report_return_charge {A : Type} [Fintype A] {w C count p R H B X description : ℕ}
    {l : ReportLayout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m}
    (owner : Fin C → ℕ) (team : ℕ) (order : Fin count ≃ {c : Fin C // owner c=team})
    (r : Fin C → ReportCell l) (recv : A → Fin C) (incoming : A → ℕ)
    (load : assignedSum (owner ∘ recv) team incoming ≤ X)
    (bundles : BitDelivery (fun j : (c : Fin C) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (original : ((c : {c : Fin C // owner c=team}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B)
    (publicCounts : count*(l.gadgets+l.gadgets*l.countWidth) ≤ 2^p) (positive : 1 ≤ description)
    (q : ReportCursor) :
    let cs := List.ofFn (fun i => r (order i).val)
    PreparedReportInput pub m cs q description → ∀ x : Returns prepareCellReports pub mac s m,
    traceCost x.val.1 ≤ 54+79*count+105*2^p+516*X+131*(R*(H*B)) := by
  intro cs seed x
  let a : ℕ → Bool := fun _ => false
  have sized := original_team_le (tapeCells a 0 cs) q l.headers (readings m) (seed.inputs a)
  simp only [teamOriginal,tape_map a (fun c => originalFields c.bundles) (fun _ _ => tapeOriginal ..) cs 0,
    tape_map a (fun c => c.bundles.length) (fun _ _ => tapeBundles_length ..) cs 0] at sized
  change teamOriginal cs*(l.fieldWidth+1) ≤ 2*(description+1)*(cs.map (fun c => c.bundles.length)).sum at sized
  have del := (bundles.ordinal_load (fun c => (r c).bundles.length) description owner team).trans load
  have reindex := report_sum owner team order r (fun c => c.bundles.length)
  change (cs.map (fun c => c.bundles.length)).sum=assignedSum owner team (fun c => (r c).bundles.length) at reindex
  rw [←reindex] at del
  have one := Nat.le_mul_of_pos_left (cs.map (fun c => c.bundles.length)).sum positive
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at sized
  have originals : teamOriginal cs*(l.fieldWidth+1) ≤ 4*X := by omega
  have corr := report_sum owner team order r (fun c => weightedCopies c.bundles)
  change teamWeighted cs=_ at corr
  have powers := corr.trans_le (owned_use_le owner team (fun c => (r c).bundles) original)
  have seen := reportReturnEquiv_clock seed mac s ((reportReturnEquiv seed mac s).symm x)
  simp only [Equiv.apply_symm_apply,show cs.length=count from List.length_ofFn] at seen
  have digits : (105*l.gadgets+16*(l.gadgets*l.countWidth))*count ≤ 105*2^p := by
    apply le_trans _ (Nat.mul_le_mul_left 105 publicCounts)
    calc
      _ ≤ (105*(l.gadgets+l.gadgets*l.countWidth))*count := Nat.mul_le_mul_right count (by omega)
      _ = _ := by ring
  nlinarith only [seen,originals,powers,digits]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockReportWords.lean
section

/-! # Supplemental records and counts after a native report return

The report pass writes one binding for each original marked position and
one padding binding per retained site. Each cell's two counters describe
the exact consecutive scalar array left at its allocated supplemental address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellSparse CellSparse.Packet CellPacket Packing.BottomReports
open private append_words from OAI.Computability.BorderVNP.RoutingISATypedBudget
open private row_length from OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
open OAI.Computability.BorderVNP.RoutingISA.Evaluator.ScheduleClock (bundleCursor_tape)

private theorem previous_count (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).previousRows=q.previousRows+(bindingRows bs q).length := by
  have nrows (f : Writer.Frame) (rel : ℕ → ℕ) (n : ℕ) : (f.rows rel n).length=n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Writer.Frame.rows,ih]
  induction bs generalizing q with
  | nil => simp [bindingRows]
  | cons b bs ih =>
    simp only [List.foldl_cons,ih,LocalReportCursor.advance,bindingRows,List.length_append,ReportBundle.rows,
      nrows,List.length_cons,List.length_nil]
    omega

private theorem bundle_words (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) (m : ℕ → ℕ)
    (resident : ∀ b∈bundleWrites l bs q, WordsAt m b.address b.data) :
    WordsAt m q.supplement ((bindingRows bs q).flatMap record) := by
  induction bs generalizing q with
  | nil => exact fun i => i.elim0
  | cons b bs ih =>
    rw [bindingRows,List.flatMap_append]
    apply append_words
    · apply resident ⟨q.supplement,(b.rows q).flatMap record⟩
      exact List.mem_append_left _ (by simp [ReportBundle.writes])
    · have next := ih (q.advance b) (fun x hx => resident x (List.mem_append_right _ hx))
      simpa only [LocalReportCursor.advance,row_length,Nat.add_assoc] using next

/-- The real array of checker records and its two scalar counts at one
global cell's pre-task addresses. The cursor is the one at entry to this cell. -/
def ReportCell.SupplementStored {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) : Prop :=
  let rows := bindingRows c.bundles (c.localStart q)
  WordsAt m (l.supplement+c.number*l.supplementStride) (rows.flatMap record) ∧
    m (l.counters+2*c.number)=rows.length ∧ m (l.counters+2*c.number+1)=(rows.flatMap record).length

private theorem cell_stored {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ)
    (resident : ∀ b∈c.writes q, WordsAt m b.address b.data) : c.SupplementStored q m := by
  have binds := bundle_words l c.bundles (c.localStart q) m (fun b hb =>
    resident b (List.mem_append_left _ (List.mem_append_right _ hb)))
  let stop := c.localEnd q
  let diff := stop.supplement-(l.supplement+c.number*l.supplementStride)
  have both := resident ⟨l.counters+2*c.number,[stop.previousRows,diff]⟩
    (List.mem_append_right _ List.mem_cons_self)
  have count : m (l.counters+2*c.number)=stop.previousRows := both ⟨0,(by decide : 0<2)⟩
  have words : m (l.counters+2*c.number+1)=diff := both ⟨1,(by decide : 1<2)⟩
  have rows := previous_count c.bundles (c.localStart q)
  have endAt := (bundle_fold_fields c.bundles (c.localStart q)).2.2.2
  change stop.previousRows=0+_ at rows
  change stop.supplement=l.supplement+c.number*l.supplementStride+supplementWords c.bundles at endAt
  refine ⟨binds,count.trans (by simpa only [Nat.zero_add] using rows),words.trans ?_⟩
  change stop.supplement-(l.supplement+c.number*l.supplementStride)=_
  rw [endAt,Nat.add_sub_cancel_left,binding_words]
  rfl

private def StoredCells {l : ReportLayout} (m : ℕ → ℕ) : List (ReportCell l) → ReportCursor → Prop
  | [],_ => True
  | c::cs,q => c.SupplementStored q m ∧ StoredCells m cs (c.after q)

private theorem stored_cells {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ)
    (resident : ∀ b∈cellWrites cs q, WordsAt m b.address b.data) : StoredCells m cs q := by
  induction cs generalizing q with
  | nil => trivial
  | cons c cs ih =>
    exact ⟨cell_stored c q m (fun x hx => resident x (List.mem_append_left _ hx)),
      ih (c.after q) (fun x hx => resident x (List.mem_append_right _ hx))⟩

private theorem stored_at {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ)
    (stored : StoredCells m cs q) (i : Fin cs.length) :
    cs[i].SupplementStored ((cs.take i.val).foldl (fun z c => c.after z) q) m := by
  induction cs generalizing q with
  | nil => exact i.elim0
  | cons c cs ih =>
    cases i using Fin.cases with
    | zero => exact stored.1
    | succ j => exact ih (c.after q) stored.2 j

private theorem binding_tape (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) (q : LocalReportCursor) :
    bindingRows (tapeBundles a p bs) q=bindingRows bs q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih =>
    change b.rows q++bindingRows (tapeBundles a (p+b.useCount) bs) (q.advance b)=_
    rw [ih]
    rfl

private theorem stored_tape {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l))
    (q : ReportCursor) (m : ℕ → ℕ) : StoredCells m (tapeCells a p cs) q ↔ StoredCells m cs q := by
  induction cs generalizing p q with
  | nil => rfl
  | cons c cs ih =>
    have tail : (c.withTape a p).after q=c.after q := bundleCursor_tape ..
    have binds : bindingRows (c.withTape a p).bundles ((c.withTape a p).localStart q)=bindingRows c.bundles (c.localStart q) :=
      binding_tape ..
    simp only [tapeCells,StoredCells,tail,ih,ReportCell.SupplementStored,binds]
    rfl

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {pre : DiagonalTallyAllocation.BeforeTasks} {post : DiagonalTallyAllocation.AfterTasks} {banks : CellBanks.Layout}

/-- At every actual native report return the original physical cell has its
ordered binding words and exact record and scalar counts, independently of
the count digits and expanded use flags consumed by that return. -/
theorem report_return_supplement (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (x : Returns prepareCellReports pub mac s m)
    (i : Fin cs.length) : cs[i].SupplementStored ((cs.take i.val).foldl (fun z c => c.after z) q) (readings x.val.2.2) := by
  let tape := (reportReturnEquiv seed mac s).symm x
  let rows := cellsOfTape cs tape
  have real := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=x from Equiv.apply_symm_apply ..,prepareWrites_image] at real
  have chosen : ReportAllocation pre post banks l rows q := alloc.tape _ _
  have stored := stored_cells rows q (readings x.val.2.2) (fun b hb => by
    rw [real]
    exact writes_readback _ _ chosen.prepareWrites_pairwise _ (List.mem_append_left _ hb))
  exact stored_at cs q _ ((stored_tape _ _ cs q _).mp stored) i

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASparseReportSources.lean
section

/-! # Actual sparse report sources and the native cell clock

The report emitter reads the ordered owned cells and the three argument writers
publish their compressed tasks in the private directory. Charging those two
visits together counts each scheduled delivery and original power slot in the
same cell order as the native writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry BorderVNP.FiniteEvaluator.OpenSuffix

private theorem originalInputs {w description : ℕ} {l : ReportLayout} {pub : Arg → Word w} {m}
    {cs : List (ReportCell l)} {q : ReportCursor} (seed : PreparedReportInput pub m cs q description) :
    cellInputs w description cs q l.headers (readings m) := by
  let original : ReportAssignments cs := ⟨cs,rfl⟩
  let tape := (reportAssignmentEquiv cs).symm original
  have same : cellsOfTape cs tape=cs := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply original)
  rw [←same]
  exact seed.inputs _

section Cells

variable {Site E I A P : Type} [Fintype A] [Fintype P] {w : ℕ}
    {a : CubeArena.Layout} {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {incoming : A → ℕ} {pub : Arg → Word w}

set_option quotPrecheck false

/-- Read a cell's owner word at its selected product label. -/
def scheduledCellOwner (a : CubeArena.Layout) (D : LengthDeclaration a.n a.header.d)
    (label : Fin a.cells → Label (a.n+1) a.header.d) (assigned : ℕ → ℕ) (c : Fin a.cells) :=
  assigned (a.ownerBase+(label c D.1).val)

/-- Physical source data for the sparse writer and report emitter on a single
native path. The exterior spans refer to the real fragment emitter's stream,
and the ordinal in the sparse and typed task rows is the builder's global cell. -/
structure SparseReportSources (Site E I P : Type) [Fintype P] {A : Type}
    (a : CubeArena.Layout) (D : LengthDeclaration a.n a.header.d) (label : Fin a.cells → Label (a.n+1) a.header.d)
    (recv : A → Fin a.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ) (team description p d R H B : ℕ)
    {pub : Arg → Word w} {m : Memory w} (src : SparseCallInput pub m)
    (f : FragmentRows.Layout) (bank : ℕ → ℕ) (l : CellControlRows.Layout) (mem : ℕ → ℕ) where
  /-- Dimension of the sewn network. -/
  z : ℕ
  /-- Number of Boolean lanes in each sewn exterior block. -/
  bits : P → ℕ
  /-- Sewn network for the sampled public history. -/
  network : Network z P bits
  /-- Receiving cell for every attained site. -/
  host : network.Site → Fin a.cells
  /-- Capacity of the numbered sewn edge directory. -/
  ne : ℕ
  /-- Capacity of the exterior port directory. -/
  np : ℕ
  /-- Number of crossing cables in the attained network. -/
  nc : ℕ
  /-- Sewn edge ordinal used by the fragment emitter. -/
  edgeID : network.Edge ↪ Fin ne
  /-- Physical port ordinal used by the fragment emitter. -/
  portID : P ↪ Fin np
  /-- The selected order of crossing cables. -/
  order : network.CrossingEdge host ≃ Fin nc
  cables : CableRows network host edgeID portID f.host bank
  /-- Physical cell and width of each transmitted directory row. -/
  installed : RowLocations ((List.range f.count).map (f.row bank)) (Fin.val : Fin a.cells → ℕ) recv incoming
  capacity : ∀ pair, load (cablePair order (crossSrc network host) (crossDst network host) label)
    (crossWidth network host ∘ order.symm) pair ≤ a.header.blocks*(a.h*a.b)
  /-- Sparse call task indexed by global cell. -/
  cells : ℕ → SparseExterior.Owned
  /-- Original opaque sources and public geometry of each cell. -/
  places : ℕ → Placed Site
  /-- Position of the geometry suffix in the task packet. -/
  geometry : ℕ → ℕ
  /-- Native source-weight bindings appended to the directory. -/
  extra : ℕ → List Record
  cellCount : l.cells=a.cells
  teamID : l.team=team
  count : src.count=l.before mem l.cells
  sparseCount : src.layout.count=l.before mem l.cells
  /-- Supplied bit at each addressed receiving slot. -/
  data : ℕ → ℕ → Bool
  spans : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → (cells c.val).field.spans=Diagonal.ExternalSew.Fragments.spans (f.stream bank) data c.val
  ordered : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → SparseExterior.Ordered (cells c.val).field.width 0 (cells c.val).field.spans
  width : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → (cells c.val).field.width<2^w
  /-- Size of the static site rectangle. -/
  sites : ℕ
  /-- Live public geometry template for the attained history. -/
  template : LiveWords.Template E I Site sites (a.cells+1)
  /-- Cell field of each native site row. -/
  site : Fin sites → Fin (a.cells+1)
  /-- Value of a public expression in the current geometry branch. -/
  arg : E → ℕ
  /-- Values of the sparse fields in each static site row. -/
  fields : Fin sites → I → ℕ
  shape : TypedBatch.SourceFootprint (fun c => places c.val) (template.directory site arg fields)
  publicRoom : (a.cells+1)+template.atoms.length+(a.cells+1) ≤ 2^p
  descriptorRoom : (a.cells+1)+(Schema.coords template.chunkLabels.length).length+(a.cells+1) ≤ 2^d
  /-- Native width and cell-header layout of the report scanner. -/
  layout : ReportLayout
  /-- Proposed counts and individual uses indexed by global cell. -/
  reports : Fin a.cells → ReportCell layout
  /-- Local cursor for constructing the source-weight bindings. -/
  cursor : Fin a.cells → LocalReportCursor
  /-- Address of the first bundle header in each cell. -/
  bundleBase : Fin a.cells → ℕ
  /-- Actual RAM words used to authenticate original bundle records. -/
  memory : Fin a.cells → ℕ → ℕ
  reportCount : ∀ c : Fin a.cells, (places c.val).reports.length=layout.gadgets
  digits : ∀ c : Fin a.cells, ∀ v ∈ (places c.val).reports, v.length=layout.countWidth
  tails : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → (cells c.val).field.tail.length=(reports c).tailWidth
  /-- Disjoint delivered bit positions for the original opaque boxes. -/
  hidden : BitDelivery (fun j : (c : Fin a.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
    (fun _ => description) recv incoming
  /-- Disjoint delivered bit positions for the original bundle descriptions. -/
  bundles : BitDelivery (fun j : (c : Fin a.cells) × Fin (reports c).bundles.length => j.1)
    (fun _ => description) recv incoming
  frameCount : (CellDispatch.Frame.ofMemory pub src.compressed).count=a.cells
  body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j, (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description
  owners : ∀ c : Fin a.cells, l.owner mem c.val=scheduledCellOwner a D label assigned c
  binding : ∀ c, scheduledCellOwner a D label assigned c=team → extra c.val=bindingRows (reports c).bundles (cursor c)
  bundleInput : ∀ c, scheduledCellOwner a D label assigned c=team → bundleInputs w layout description (reports c).bundles (cursor c) (bundleBase c) (memory c)
  /-- Original team, parameter and binary place of every issued use position. -/
  original : ((c : {c : Fin a.cells // scheduledCellOwner a D label assigned c=team}) × UsePositions (reports c.val).bundles) ↪
    Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B
  sparseRows : src.owned=fun i => cells (TypedTaskBuilder.globalCell l.toLayout mem i)
  typedRows : src.tasks=fun i => (SparseExterior.supplementalRow l mem src.layout cells places geometry extra i).typed

variable {assigned orig : ℕ → ℕ} {r description p d R H B : ℕ} {team : Fin (r+1)}
    {m : Memory w} {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ}
    {l : CellControlRows.Layout} {mem : ℕ → ℕ}
    (S : SparseReportSources Site E I P a D label recv incoming assigned team.val description p d R H B src f bank l mem)

local_atom "weights" => LocalRow.weightLayout a (pub 0).val D.1.val
local_atom "teams" => LocalRow.teamLayout a r

omit [Fintype A] in
/-- Charge each visited real cell to the full public sort and descriptor sort,
including the sentinel position allocated in both physical tables. -/
theorem SparseReportSources.geometryCounts (owner : Fin a.cells → ℕ) (u : ℕ) :
    assignedSum owner u (fun c => ((S.places c.val).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner u (fun c => (S.places c.val).boxes.length+6) ≤ 2^d :=
  TypedBatch.real_geometry_counts_of_footprint S.template S.site S.arg S.fields S.places S.shape S.publicRoom S.descriptorRoom owner u

include S in
omit [Fintype A] in
/-- The physical public sort reserves both boundaries of each allocated cell. -/
theorem SparseReportSources.cellFit : a.cells≤2^p := by
  have fit := S.publicRoom
  omega

/-- The report rows in the same compact order as the sparse and typed arguments. -/
noncomputable def SparseReportSources.reportRows :=
  List.ofFn fun i => S.reports (SparseExterior.programOrder l mem (scheduledCellOwner a D label assigned) team.val S.cellCount S.teamID S.owners i).val

/-- Charge the native compressed initializer, its probes and the original
report loops from the shared schedule, public geometry and delivered site records. -/
theorem SparseReportSources.charge {X : ℕ} (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig a.header.blocks a.b a.K a.h D label recv incoming)
    (hw : 0<w) (positive : 1 ≤ description) (pass : (TeamBudget.Layout.mk (r+1) X a.teamTotals).Passes assigned)
    {reportMem : Memory w} {q : ReportCursor} (seed : PreparedReportInput pub reportMem S.reportRows q description)
    (final : Memory w) :
    sparseCallTicks src.layout src.owned src.tasks (CellDispatch.Frame.ofMemory pub src.compressed) final src.count+
      (prepareSetup.slots+cellTicks S.reportRows q+(writeFrame 32 60 61 35).slots) ≤ cellWork w (2^p+2^d) (R*(H*B)) X := by
  have stored (i : ℕ) (hi : i<l.before mem l.cells) :
      (SparseExterior.supplementalRow l mem src.layout S.cells S.places S.geometry S.extra i).typed.cell.Stored src.compressed := by
    have st := (src.typed.stored i (S.count ▸ hi)).2
    rwa [S.typedRows] at st
  have localLoad := ((TeamBudget.Layout.mk (r+1) X a.teamTotals).passes_iff_rational assigned).mp pass |>.1 team.val team.isLt
  rw [S.sparseRows,S.typedRows,S.count]
  exact SparseExterior.programCharge_le schedule image team X w description hw positive localLoad
    S.network S.host S.edgeID S.portID S.order f.host bank (fun c => bank (f.supplied+c)) ((List.range f.count).map (f.row bank))
    S.data S.cables S.installed S.capacity l mem src.layout S.cells S.places S.geometry S.extra S.cellCount S.teamID S.sparseCount
    S.spans S.ordered S.width S.template S.site S.arg S.fields S.shape p d S.publicRoom S.descriptorRoom S.layout S.reports
    S.cursor S.bundleBase S.memory S.reportCount S.digits S.tails S.hidden S.bundles pub src.compressed final S.frameCount stored
    S.body R H B q S.layout.headers (readings reportMem) S.owners S.binding S.bundleInput S.original (originalInputs seed)

end Cells

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockInputVisits.lean
section

/-! # The signed input window at its actual native returns

The report emitter reads the ordered owned cells and the three argument writers
publish their compressed tasks in the private directory. Charging those two
visits together counts each scheduled delivery and original power slot in the
same cell order as the native writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry BorderVNP.FiniteEvaluator.OpenSuffix

private theorem inputTicks_le {c o k r a probes fixed cables cableBound cube bundles bundleCells controlCells global
    bundleSetup controlSetup controlStep controlFinish taskSetup taskStep fr desc sparse reports cells : ℕ}
    (constant : c ≤ fixed)
    (control : o+k ≤ 82*cables+cube+(bundleSetup+16*bundleCells+30*bundles+1)+
      (controlSetup+controlCells*controlStep+1+controlFinish))
    (report : r ≤ reports) (args : a+probes ≤ fr+(taskSetup+controlCells*taskStep+2)+sparse)
    (fragment : fr ≤ 32*desc) (cell : sparse+reports ≤ cells)
    (cableFit : cables ≤ cableBound) (bundleFit : bundleCells ≤ global) (controlFit : controlCells=global) :
    c+(o+(k+(r+a)))+probes ≤ fixed+(bundleSetup+16*global+30*bundles+1+
      (controlSetup+global*controlStep+1+controlFinish+(taskSetup+global*taskStep+2)))+32*desc+
      (82*cableBound+cube)+cells := by
  subst global
  omega

section Inputs

variable {Site E I A P : Type} [Fintype A] [Fintype P] {w r X width p d R H B description : ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {a : CubeArena.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration a.n a.header.d} {team : Fin (r+1)}
    {label : Fin a.cells → Label (a.n+1) a.header.d} {recv : A → Fin a.cells} {incoming : A → ℕ}

set_option quotPrecheck false

local_atom "head" => (pub 0).val
local_atom "weights" => LocalRow.weightLayout a head D.1.val
local_atom "teams" => LocalRow.teamLayout a r
local_atom "owner" => (fun z : Fin a.header.d => assigned (a.ownerBase+z.val))
local_atom "owned" => TeamRows.ownedGroups a.n a.b a.h a.K a.s

/-- The five successive native returns following the completed routing passes. -/
abbrev InputVisits (id : TableEntry a.n a.b a.h a.K a.s → ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  Σ c : Returns (CubeConstants.install id) pub mac s m,
  Σ o : Returns owned pub mac c.val.2.1 c.val.2.2,
  Σ d : Returns SignedPrep.controls pub mac o.val.2.1 o.val.2.2,
  Σ r : Returns prepareCellReports pub mac d.val.2.1 d.val.2.2,
    Returns SignedPrep.arguments pub mac r.val.2.1 r.val.2.2

/-- The physical data and charge at the named input cuts. Naming the family
allows transport from the inverse of the seven-stage execution to an explicit
visited tuple without reindexing individual memory-dependent arrays. -/
def InputVisitCost (id : TableEntry a.n a.b a.h a.K a.s → ℕ)
    (desc : LabelIndex.Layout) (before : ℕ → ℕ) (z axes : ℕ)
    {s m} (x : Returns (signedInputs id owned) pub mac s m)
    (v : InputVisits (a:=a) id pub mac s m) : Prop :=
    let constantsMem := v.1.val.2.2
    let ownedMem := v.2.1.val.2.2
    let reportMem := v.2.2.1.val.2.2
    let argumentMem := v.2.2.2.1.val.2.2
    let args := (argumentVisitsEquiv pub mac v.2.2.2.1.val.2.1 argumentMem).symm v.2.2.2.2
    let host := HostScatter.Layout.fromFrame head (readings ownedMem)
    let pad := Padding.Layout.fromFrame head (readings ownedMem)
    a.ScannerWords head team.val D.1.val owner (readings pub) (readings constantsMem) D.2 →
    LocalReceived a head team.val D owner constantsMem →
    ∀ used : ℕ → ℕ, Padding.TailHeader D.1 owner (Function.Embedding.refl ℕ) team.val pad (readings ownedMem) used
      a.header.blocks a.b a.h a.K a.s →
    host.team=team.val → host.ScheduledCables (readings ownedMem) (a.header.blocks*(a.h*a.b)) D.1 owner →
    host.count ≤ desc.cableCount →
    ∀ L : BorderVNP.FiniteEvaluator.OpenSuffix.Inputs, Ready L head (readings ownedMem) w → L.bundles.cells ≤ a.cells →
    ∀ fr : FragmentDirectoryInput pub argumentMem, fr.layout.host.count ≤ desc.cableCount →
    fr.layout.count ≤ desc.deliveryCount → fr.layout.cells ≤ desc.cells →
    L.control.toLayout.Fields (readings args.1.val.2.2) → L.control.toLayout.Room (readings args.1.val.2.2) w →
    ∀ (src : SparseCallInput pub args.2.1.val.2.2)
      (S : SparseReportSources Site E I P a D label recv incoming assigned team.val description p d R H B
        src fr.layout (readings argumentMem) L.control (readings args.1.val.2.2))
      (q : ReportCursor), PreparedReportInput pub reportMem S.reportRows q description →
      traceCost x.val.1+privateDirectoryTicks pub x.val.2.2 ≤
        (CubeConstants.install id).slots+argumentDirectory a.cells L.bundles.bundles+32*descriptorTicks desc before z axes weights teams+
        (82*desc.cableCount+cubeCoefficient a.n a.b a.h a.K a.s width*(a.alphabet^2+X+1))+cellWork w (2^p+2^d) (R*(H*B)) X

set_option maxHeartbeats 2000000 in
/-- Charge every returning signed input and all private argument probes in its
actual final directory. All layout and delivery conditions refer to the native
cut memories of this return. The next private call may still reject. -/
theorem signedInputs_source_charge (id : TableEntry a.n a.b a.h a.K a.s → ℕ)
    (copies : 1 ≤ a.K) (room : a.ReplayRoom w head)
    (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig a.header.blocks a.b a.K a.h D label recv incoming)
    (positive : 0<a.h*a.b) (alphabet : 0<a.header.d)
    (pass : (TeamBudget.Layout.mk (r+1) X a.teamTotals).Passes assigned)
    (hw : 0<w) (descPositive : 1 ≤ description)
    (desc : LabelIndex.Layout) (before : ℕ → ℕ) (z axes : ℕ)
    {s m} (x : Returns (signedInputs id owned) pub mac s m) :
    InputVisitCost (Site:=Site) (E:=E) (I:=I) (A:=A) (P:=P) (team:=team) (X:=X) (width:=width)
      (p:=p) (d:=d) (R:=R) (H:=H) (B:=B) (description:=description) (label:=label) (recv:=recv)
      (incoming:=incoming) (assigned:=assigned) (D:=D) id desc before z axes x
      ((SignedPrep.inputVisitsEquiv id pub mac owned s m).symm x) := by
  let v := (SignedPrep.inputVisitsEquiv id pub mac owned s m).symm x
  unfold InputVisitCost
  intro constantsMem ownedMem reportMem argumentMem args host pad words views used tails teamID cables hostCount
    L ready bundleCount fr frCables frRows frCells builderFields builderRoom src S q seed
  have constant := constants_charge id v.1.property
  have control := (ownedControls_charge (width:=width) copies room words views schedule image positive alphabet pass used
    tails teamID cables L ready v.2.1.property v.2.2.1.property).1
  have report := report_return_original seed v.2.2.2.1
  have argCost := arguments_source_charge v.2.2.2.2 fr L.control.toLayout ready.controlBase.symm builderFields builderRoom src
  have fragment := fragmentDirectory_le fr.layout (readings argumentMem) desc before z axes weights teams frCables frRows frCells
  have cell := S.charge schedule image hw descPositive pass seed v.2.2.2.2.val.2.2
  have vals := SignedPrep.inputVisitsEquiv_val id pub mac owned v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  change (SignedPrep.inputVisitsEquiv id pub mac owned s m v).val=_ at vals
  rw [show SignedPrep.inputVisitsEquiv id pub mac owned s m v=x from Equiv.apply_symm_apply ..] at vals
  rw [vals]
  simp only [Transmission.cost_append]
  exact inputTicks_le constant control report argCost fragment cell hostCount bundleCount S.cellCount

end Inputs

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedPostSources.lean
section

/-! # Charged subtotal records in the positive branch's actual compact task order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry BorderVNP.FiniteEvaluator.OpenSuffix

variable {Site E I A P : Type} [Fintype P] {w : ℕ}
    {a : CubeArena.Layout} {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {incoming : A → ℕ} {pub : Arg → Word w}
    {assigned : ℕ → ℕ} {r description p d R H B : ℕ} {team : Fin (r+1)}
    {m : Memory w} {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ}
    {l : CellControlRows.Layout} {mem : ℕ → ℕ}
    (S : SparseReportSources Site E I P a D label recv incoming assigned team.val description p d R H B src f bank l mem)

/-- The two tally scans use the published count fields and the original
power slots owned by this team, on its native compact report array. -/
theorem SparseReportSources.finish_sizes :
    S.reportRows.length*(S.layout.gadgets+S.layout.gadgets*S.layout.countWidth) ≤ 2^p+2^d ∧
      teamWeighted S.reportRows ≤ R*(H*B) := by
  let owner := scheduledCellOwner a D label assigned
  let order := SparseExterior.programOrder l mem owner team.val S.cellCount S.teamID S.owners
  have loads := S.geometryCounts owner team.val
  have count := count_public_capacity owner team.val order S.layout (fun c => S.places c.val) S.reportCount S.digits loads.1
  have size : S.reportRows.length=l.before mem l.cells := List.length_ofFn
  have cost := owned_use_le owner team.val (fun c => (S.reports c).bundles) S.original
  have total := report_sum owner team.val order S.reports (fun c => weightedCopies c.bundles)
  change teamWeighted S.reportRows = _ at total
  exact ⟨size ▸ count.trans (Nat.le_add_right ..),total.trans_le cost⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockPublishedFields.lean
section

/-! # The geometry and signed-report words at each owned merge row

The geometry publication supplies the original descriptor, public and
private source sections. Each real report return supplies the two sidecar
counters and concatenated binding records. These words survive the
fragment directory, stable bucket and task-row writes in the fixed arena.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports DiagonalTallyAllocation CellPacket CellSparse
open CellSparse.Packet CellSparse.Packet.Source CellPacket.Supplement.Batch CellPacketGeometry.History.Native

private theorem records_le_words (rs : List Record) : rs.length ≤ (rs.flatMap record).length := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    have pos : 1≤(record x).length := by cases x <;> simp [record]
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

/-- The complete binding records and both counters of the actual sampled
report are still present at the word memory returned by the task builder. -/
theorem supplement_at_builder {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m} {a : SignedTaskArena.Layout} {banks : CellBanks.Layout} {rl : ReportLayout} {cs : List (ReportCell rl)}
    {q : ReportCursor} (alloc : ReportAllocation a.before a.after banks rl cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length)
    {f : FragmentRows.Layout} {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : FragmentRows.SparseEmission a f r.val.2.2 fit cells) (b : TypedTaskBuilder.Layout) (next : Memory w)
    (image : readings next=b.published (readings e.output))
    (low : b.frame+112≤a.fragments.limit) (control : f.control+37≤a.fragments.limit)
    (high : a.before.limit≤b.calls ∧ a.before.limit≤b.tasks) :
    cs[i].SupplementStored ((cs.take i.val).foldl (fun z c => c.after z) q) (readings next) := by
  let c := cs[i]
  let cursor := (cs.take i.val).foldl (fun z c => c.after z) q
  let rows := bindingRows c.bundles (c.localStart cursor)
  have input := report_return_supplement alloc seed r i
  obtain ⟨source,number,length⟩ := input
  have keep (z : ℕ) (hz : a.fragments.limit ≤ z) (top : z<a.before.limit) :
      readings next z=readings r.val.2.2 z := by
    rw [image,TypedTaskBuilder.Layout.published,Function.update_of_ne (by omega : z≠b.frame+90)]
    rw [b.image_outside _ _ le_rfl z (by
      rintro (h|⟨j,_,h⟩|h)
      · change b.tasks≤z ∧ _ at h; omega
      · change z=b.calls+3*j at h; omega
      · omega)]
    exact e.original z (by omega) (.inr hz)
  have mem : c∈cs := List.getElem_mem _
  have num := alloc.number_lt c mem
  have extent := alloc.supplements c mem
  have scaled := Nat.mul_le_mul_right a.before.bound.supplementStride (Nat.succ_le_of_lt num)
  rw [Nat.succ_mul] at scaled
  have srcBase := alloc.supplement
  have stride := alloc.stride
  have ctrBase := alloc.counters
  have srcLo : a.fragments.limit≤a.before.supplement := Nat.le_add_right ..
  have srcEnd : a.before.supplement+a.before.bound.cells*a.before.bound.supplementStride=a.before.counters := rfl
  have ctrEnd : a.before.counters+2*a.before.bound.cells≤a.before.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged]
    omega
  have width : (rows.flatMap record).length ≤ a.before.bound.supplementStride := (binding_words ..).le.trans extent
  change WordsAt (readings next) (rl.supplement+c.number*rl.supplementStride) (rows.flatMap record) ∧
    readings next (rl.counters+2*c.number)=rows.length ∧ readings next (rl.counters+2*c.number+1)=(rows.flatMap record).length
  refine ⟨?_,(keep _ (by omega) (by omega)).trans number,(keep _ (by omega) (by omega)).trans length⟩
  intro j
  have lt := j.isLt
  have dst := keep (rl.supplement+c.number*rl.supplementStride+j.val) (by omega) (by rw [srcBase,stride]; omega)
  exact dst.trans (source j)

/-- The final original descriptor, real private box sources and signed
sidecar words establish a merge row before compression. Only the two
needed scalar words of the original tail and the original chunk sources
are read from the geometry publication. -/
theorem MergeFields.ofPublished {Site : Type} {w table controls i exclusive description : ℕ}
    (o : Owned Site) (m : Memory w) (origin : ℕ → ℕ)
    (geo : CellMemory o.placed o.geometry exclusive origin) (row : o.typed.Stored m table i)
    (ctl : WordsAt (readings m) (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords])
    (endPrefix : o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail)
    (descKept : ∀ j : Fin (CellPacket.descriptors (Supplement.prefixChunks o.placed)).length,
      readings m (o.placed.descriptorBase+j.val)=origin (o.placed.descriptorBase+j.val))
    (pubKept : ∀ j : Fin ((Supplement.prefixParts o.placed).flatMap Part.publicBuffer).length,
      readings m (o.placed.publicBase+j.val)=origin (o.placed.publicBase+j.val))
    (geomKept : ∀ j : Fin (fieldList record o.placed.rows++fieldList vector o.placed.reports).length,
      readings m (o.geometry+j.val)=origin (o.geometry+j.val))
    (tailKept : ∀ j ∈ [1,2], readings m (o.layout.tail+j)=origin (o.layout.tail+j))
    (delivered : ∀ j, Part.original j∈Supplement.prefixParts o.placed →
      Delivered (description:=description) (readings m) (o.placed.slot j) o.placed.headerWidth (o.placed.factors j))
    (bodies : ∀ j, o.placed.headerWidth+(boxBody (o.placed.factors j)).length≤description)
    (sizes : ∀ j, (boxBody (o.placed.factors j)).length<2^o.placed.headerWidth)
    {rl : ReportLayout} (c : ReportCell rl) (cursor : ReportCursor) (saved : c.SupplementStored cursor (readings m))
    (bindings : o.extra=bindingRows c.bundles (c.localStart cursor))
    (supplement : o.layout.supplement=rl.supplement+c.number*rl.supplementStride)
    (counters : o.layout.counters=rl.counters+2*c.number)
    (reports : o.layout.reportWords=(fieldList vector o.placed.reports).length)
    (counterFit : o.layout.counters+1<2^w)
    (separated : exclusive≤o.layout.merged)
    (geometryEnd : o.geometry+(fieldList record o.placed.rows++fieldList vector o.placed.reports).length≤o.layout.supplement)
    (supplementEnd : o.layout.supplement+(o.extra.flatMap record).length<2^w) : MergeFields o table controls i m := by
  have supp : WordsAt (readings m) o.layout.supplement (o.extra.flatMap record) := by
    rw [bindings,supplement]; exact saved.1
  have source := geo.metadata o m descKept pubKept geomKept delivered bodies sizes supp
  have tail := geo.tail
  rw [endPrefix] at tail
  have ptr := (tailKept 1 (by decide)).trans (tail ⟨1,by simp⟩)
  have words := (tailKept 2 (by decide)).trans (tail ⟨2,by simp⟩)
  have count : readings m o.layout.counters=o.extra.length := by rw [bindings,counters]; exact saved.2.1
  have len : readings m (o.layout.counters+1)=(o.extra.flatMap record).length := by rw [bindings,counters]; exact saved.2.2
  have ex := geo.endAddress
  rw [endPrefix] at ex
  have last := tailEnd_of_taskRow m o.placed o.layout o.geometry o.callRow o.extra endPrefix row
  have tailFit := last.symm.trans_lt (m (table+7*i+1)).isLt
  have head := records_le_words o.placed.rows
  have extra := records_le_words o.extra
  simp only [List.length_append,fieldList,List.length_cons] at geometryEnd
  refine ⟨row,ctl,ptr,?_,count,len,reports,endPrefix,source,⟨tailFit,counterFit,?_,?_⟩,Or.inr (ex ▸ separated)⟩
  · rw [reports]; exact words
  · change o.geometry+1+(o.placed.rows.flatMap record).length<2^w; omega
  · change o.placed.rows.length+o.extra.length<2^w; omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedBuilderMergeFields.lean
section

/-! # Reading the original and supplemental packets on a real signed builder return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports DiagonalTallyAllocation CellPacket CellSparse
open CellSparse.Packet CellSparse.Packet.Source CellPacket.Supplement.Batch CellPacketGeometry.History.Native

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : FragmentRows.SparseEmission a f orig fit cells) (l : TypedTaskBuilder.Layout) (next : Memory w)
    (image : readings next=l.published (readings e.output))
    (calls : a.fragments.start≤l.calls) (tasks : a.fragments.start≤l.tasks)

include image calls tasks in
/-- The two stable fragment passes and compact task publisher retain each
original word below the fragment reservation, outside their two control stores. -/
theorem signedBuilder_original {addr : ℕ} (low : addr < a.fragments.start) (root : addr ≠ l.frame+90)
    (control : addr ≠ f.control+29) : readings next addr = readings orig addr := by
  rw [image,task_published_outside]
  · exact e.original addr control (Or.inl low)
  · rintro (h|⟨c,_,rfl⟩|h)
    · omega
    · change l.calls+3*c < a.fragments.start at low
      omega
    · exact root h

/-- The canonical descriptors, public geometry words and delivered opaque
strings survive the fragment emitter, stable bucket, and compact builder.
The final four-word source and the original seven-word row refer to the
same sampled report cursor. -/
theorem signedBuilder_mergeFields {Site : Type} {description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m} {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {cursor : ReportCursor}
    (allocation : ReportAllocation a.before a.after banks rl reports cursor)
    (seed : PreparedReportInput pub m reports cursor description)
    (r : Returns prepareCellReports pub mac s m) (j : Fin reports.length)
    {fit₀ : f.Fits w (readings r.val.2.2)} (emitted : FragmentRows.SparseEmission a f r.val.2.2 fit₀ cells)
    (built : readings next=l.published (readings emitted.output))
    (lowFrame : l.frame+112≤a.fragments.limit) (lowControl : f.control+37≤a.fragments.limit)
    (high : a.before.limit≤l.calls ∧ a.before.limit≤l.tasks)
    {table four i endAddr : ℕ} (o : Owned Site) (geo : CellMemory o.placed o.geometry endAddr (readings r.val.2.2))
    (row : o.typed.Stored next table i)
    (controls : WordsAt (readings next) (four+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords])
    (prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail)
    (pubLow pubHigh : ℕ)
    (range : pubHigh≤a.fragments.start ∧ (l.frame+90<pubLow ∨ pubHigh≤l.frame+90) ∧
      (f.control+29<pubLow ∨ pubHigh≤f.control+29))
    (desc : pubLow≤o.placed.descriptorBase ∧ endAddr≤pubHigh)
    (words : pubLow≤o.placed.publicBase ∧ o.placed.publicBase+((Supplement.prefixParts o.placed).flatMap Part.publicBuffer).length ≤ pubHigh)
    (geom : pubLow≤o.geometry ∧ o.geometry+(fieldList record o.placed.rows++fieldList vector o.placed.reports).length≤pubHigh)
    (delivered : ∀ j, Part.original j∈Supplement.prefixParts o.placed →
      Delivered (description:=description) (readings r.val.2.2) (o.placed.slot j) o.placed.headerWidth (o.placed.factors j))
    (slot : ∀ j, Part.original j∈Supplement.prefixParts o.placed →
      let addr := o.placed.slot j
      addr+description≤a.fragments.start ∧ (l.frame+90<addr ∨ addr+description≤l.frame+90) ∧
        (f.control+29<addr ∨ addr+description≤f.control+29))
    (bodies : ∀ j, o.placed.headerWidth+(boxBody (o.placed.factors j)).length≤description)
    (sizes : ∀ j, (boxBody (o.placed.factors j)).length<2^o.placed.headerWidth)
    (bindings : o.extra=bindingRows reports[j].bundles (reports[j].localStart ((reports.take j.val).foldl (fun z c => c.after z) cursor)))
    (supplement : o.layout.supplement=rl.supplement+reports[j].number*rl.supplementStride)
    (counters : o.layout.counters=rl.counters+2*reports[j].number)
    (reportWords : o.layout.reportWords=(fieldList vector o.placed.reports).length)
    (counterFit : o.layout.counters+1<2^w) (apart : endAddr≤o.layout.merged)
    (suppLo : pubHigh≤o.layout.supplement) (suppHi : o.layout.supplement+(o.extra.flatMap record).length<2^w) :
    MergeFields o table four i next := by
  have after : a.fragments.start ≤ a.before.limit := by
    rw [a.before.footprint]
    have top : a.fragments.start ≤ a.before.start := by
      change a.fragments.start ≤ a.fragments.limit
      rw [a.fragments.footprint]
      omega
    omega
  have fromOutput {addr : ℕ} (below : addr < a.fragments.start) (root : addr ≠ l.frame+90) (control : addr ≠ f.control+29) :
      readings next addr = readings r.val.2.2 addr :=
    signedBuilder_original emitted l next built (after.trans high.1) (after.trans high.2) below root control
  have read (addr : ℕ) (lo : pubLow≤addr) (hi : addr<pubHigh) : readings next addr=readings r.val.2.2 addr :=
    fromOutput (hi.trans_le range.1) (by rcases range.2.1 with h|h <;> omega) (by rcases range.2.2 with h|h <;> omega)
  have last := geo.endAddress
  have ptr := prefixEnd
  have saved := supplement_at_builder allocation seed r j emitted l next built lowFrame lowControl high
  refine MergeFields.ofPublished o next (readings r.val.2.2) geo row controls prefixEnd ?_ ?_ ?_ ?_ ?_
    bodies sizes reports[j] _ saved bindings supplement counters reportWords counterFit apart (geom.2.trans suppLo) suppHi
  · intro d
    exact read _ (desc.1.trans (Nat.le_add_right ..)) (by have := d.isLt; have := desc.2; omega)
  · intro d
    exact read _ (words.1.trans (Nat.le_add_right ..)) (Nat.add_lt_add_left d.isLt _ |>.trans_le words.2)
  · intro d
    exact read _ (geom.1.trans (Nat.le_add_right ..)) (Nat.add_lt_add_left d.isLt _ |>.trans_le geom.2)
  · intro k hk
    have low₀ := desc.1
    have high₀ := desc.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rw [←prefixEnd]
    exact read _ (by omega) (by omega)
  · intro u member b used
    obtain ⟨before,root,control⟩ := slot u member
    have bit := b.isLt
    have eqn := fromOutput (addr := o.placed.slot u+b.val) (by omega) (by rcases root with h|h <;> omega)
      (by rcases control with h|h <;> omega)
    exact eqn.trans (delivered u member b used)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointSparseInputClock.lean
section

/-! # Charging the actual signed arguments of a jointly reachable private call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator BorderVNP.Cube
open Cube.Physical Cube.TeamRowClock Cube.TeamRowSources ScheduleClock DiagonalTallyCellReports
open BorderVNP.FiniteEvaluator.OpenSuffix

set_option maxHeartbeats 2300000
set_option maxRecDepth 4500

variable {teamsPred n w X width publicDepth chunkDepth originalTeams parameters exponent description : ℕ}
    {Site E I A P : Type} [Fintype A] [Fintype P] {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (U : Fin (teamsPred+1) → PinStart SparseExterior.driver n w) (u : Fin (teamsPred+1))
    (localRun : (U u).Prefix id)
    {orig assigned : ℕ → ℕ} {D : LengthDeclaration ar.n ar.header.d}
    {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {recv : A → Fin ar.cells} {incoming : A → ℕ}
    (data : SparseSource id U localRun)
local_atom "pub" => (U u).pub
local_atom "mac" => install SparseExterior.driver n (U u).routines
local_atom "v" => visits id U localRun
local_atom "head" => (pub 0).val
local_atom "weights" => LocalRow.weightLayout ar head D.1.val
local_atom "teams" => LocalRow.teamLayout ar teamsPred
local_atom "owner" => fun z : Fin ar.header.d => assigned (ar.ownerBase+z.val)
local_atom "ownedMem" => (v).owned.val.2.2
local_atom "reportMem" => (v).controls.val.2.2
local_atom "argumentMem" => (v).reports.val.2.2
local_atom "args" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 argumentMem).symm (v).arguments
local_atom "host" => HostScatter.Layout.fromFrame head (readings ownedMem)
local_atom "pad" => Padding.Layout.fromFrame head (readings ownedMem)

/-- Every returning input on this native prefix uses the very same compact
directory and physical sparse rows as its positive continuation. Charge the
installed constants, owned traversal, controls, report choices, task writes
and private probes; later rejection of a local cell is allowed. -/
theorem arguments_source_clock (arena : SignedTaskArena.Layout) (copies : 1 ≤ ar.K) (room : ar.ReplayRoom w head)
    (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig ar.header.blocks ar.b ar.K ar.h D label recv incoming)
    (positive : 0<ar.h*ar.b) (alphabet : 0<ar.header.d)
    (pass : (TeamBudget.Layout.mk (teamsPred+1) X ar.teamTotals).Passes assigned)
    (hw : 0<w) (descPositive : 1 ≤ description)
    (desc : LabelIndex.Layout) (before : ℕ → ℕ) (z axes : ℕ)
    (words : ar.ScannerWords head u.val D.1.val owner (readings pub) (readings (v).constants.val.2.2) D.2)
    (received : LocalReceived ar head u.val D owner (v).constants.val.2.2)
    (used : ℕ → ℕ) (tail : Padding.TailHeader D.1 owner (Function.Embedding.refl ℕ) u.val pad (readings ownedMem) used
      ar.header.blocks ar.b ar.h ar.K ar.s)
    (teamId : (host).team=u.val) (cables : (host).ScheduledCables (readings ownedMem) (ar.header.blocks*(ar.h*ar.b)) D.1 owner)
    (hostCount : (host).count ≤ desc.cableCount)
    (L : Inputs) (ready : Ready L head (readings ownedMem) w) (bundleCount : L.bundles.cells ≤ ar.cells)
    (fr : FragmentDirectoryInput pub argumentMem) (frCables : fr.layout.host.count ≤ desc.cableCount)
    (frRows : fr.layout.count ≤ desc.deliveryCount) (frCells : fr.layout.cells ≤ desc.cells)
    {places : ℕ → CellPacket.Placed Site} {geom : ℕ → ℕ} {extra : ℕ → List CellSparse.Record}
    (roster : ProducedRoster arena L.control (readings (args).1.val.2.2) places geom extra data.source)
    (source : SparseReportSources Site E I P ar D label recv incoming assigned u.val description publicDepth chunkDepth
      originalTeams parameters exponent data.source fr.layout (readings argumentMem) L.control (readings (args).1.val.2.2))
    (q : ReportCursor) (seed : PreparedReportInput pub reportMem source.reportRows q description) :
    let input := afterRoute id U localRun
    traceCost input.val.1+privateDirectoryTicks pub input.val.2.2 ≤
      (CubeConstants.install id).slots+argumentDirectory ar.cells L.bundles.bundles+32*descriptorTicks desc before z axes weights teams+
        (82*desc.cableCount+cubeCoefficient ar.n ar.b ar.h ar.K ar.s width*(ar.alphabet^2+X+1))+
        cellWork w (2^publicDepth+2^chunkDepth) (originalTeams*(parameters*exponent)) X := by
  let x := afterRoute id U localRun
  have h := signedInputs_source_charge (Site:=Site) (E:=E) (I:=I) (P:=P) (team:=u) (width:=width) (p:=publicDepth) (d:=chunkDepth) (R:=originalTeams) (H:=parameters) (B:=exponent) id copies room schedule image
    positive alphabet pass hw descPositive desc before z axes x
  let split := SignedPrep.inputVisitsEquiv id pub mac (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
    (v).routing.val.2.1 (v).routing.val.2.2
  have same : split.symm x = ⟨(v).constants,(v).owned,(v).controls,(v).reports,(v).arguments⟩ :=
    split.symm_apply_apply _
  let cost := InputVisitCost (Site:=Site) (E:=E) (I:=I) (A:=A) (P:=P) (team:=u) (X:=X) (width:=width)
    (p:=publicDepth) (d:=chunkDepth) (R:=originalTeams) (H:=parameters) (B:=exponent) (description:=description)
    (label:=label) (recv:=recv) (incoming:=incoming) (assigned:=assigned) (D:=D) id desc before z axes x
  have observed := Eq.mp (congrArg cost same) h
  exact observed words received used tail teamId cables hostCount L ready bundleCount fr frCables frRows frCells
    roster.fields roster.room data.source source q seed

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPinnedArgumentWindowData.lean
section

/-! # A public schedule and the charge of every sparse source reached on it -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM BorderVNP.Cube Physical ScheduleClock DiagonalTallyCellReports CellDispatch

/-- The owner table is chosen at the end of the true public schedule. A
report may be submitted afterwards on that table; its chronological
argument trace and all private directory probes fit the same allowance. -/
structure PublishedArgumentWindow {teams n w : ℕ} {A : Type} [Fintype A]
    (a : SignedTaskArena.Layout) (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {u : Fin (teams+1)} (p : (U u).Prefix id)
    (decl : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d) (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
    (X description wp wd copies parameters expBits : ℕ) (fr : FragmentRows.Layout) (ctrl : CellControlRows.Layout)
    (emitted : ℕ → ℕ) (budget : ℕ) where
  /-- Grouping input read from the original public interval return. -/
  profile : ℕ → ℕ
  /-- Word image after the native greedy allocation. -/
  assigned : ℕ → ℕ
  /-- The owner table was written by the selected greedy program. -/
  scheduled : GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube ((U u).pub 0).val decl.1.val)
    (LocalRow.teamLayout a.cube teams) profile assigned
  /-- Underlying network labels and delivered widths for those very weights. -/
  image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube ((U u).pub 0).val decl.1.val)
    profile a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv incoming
  /-- The actual local and joint group guards on the elected word image. -/
  pass : (TeamBudget.Layout.mk (teams+1) X a.cube.teamTotals).Passes assigned
  /-- A source on the elected table determines a bound for the original
  native prefix, including probes in the issued private directory. -/
  charge : let pub := (U u).pub
    let V := visits id U p
    let input := afterRoute id U p
    ∀ (Site E I P : Type) [Fintype P] (native : SparseSource id U p)
      (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned u.val description wp wd copies
        parameters expBits native.source fr (readings V.reports.val.2.2) ctrl emitted),
      ProducedRoster a ctrl emitted S.places S.geometry S.extra native.source →
      ∀ cursor : ReportCursor, PreparedReportInput pub V.controls.val.2.2 S.reportRows cursor description →
      traceCost input.val.1+privateDirectoryTicks pub input.val.2.2 ≤ budget

/-- Identify the native fragment and emitter memory once, before choosing
the existential report source. This preserves both chosen schedule images. -/
theorem PublishedArgumentWindow.of_emitted {teams n w : ℕ} {A : Type} [Fintype A] (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) (u : Fin (teams+1)) (p : (U u).Prefix id)
    (decl : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d) (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
    (X description wp wd copies parameters expBits : ℕ) (ctrl : CellControlRows.Layout)
    (emitted current : ℕ → ℕ) (budget : ℕ) (same : emitted=current)
    (fr : FragmentDirectoryInput (U u).pub (visits id U p).reports.val.2.2)
    (profile assigned : ℕ → ℕ)
    (schedule : GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube ((U u).pub 0).val decl.1.val)
      (LocalRow.teamLayout a.cube teams) profile assigned)
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube ((U u).pub 0).val decl.1.val)
      profile a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv incoming)
    (pass : (TeamBudget.Layout.mk (teams+1) X a.cube.teamTotals).Passes assigned)
    (charge : ∀ (Site E I P : Type) [Fintype P] (native : SparseSource id U p)
        (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned u.val description wp wd copies
          parameters expBits native.source fr.layout (readings (visits id U p).reports.val.2.2) ctrl current),
        ProducedRoster a ctrl current S.places S.geometry S.extra native.source →
        ∀ cursor : ReportCursor, PreparedReportInput (U u).pub (visits id U p).controls.val.2.2 S.reportRows cursor description →
        traceCost (afterRoute id U p).val.1+privateDirectoryTicks (U u).pub (afterRoute id U p).val.2.2 ≤ budget) :
    ∃ window : PublishedArgumentWindow a id U (u:=u) p decl label recv incoming X description wp wd copies parameters expBits
      (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (visits id U p).reports.val.2.2)) ctrl emitted budget,
      window.profile=profile ∧ window.assigned=assigned := by
  have found : ∃ window : PublishedArgumentWindow a id U (u:=u) p decl label recv incoming X description wp wd copies parameters
      expBits fr.layout ctrl current budget, window.profile=profile ∧ window.assigned=assigned :=
    ⟨⟨profile,assigned,schedule,image,pass,charge⟩,rfl,rfl⟩
  rw [fr.loaded,←same] at found
  exact found

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSparseReportSources.lean
section

/-! # The actual signed fragment rows in the native report and cell clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SparseExterior TypedTaskBuilder Diagonal.ExternalSew.Fragments

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
set_option quotPrecheck false
local_atom "R" => a.controlRows team frame offsets ctl live ports
local_atom "raw" => readings e.output
local_atom "num" => (R).before (readings e.output) (R).cells
local_atom "idx" => globalCell (R).toLayout (readings e.output)
variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
    SparseCell a f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (a.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)
local_atom "owned" => e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

include ownerOrder in
/-- Read the occupied source stream, packet width, sorted intervals and sampled tail on the
unique compact row of a global cell. The tail can contain any guess that reached the writer. -/
theorem SparseEmission.reportFields (length : Fin a.cube.cells → ℕ)
    (counts : ∀ i, (rows i).tail.length=length (rows i).number)
    (c : Fin a.cube.cells) (mine : (R).owner raw c.val=(R).team) :
    let z := (owned c.val).field
    z.spans=spans (f.stream (readings orig)) data c.val ∧ Ordered z.width 0 z.spans ∧ z.width<2^w ∧ z.tail.length=length c := by
  let i : Fin num := ⟨(R).before raw c.val,(R).toLayout.before_strict raw c.isLt mine⟩
  have found : idx i.val=c.val := global_at (R).toLayout raw c.isLt mine
  have number : (rows i).number=c := Fin.ext ((ownerOrder i).trans found)
  have cellRow := e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows i
  rw [found] at cellRow
  dsimp only
  rw [cellRow]
  refine ⟨?_,(rows i).ordered,((orig (f.supplied+(rows i).number.val)).isLt),?_⟩
  · change spans _ _ (rows i).number.val=_
    rw [number]
  · exact (counts i).trans (congrArg length number)

end RoutingISA.FragmentRows

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry FragmentRows TypedTaskBuilder CellDispatch

variable {Site E I P A : Type} [Fintype P] [Fintype A] {w n : ℕ}
    {arena : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {ncells : arena.fragments.cells=f.cells}
    (e : SparseEmission arena f orig fit ncells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    (rows : (i : Fin ((arena.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) arena.cube.cells)) →
       SparseCell arena f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (arena.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)
    (pub : Arg → Word w) (built : Memory w)
    (places : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
set_option quotPrecheck false
local_atom "a" => arena.cube
local_atom "rows₀" => arena.controlRows team frame offsets ctl live ports
local_atom "mem" => readings e.output
local_atom "bank" => readings orig
local_atom "cells" => e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

variable {p d R H B description : ℕ}
    (D : LengthDeclaration arena.cube.n arena.cube.header.d)
    (label : Fin arena.cube.cells → Label (arena.cube.n+1) arena.cube.header.d)
    (recv : A → Fin arena.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
local_atom "owner" => scheduledCellOwner arena.cube D label assigned

include ownerOrder in
set_option maxHeartbeats 1800000 in
/-- The returning fragment emitter and actual seven-word sparse producer supply all
cell counts, clocks' indexed source arrays, report widths and sorted spans. The
remaining inputs are the selected network's crossing and delivery bounds, its
public count fields, and the native scanner's occupied binding and bundle rows. -/
noncomputable def SparseReportSources.ofEmitted
    (src : SparseCallInput pub built) (roster : ProducedRoster arena rows₀ mem places geom extra src)
    (fp : (pub 0).val=frame) (image : readings built=(rows₀).toLayout.published mem)
    (ownedRows : src.owned=fun j => cells (globalCell (rows₀).toLayout mem j))
    (typed : src.tasks=fun j => (SparseExterior.supplementalRow rows₀ mem src.layout cells places geom extra j).typed)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin arena.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port f.host bank)
    (located : RowLocations ((List.range f.count).map (f.row bank)) (Fin.val : Fin arena.cube.cells → ℕ) recv incoming)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ arena.cube.header.blocks*(arena.cube.h*arena.cube.b))
    (template : LiveWords.Template E I Site ns (arena.cube.cells+1)) (site : Fin ns → Fin (arena.cube.cells+1)) (arg : E → ℕ) (emit : Fin ns → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (template.directory site arg emit))
    (pubRoom : (arena.cube.cells+1)+template.atoms.length+(arena.cube.cells+1) ≤ 2^p)
    (descRoom : (arena.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(arena.cube.cells+1) ≤ 2^d)
    (L : ReportLayout) (rs : Fin arena.cube.cells → ReportCell L) (cursor : Fin arena.cube.cells → LocalReportCursor)
    (base : Fin arena.cube.cells → ℕ) (source : Fin arena.cube.cells → ℕ → ℕ)
    (rowTail : ∀ j, (rows j).tail.length=(rs (rows j).number).tailWidth)
    (counts : ∀ c : Fin arena.cube.cells, (places c.val).reports.length=L.gadgets)
    (digits : ∀ c : Fin arena.cube.cells, ∀ g ∈ (places c.val).reports, g.length=L.countWidth)
    (hidden : BitDelivery (fun j : (c : Fin arena.cube.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (sent : BitDelivery (fun j : (c : Fin arena.cube.cells) × Fin (rs c).bundles.length => j.1) (fun _ => description) recv incoming)
    (body : ∀ c < (rows₀).cells, (rows₀).owner mem c=(rows₀).team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description)
    (owners : ∀ c : Fin arena.cube.cells, (rows₀).owner mem c.val=owner c)
    (bind : ∀ c, owner c=team → extra c.val=bindingRows (rs c).bundles (cursor c))
    (bundles : ∀ c, owner c=team → bundleInputs w L description (rs c).bundles (cursor c) (base c) (source c))
    (marked : ((c : {c : Fin arena.cube.cells // owner c=team}) × UsePositions (rs c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) :
    SparseReportSources Site E I P a D label recv incoming assigned team description p d R H B src f bank rows₀ mem := by
  have reads (c : Fin arena.cube.cells) (hc : owner c=team) := e.reportFields rows ownerOrder (fun j => (rs j).tailWidth) rowTail c
    ((owners c).trans hc)
  have ownerTable := roster.compressed pub built arena rows₀ mem places geom extra fp image rfl le_rfl
  have countFit : src.layout.count=(rows₀).before mem (rows₀).cells := by rw [roster.layout]; exact roster.count
  exact ⟨z,bits,N,host,ne,np,nc,edge,port,ord,cables,located,pairBound,cells,places,geom,extra,rfl,rfl,roster.count,countFit,
    data,fun c h => (reads c h).1,fun c h => (reads c h).2.1,fun c h => (reads c h).2.2.1,
    ns,template,site,arg,emit,shape,pubRoom,descRoom,L,rs,cursor,base,source,counts,digits,fun c h => (reads c h).2.2.2,
    hidden,sent,congrArg CellDispatch.Frame.count ownerTable.frame,body,owners,bind,bundles,marked,ownedRows,typed⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedMeasuredField.lean
section

/-! # Measured native fields of an arbitrary owned signed call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SparseExterior TypedTaskBuilder Diagonal.ExternalSew.Fragments

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
set_option quotPrecheck false
local_atom "R" => a.controlRows team frame offsets ctl live ports
local_atom "raw" => readings e.output
local_atom "num" => (R).before (readings e.output) (R).cells
local_atom "idx" => globalCell (R).toLayout (readings e.output)
variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
    SparseCell a f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (a.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)
local_atom "owned" => e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

include ownerOrder in
/-- At each true global owned cell the physical compressed field reads the
scanner's supplied-width scalar and the actual selected report tail. Each
span has a positive bit extent before any private generator has run. -/
theorem SparseEmission.measuredField (c : Fin a.cube.cells) (mine : (R).owner raw c.val=(R).team) :
    ∃ i : Fin num, (rows i).number=c ∧
    let field := (owned c.val).field
    field.width=readings orig (f.supplied+c.val) ∧ field.tail=(rows i).tail ∧
      Ordered field.width 0 field.spans ∧ ∀ span∈field.spans, 0<span.bits.length := by
  let i : Fin num := ⟨(R).before raw c.val,(R).toLayout.before_strict raw c.isLt mine⟩
  have found : idx i.val=c.val := global_at (R).toLayout raw c.isLt mine
  have number : (rows i).number=c := Fin.ext ((ownerOrder i).trans found)
  have cellRow := e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows i
  rw [found] at cellRow
  refine ⟨i,number,?_⟩
  dsimp only
  rw [cellRow]
  refine ⟨?_,rfl,(rows i).ordered,fun s hs => stream_positive _ _ _ _ _ _ _ hs⟩
  change readings orig (f.supplied+(rows i).number.val)=_
  rw [number]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSparsePreparedReports.lean
section

/-! # The charged report scanner on the selected global source-cell order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA
open private redecode redecodeCell from OAI.Computability.BorderVNP.PackedGridPaddingBudget

/-- Changing the sampled digits of a report assignment preserves every input
condition at the scanner entry, even when the new digits will fail in the cell. -/
theorem PreparedReportInput.of_same {w description : ℕ} {L : ReportLayout} {pub : Arg → Word w}
    {m : Memory w} {cs ds : List (ReportCell L)} {q : ReportCursor}
    (seed : PreparedReportInput pub m cs q description) (same : eraseReportBits cs=eraseReportBits ds) :
    PreparedReportInput pub m ds q description := by
  have count : cs.length=ds.length := by
    simpa only [eraseReportBits,tapeCells_length] using congrArg List.length same
  refine ⟨seed.framePointer,seed.first,count ▸ seed.seeded,seed.frameRoom,seed.controlRoom,count ▸ seed.headerRoom,
    seed.rawRoom,?_⟩
  intro tape
  have words : tapeCells tape 0 cs=tapeCells tape 0 ds := by
    simpa only [eraseReportBits,redecode] using congrArg (tapeCells tape 0) same
  exact words ▸ seed.inputs tape

/-- The erasure used by the native report scanner ignores an independently
chosen input tape and offset at every cell of the selected list. -/
theorem eraseReportBits_localTapes {α : Type*} {L : ReportLayout} (indices : List α) (source : α → ReportCell L)
    (tape : α → ℕ → Bool) (start : α → ℕ) :
    eraseReportBits (indices.map fun i => (source i).withTape (tape i) (start i)) =
      eraseReportBits (indices.map source) := by
  have aux (p : ℕ) : tapeCells (fun _ => false) p (indices.map fun i => (source i).withTape (tape i) (start i)) =
      tapeCells (fun _ => false) p (indices.map source) := by
    induction indices generalizing p with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons,tapeCells,redecodeCell,ReportCell.withTape_tailWidth,ih]
  exact aux 0

end DiagonalTallyCellReports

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

/-- Read the arrays of the same sparse submission after transporting its
existential witness across a reached prefix. The native scanner's rows retain
both their candidate values and their original allocation shapes. -/
structure SparseReportSources.LocalReadback (geometry : ℕ → ℕ) (places : ℕ → CellPacket.Placed Site)
    (extra : ℕ → List CellSparse.Record) (submitted : ℕ → SparseExterior.Owned) {layout : ReportLayout}
    (atCell : Fin a.cells → ReportCell layout) (original sampled : List (ReportCell layout)) : Prop where
  /-- The selected scanner's native count and use field layout. -/
  layoutEq : S.layout=layout
  /-- Global placed sparse packets, before compaction by owner. -/
  placedEq : S.places=places
  /-- Addresses of the original public geometry. -/
  geometryEq : S.geometry=geometry
  /-- Exact emitted supplemental records. -/
  extraEq : S.extra=extra
  /-- Raw physical field proposal at every owned global ordinal. -/
  cellsEq : S.cells=submitted
  /-- All sampled report digits on the underlying uncompressed cell array. -/
  reportsEq : HEq S.reports atCell
  /-- The local scanner enumerates the same candidate sequence as the typed packets. -/
  sampledEq : HEq (S.reportRows (team:=team)) sampled
  /-- The original report allocation is valid on this exact selected array. -/
  same : HEq (eraseReportBits original) (eraseReportBits (S.reportRows (team:=team)))

/-- The charged scanner sees the increasing global-cell list produced by its
actual owner scan. Only the entries retained in this team enter the list. -/
theorem SparseReportSources.reportRows_scan (atCell : ℕ → ReportCell S.layout) (who : ℕ → ℕ)
    (names : ∀ c : Fin a.cells, who c.val=owner c)
    (rows : ∀ c, owner c=team.val → S.reports c=atCell c.val) :
    S.reportRows=((List.range a.cells).filter (fun c => decide (who c=team.val))).map atCell := by
  let ord := SparseExterior.programOrder l mem owner team.val S.cellCount S.teamID S.owners
  let ids := List.ofFn fun i : Fin (l.before mem l.cells) => globalCell l.toLayout mem i.val
  have same : S.reportRows=ids.map atCell := by
    simp only [SparseReportSources.reportRows,ids,List.map_ofFn,Function.comp_def]
    apply congrArg List.ofFn
    funext i
    exact (rows (ord i).val (ord i).property).trans (congrArg atCell
      (SparseExterior.programOrder_val l mem owner team.val S.cellCount S.teamID S.owners i))
  apply same.trans
  apply congrArg (List.map atCell)
  apply (globalCell_prefix l.toLayout mem l.cells le_rfl).trans
  rw [S.cellCount]
  apply List.filter_congr
  intro c hc
  have bound : c<a.cells := List.mem_range.mp hc
  rw [S.teamID,show l.owner mem c=who c from (S.owners ⟨c,bound⟩).trans (names ⟨c,bound⟩).symm]

/-- If the cell list of the charged native scan is a sampled version of the
returned physical source list, it uses that source's actual scanner input. -/
theorem SparseReportSources.preparedReports {buf : Memory w} {q : ReportCursor}
    (source : ℕ → ReportCell S.layout) (who : ℕ → ℕ) (names : ∀ c : Fin a.cells, who c.val=owner c)
    (cs : List (ReportCell S.layout)) (seed : PreparedReportInput pub buf cs q description)
    (picked : ∀ c, owner c=team.val → S.reports c=source c.val)
    (same : eraseReportBits cs=eraseReportBits (((List.range a.cells).filter (fun c => decide (who c=team.val))).map source)) :
    PreparedReportInput pub buf S.reportRows q description := by
  apply seed.of_same
  rw [S.reportRows_scan source who names picked]
  exact same

/-- On a genuine sampled cell list the four controls and all its candidate-
dependent inputs are those of the source scan, in its original global order. -/
theorem SparseReportSources.preparedAtLocalTapes {buf : Memory w} {q : ReportCursor}
    (source : ℕ → ReportCell S.layout) (who : ℕ → ℕ) (names : ∀ c : Fin a.cells, who c.val=owner c)
    (seed : PreparedReportInput pub buf (((List.range a.cells).filter (fun c => decide (who c=team.val))).map source) q description)
    (tape : ℕ → ℕ → Bool) (start : ℕ → ℕ)
    (picked : ∀ c, owner c=team.val → S.reports c=(source c.val).withTape (tape c.val) (start c.val)) :
    PreparedReportInput pub buf S.reportRows q description := by
  exact S.preparedReports (fun i => (source i).withTape (tape i) (start i)) who names _ seed picked
    (eraseReportBits_localTapes _ source tape start).symm

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalScheduledEmissionOwners.lean
section

/-! # Owners on the actual sparse emitter after the public greedy schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment RoutingISA.LocalRow

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local_atom "head" => (pub 0).val
local_atom "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local_atom "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local_atom "cols" => a.controlRows team head offsets ctl live ports


variable {r : ℕ} {A : Type} [Fintype A]
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    {group : Fin a.cube.header.d → Fin (r+1)}
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
local_atom "choiceOwners" => greedyOwner r a.cube.b a.cube.s label recv incoming

/-- Pass directly from the actual public schedule and the observed returned
ownership to the original global rows of this particular sparse emitter.
The two scheduler memories enter only through their certified owner words. -/
theorem Visits.scheduledOwners_at_emission
    {family : TeamRows.Returns (Fin (r+1)) a.cube w} {rowBits : Symbols a.cube.header.d → List Bool}
    {assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) choiceOwners}
    (observed : ObservedOwned a.cube decl group family choiceOwners rowBits assignment)
    {prof assigned : ℕ → ℕ}
    (schedule : GroupWeights.ScheduleResult (weightLayout a.cube head decl.1.val) (teamLayout a.cube r) prof assigned)
    (image : GroupWeights.PhysicalImage (weightLayout a.cube head decl.1.val) prof a.cube.header.blocks
      a.cube.b a.cube.K a.cube.h decl label recv incoming)
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl decl.1) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (source : ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(group (label c decl.1)).val) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=ScheduleClock.scheduledCellOwner a.cube decl label assigned c := by
  let who (i : ℕ) := if h : i<a.cube.cells then (group (label ⟨i,h⟩ decl.1)).val else 0
  have real := V.owners_at_emission a owner header decl.1 room position ready seed alloc e ptr who
    (fun c => (source c).trans (by simp only [who,dite_eq_left c.isLt]))
  have legal : passesLengths a.cube.b a.cube.s assignment.1 decl := (passesLengths_iff ..).mpr observed.observed.1.symm
  intro c
  have selected := (greedyOwner_stored schedule assignment.1 legal label recv incoming image (label c decl.1)).trans
    (congrArg (fun h => (h (label c decl.1)).val) observed.allocation)
  have localOwner := real c
  simp only [who,dite_eq_left c.isLt] at localOwner
  exact localOwner.trans selected.symm

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.GeometryGateCeiling
import OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation
import OAI.Computability.BorderVNP.CubeTeamRawDeclaration
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites

-- OAI/Computability/BorderVNP/DiagonalTallySignedHeaderRoom.lean
section

/-! # Addresses of all original signed header reads in the physical startup arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open DiagonalTallyRAM DiagonalTallyAllocation DiagonalResidueRAM

variable {reserve axes groups cap width w : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)

/-- The subtotal array begins after the positive bit, padded profile and the
actual upper-triangle spelling of the declaration. -/
def rawAddress (A : StartupArena) (reserve axes groups cap : ℕ) : ℕ :=
  A.broadcastBase+1+reserve+Cube.DeclarationBits.length axes groups cap

local notation "raw" => rawAddress A reserve axes groups cap

/-- The last subtotal bit is strictly before the first private pin position.
The sparse signed program may therefore replay the same bits through every
choice of pins and every later cell preparation. -/
theorem rawAddress_room (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width) :
    A.frame+112 ≤ raw ∧ raw+l.cube.teams*l.dim*width=A.ibase ∧ A.ibase ≤ A.next := by
  refine ⟨?_,?_,?_⟩
  · unfold rawAddress StartupArena.broadcastBase StartupArena.dense; omega
  · rw [StartupArena.ibase,exactWidth]
    unfold rawAddress PositiveFields.width; omega
  · unfold StartupArena.next StartupArena.hbase; omega

/-- The chosen fixed address and physical word ceiling suffice for every numerical
room condition of the genuine parsed-claim suffix, for all legal operand counts. -/
theorem finishSeedRoom {u v k : ℕ}
    (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
    (placement : A.next ≤ l.cube.header.header) (endFit : l.endAddress w u v k<2^w) :
    A.frame+101<l.after.start ∧ A.frame+45 ≤ raw ∧ raw+l.cube.teams*l.dim*width ≤ l.after.start ∧
    l.after.localBase+l.dim+l.cube.teams*l.dim+l.dim+l.dim+1+l.dim*w<2^w ∧
    l.dim<2^w ∧ l.after.localBase<2^w ∧ raw<2^w := by
  obtain ⟨low,last,pins⟩ := rawAddress_room l A exactWidth
  have high := (l.reader_bounds A 0 A.frame 0 0 placement).2.2.2.2.2.2.2.2.2.2.2.2
  have lower : l.after.start ≤ l.after.localBase := by
    have fresh : l.after.start ≤ l.after.fresh := by rw [l.after.footprint]; omega
    exact fresh.trans (Nat.le_add_right ..)
  unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits at endFit
  omega

/-- All header-seed reads are on the low side of every later public workspace. -/
theorem seedRead_before_pins {x : ℕ}
    (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
    (read : headerSeedRead A.frame raw (l.cube.teams*l.dim*width) x) : x<A.ibase := by
  obtain ⟨low,last,_⟩ := rawAddress_room l A exactWidth
  exact headerSeedRead_below read (by omega) last.le

/-- The private pin choice affects only the row and column banks after the
subtotal bit interval, including the saved pin position for every physical lane. -/
theorem HeaderSeed.afterPins {pub : Arg → Word w} {team : ℕ} {m : Memory w} {pins : Pins.Layout}
    (chosen : ℕ → Bool) (seed : HeaderSeed l p pub raw team m)
    (frame : (pub 0).val=A.frame) (ibase : pins.ibase=A.ibase) (hbase : pins.hbase=A.hbase)
    (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width) :
    HeaderSeed l p pub raw team (Pins.preparedMemory pins chosen m pins.count) := by
  apply seed.transfer
  intro x read
  have before := seedRead_before_pins l A exactWidth (frame ▸ read)
  apply Pins.preparedMemory_other
  · intro i _; rw [ibase]; omega
  · intro i _ _; rw [hbase]; unfold StartupArena.hbase; omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallySignedHeaderReplay.lean
section

/-! # Retaining the parsed subtotal array through real cell argument preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Cube
open DiagonalTallyCellReports DiagonalTallyAllocation FiniteEvaluator CellPacket.Supplement.Batch

variable {w reserve axes groups cap width : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
variable (pub : Arg → Word w) (team : ℕ) (frame : (pub 0).val=A.frame)
variable (size : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
local notation "raw" => rawAddress A reserve axes groups cap
local notation "seed" => HeaderSeed l p pub raw team

include frame size

/-- The four physical open stages retain the parsed tally from the output of the
owned vertex scan. Their only earlier write is the count of the compact cell list. -/
theorem HeaderSeed.afterControls (H : OpenSuffix.Inputs) {mac : TeamOpcode.Macros w 8} {r m es t mt}
    (old : seed m) (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (run : Runs pub mac OpenSuffix.code r m es t mt)
    (host : let h := HostScatter.Layout.fromFrame (pub 0).val (readings m)
      ∀ i < h.count,∀ side,h.Owned (readings m) i side → A.next ≤ h.dest (readings m) i side)
    (tables : OpenSuffix.AfterDeck H A.next) : seed mt := by
  apply old.transfer
  intro x hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  rw [frame] at hx
  exact ReaderKept.afterControls_word H ready run A.next x ((seedRead_before_pins l A size hx).trans_le next)
    (frame ▸ headerSeedRead_other hx lower (j:=90) (by decide) (by decide)) host tables

/-- Realized dynamic cell reports retain the common subtotal words and boot
addresses while they publish the new sparse descriptor count. -/
theorem HeaderSeed.afterReports {banks : CellBanks.Layout} {layout : ReportLayout} {cs : List (ReportCell layout)}
    {q : ReportCursor} {m mt : Memory w} (old : seed m) (alloc : ReportAllocation l.before l.after banks layout cs q)
    (image : readings mt=applyWrites (readings m) (prepareWrites cs q)) (head : layout.frame=A.frame)
    (placed : A.next ≤ banks.bankStart) : seed mt := by
  apply old.transfer
  intro x hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  rw [frame] at hx
  exact ReaderKept.afterReports_word alloc image x ((seedRead_before_pins l A size hx).trans_le (next.trans placed))
    (head ▸ headerSeedRead_other hx lower (j:=35) (by decide) (by decide))

/-- The complete executed argument preparation and private calls retain the
signed boot words and the originally transmitted claim. No report address is
inferred from the sparse exterior subsequently passed to the private cell. -/
theorem HeaderSeed.afterArguments {before emitted bucketed tasksAt encoded : Memory w} (old : seed before)
    (frags : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {payload : Fin b.rows → Fin 3 → ℕ} {afterEmit afterBucket : Bank w}
    (emit : readings emitted=frags.image (readings before))
    (bucket : FragmentBucket.Result b tag payload (.ofWords afterEmit emitted) (.ofWords afterBucket bucketed))
    (fragments : A.next ≤ frags.control ∧ A.next ≤ frags.quads ∧ A.next ≤ b.pairs ∧ A.next ≤ b.triples ∧ A.next ≤ b.cursors)
    {Site : Type} (rows : CellControlRows.Layout) (packet : ℕ → CellPacket.Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings bucketed) w)
    (taskImage : readings tasksAt=rows.toLayout.published (readings bucketed))
    (span : ∀ c < rows.cells, readings bucketed (rows.sorted+rows.padded+(rows.stops+c))-
      readings bucketed (rows.sorted+rows.padded+c)-1=3*((packet c).parts.length+3))
    (head : rows.frame=A.frame)
    (tasks : A.next ≤ rows.calls ∧ A.next ≤ rows.tasks ∧ A.next ≤ rows.sorted ∧ A.next ≤ rows.merged)
    (ext : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (exterior : A.next ≤ ext.compact ∧ A.next ≤ ext.tasks ∧ A.next ≤ ext.counts)
    (typed : ℕ → TypedBatch.Task) (ar : rows.toLayout.Arenas (readings bucketed) w typed)
    {mac : TeamOpcode.Macros w 8} :
    let expanded := produced rows (readings bucketed) packet geom extra
    let count := rows.before (readings bucketed) rows.cells
    let patched := written tasksAt (fun i => (expanded i).cell) count
    readings encoded=SparseExterior.written ext owned (readings patched) ext.count →
      ∀ {s es t final}, Runs pub mac callOwnedCells s (TypedBatch.written encoded typed count) es t final →
        seed final := by
  intro expanded count patched compact s es t final calls
  apply old.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  have low := (seedRead_before_pins l A size hx).trans_le next
  have apart := headerSeedRead_other hx lower (j:=90) (by decide) (by decide)
  exact (ReaderKept.afterTypedCalls_word rows.toLayout (readings bucketed) ar calls x (low.trans_le tasks.1)).trans
    ((ReaderKept.afterSparse_word ext owned compact A.next x low exterior).trans
      ((ReaderKept.afterSupplement_word rows bucketed tasksAt packet geom extra room taskImage span A.next x low
        (head ▸ apart) tasks).trans (ReaderKept.afterFragments_word frags b emit bucket A.next x low fragments)))

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeOpenRoom.lean
section

/-! # Word bounds for the signed bundle and cell-control writers

The cable offset and live-port arrays occupy the geometry region. The host
directory precedes the receiving-cell banks. After the immutable cube deck and
fragment workspace, the report allocation reserves the two compact header
tables followed by the bundle ranges and payloads. This order also proves the
non-aliasing premises for the native writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing DiagonalTallyAllocation

variable {t : Layout} {frame offsets control live ports bundles width w : ℕ}

/-- Address placements and size ceilings for one reached public geometry. -/
structure Layout.OpenRoom (t : Layout) (frame offsets control live ports bundles width w : ℕ) : Prop where
  primary : frame+112 ≤ t.cube.hostDirectory
  offsetsLow : frame+112 ≤ offsets
  offsetsEnd : offsets+2*t.cube.cables+t.cube.cells ≤ t.cube.cellBank
  liveLow : frame+112 ≤ live
  liveEnd : live+2*ports+t.cube.cells ≤ t.cube.cellBank
  controlEnd : control+37 ≤ t.cube.header.header
  payloadEnd : t.p.bundlePayload+width ≤ t.cube.header.header
  rankEnd : t.p.bundleInverse+width ≤ t.cube.header.header
  markers : t.cube.cells+6*bundles+t.cube.cells ≤ width
  cells : t.cube.cells ≤ t.p.report.cells
  bundles : bundles ≤ t.p.report.bundles
  top : t.before.limit < 2^w

/-- The secondary header and full native host directory precede the receiving
banks, which in turn precede the signed report controls. -/
theorem Layout.open_table_order (t : Layout) :
    t.cube.header.header ≤ t.cube.cellBank ∧ t.cube.hostDirectory+2*t.cube.cells ≤ t.cube.cellBank ∧
    t.cube.cellBank ≤ t.before.start := by
  have pairBank : t.cube.pairBase ≤ t.cube.cellBank := Nat.le_add_right ..
  have header := t.cube.group_order.1.trans t.cube.separated.2.2.2.1
  have records : t.cube.records ≤ t.cube.pairBase := by
    dsimp only [CubeArena.Layout.pairBase,TableLayout.reserveEnd]
    omega
  have deck : t.cube.stop ≤ CubeConstants.arenaEnd t.cube.stop t.id := by
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  exact ⟨header.trans pairBank,records.trans pairBank,
    t.cube.separated.2.2.2.2.2.trans (deck.trans t.constants_le_before)⟩

private theorem before_order (a : BeforeTasks) :
    a.start ≤ a.supplement ∧ a.supplement+a.bound.supplementStride*a.bound.cells=a.counters ∧
    a.counters+2*a.bound.cells=a.merged ∧ a.merged+a.bound.cells=a.four ∧
    a.four+4*a.bound.cells=a.six ∧ a.six+6*a.bound.cells=a.ranges ∧
    a.ranges+2*a.bound.cells=a.bundleTable ∧ a.bundleTable+6*a.bound.bundles=a.limit := by
  refine ⟨Nat.le_add_right ..,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [BeforeTasks.counters,Nat.mul_comm a.bound.cells a.bound.supplementStride]

section

variable (room : t.OpenRoom frame offsets control live ports bundles width w)
include room

/-- The two input sort banks lie below both compacted output arrays, whose
full length-only capacity fits in the machine address width. -/
theorem Layout.OpenRoom.bundle_fit : (t.bundleLayout frame control bundles).Fits w width := by
  obtain ⟨hdr,bank,start⟩ := t.open_table_order
  obtain ⟨sp,ct,mg,four,six,ranges,rows,last⟩ := before_order t.before
  have cell : t.cube.cells ≤ t.before.bound.cells := room.cells
  have bundle : bundles ≤ t.before.bound.bundles := room.bundles
  have primary := room.primary
  have controlEnd := room.controlEnd
  have payloadEnd := room.payloadEnd
  have rankEnd := room.rankEnd
  have top := room.top
  constructor
  · change frame+92 < 2^w; omega
  · change control+21 < 2^w; omega
  · exact room.markers
  · change t.p.bundlePayload+width < 2^w; omega
  · change t.p.bundleInverse+width < 2^w; omega
  · change t.before.ranges+2*t.cube.cells < 2^w; omega
  · change t.before.bundleTable+6*bundles < 2^w; omega
  · exact Or.inl (show t.before.ranges+2*t.cube.cells ≤ t.before.bundleTable by omega)
  · exact Or.inr (show t.p.bundleInverse+width ≤ t.before.ranges by omega)
  · exact Or.inr (show t.p.bundlePayload+width ≤ t.before.ranges by omega)
  · exact Or.inr (show t.p.bundleInverse+width ≤ t.before.bundleTable by omega)
  · exact Or.inr (show t.p.bundlePayload+width ≤ t.before.bundleTable by omega)

/-- The true signed cell-control layout is safe for every reached ownership
choice. Even its two per-cell bundle ordinal reads lie outside both tables
being written and outside the published frame count. -/
theorem Layout.OpenRoom.controls_fit (team : ℕ) : (t.controlRows team frame offsets control live ports).Room w := by
  obtain ⟨hdr,bank,start⟩ := t.open_table_order
  obtain ⟨sp,ct,mg,four,six,ranges,rows,last⟩ := before_order t.before
  have primary := room.primary
  have offsetsLow := room.offsetsLow
  have offsetsEnd := room.offsetsEnd
  have liveLow := room.liveLow
  have liveEnd := room.liveEnd
  have controlEnd := room.controlEnd
  have top := room.top
  have cell : t.cube.cells ≤ t.before.bound.cells := room.cells
  have supplement := Nat.mul_le_mul_left t.before.bound.supplementStride cell
  constructor
  · change frame+112 < 2^w ∧ control+19 < 2^w; omega
  · change t.cube.hostDirectory+2*t.cube.cells < 2^w ∧
      offsets+2*t.cube.cables+t.cube.cells < 2^w ∧ live+2*ports+t.cube.cells < 2^w ∧ t.before.ranges+2*t.cube.cells < 2^w
    omega
  · change t.before.four+4*t.cube.cells < 2^w ∧ t.before.six+6*t.cube.cells < 2^w; omega
  · change t.before.supplement+t.before.bound.supplementStride*t.cube.cells < 2^w ∧
      t.before.counters+2*t.cube.cells < 2^w ∧ t.before.merged+t.cube.cells < 2^w
    omega
  · intro c hc a ha hout
    change c < t.cube.cells at hc
    change a=t.cube.hostDirectory+2*c ∨ a=t.cube.hostDirectory+2*c+1 ∨
      a=offsets+2*t.cube.cables+c ∨ a=live+2*ports+c ∨ a=t.before.ranges+2*c ∨ a=t.before.ranges+2*c+1 at ha
    change (t.before.four ≤ a ∧ a < t.before.four+4*t.cube.cells) ∨
      (t.before.six ≤ a ∧ a < t.before.six+6*t.cube.cells) ∨ a=frame+90 at hout
    omega
  · change (t.before.four+4*t.cube.cells ≤ t.before.six ∨ t.before.six+6*t.cube.cells ≤ t.before.four) ∧
      frame+112 ≤ t.before.four ∧ frame+112 ≤ t.before.six
    omega

end

/-- The end of the signed reader covers all pre-task report reservations,
including the two compact tables and the bundle ranges and output. -/
theorem Layout.before_limit_le_endAddress (t : Layout) (w u v k : ℕ) : t.before.limit ≤ t.endAddress w u v k := by
  have tasks : t.before.limit ≤ t.after.start := by
    dsimp only [Layout.after,TypedTaskBuilder.Layout.windowsEnd]
    omega
  have tally : t.after.start ≤ t.after.localBase := by
    rw [AfterTasks.localBase,t.after.footprint]
    omega
  apply (tasks.trans tally).trans
  dsimp only [Layout.endAddress,Layout.entry,DiagonalResidueRAM.gateBase,Layout.valuation,Layout.tallyBits]
  omega

/-- Specialize the room proof to actual geometry output addresses. The sort
banks are a pair of adjacent blocks at the chosen output column. The geometry
allocator places every used output column before the secondary cube header. -/
theorem Layout.openRoom_of_geometry (t : Layout) {frame fresh profile gates outputs bits J ports bundles width w sortColumn u v k : ℕ}
    (low : frame+112 ≤ fresh)
    (routing : t.cube.cables*3+(RoutingOutputs.count t.cube.cables t.cube.cells J ports+
      ((t.cube.cells+(J+t.cube.cells))+37)) ≤ outputs)
    (sort : sortColumn+2*width ≤ outputs)
    (cube : t.cube.header.header = GeometryAdvice.Allocation.stop fresh profile gates outputs bits w)
    (payload : t.p.bundlePayload = GeometryAdvice.Allocation.dest fresh profile gates outputs bits+sortColumn)
    (rank : t.p.bundleInverse = t.p.bundlePayload+width)
    (markers : t.cube.cells+6*bundles+t.cube.cells ≤ width)
    (cells : t.cube.cells ≤ t.p.report.cells) (count : bundles ≤ t.p.report.bundles)
    (word : t.endAddress w u v k < 2^w) :
    let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs bits
    let tables := RoutingOutputs.bases origin t.cube.cables t.cube.cells J
    t.OpenRoom frame tables.ends (RoutingOutputs.controlsBase origin t.cube.cables t.cube.cells J ports)
      tables.livePairs ports bundles width w := by
  intro origin tables
  have afterFrame : frame+112 ≤ origin := by
    dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]; omega
  have endCols : origin+outputs ≤ t.cube.header.header := by
    rw [cube]
    dsimp only [GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,GeometryAdvice.Allocation.dense,origin]; omega
  have hdrBank := t.open_table_order.1
  obtain ⟨hdr,_,_,_,_,_,power,powers,group,team,owner,pair,_⟩ := t.cube.group_order
  have ctl : RoutingOutputs.controlsBase origin t.cube.cables t.cube.cells J ports+37 ≤ origin+outputs := by
    dsimp only [RoutingOutputs.controlsBase,RoutingOutputs.bases,RoutingOutputs.count] at routing ⊢
    omega
  constructor
  · omega
  · dsimp only [tables,RoutingOutputs.bases]; omega
  · dsimp only [tables,RoutingOutputs.controlsBase,RoutingOutputs.bases] at ctl ⊢; omega
  · dsimp only [tables,RoutingOutputs.bases]; omega
  · dsimp only [tables,RoutingOutputs.controlsBase,RoutingOutputs.bases] at ctl ⊢; omega
  · exact ctl.trans endCols
  · change t.p.bundlePayload=origin+sortColumn at payload; omega
  · change t.p.bundlePayload=origin+sortColumn at payload; omega
  · exact markers
  · exact cells
  · exact count
  · exact (t.before_limit_le_endAddress w u v k).trans_lt word

/-- The concrete signed profile emits routing words, private markers, 28 task
controls and nine fragment controls, then the chosen prefix, both marked
header banks, and the remaining outputs. Its literal output arity supplies
the two output-room premises directly. -/
theorem Layout.openRoom_of_profile (t : Layout) {frame fresh profile gates bits J ports b q o w u v k : ℕ}
    (low : frame+112 ≤ fresh)
    (markers : t.cube.cells+6*J+t.cube.cells ≤ 2^b)
    (cells : t.cube.cells ≤ t.p.report.cells) (count : J ≤ t.p.report.bundles)
    (word : t.endAddress w u v k < 2^w) :
    let outputs := t.cube.cables*3+(RoutingOutputs.count t.cube.cables t.cube.cells J ports+
      ((t.cube.cells+(J+t.cube.cells))+(28+(9+(q+((2^b+2^b)+o))))))
    let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs bits
    let tables := RoutingOutputs.bases origin t.cube.cables t.cube.cells J
    let control := RoutingOutputs.controlsBase origin t.cube.cables t.cube.cells J ports
    t.cube.header.header = GeometryAdvice.Allocation.stop fresh profile gates outputs bits w →
    t.p.bundlePayload = control+37+q → t.p.bundleInverse = t.p.bundlePayload+2^b →
    t.OpenRoom frame tables.ends control tables.livePairs ports J (2^b) w := by
  intro outputs origin tables control cube payload rank
  let sortColumn := t.cube.cables*3+RoutingOutputs.count t.cube.cables t.cube.cells J ports+
    (t.cube.cells+(J+t.cube.cells))+37+q
  apply t.openRoom_of_geometry (sortColumn:=sortColumn) low _ _ cube _ rank markers cells count word
  · dsimp only [outputs]; omega
  · dsimp only [sortColumn,outputs]; omega
  · rw [payload]
    change control+37+q=origin+sortColumn
    dsimp only [control,sortColumn,RoutingOutputs.controlsBase,RoutingOutputs.bases,RoutingOutputs.count]
    omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeOpenReady.lean
section

/-! # Complete signed precondition of the four-program cube suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing BottomReports BorderVNP.Cube FiniteEvaluator

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BundleHeader)

local notation "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- The true header fields, the marked sort from the physical geometry, and the
numerical allocation suffice to execute the complete suffix. Each intermediate
load is discharged on the actual memory image of its preceding instructions. -/
theorem Layout.ready_of_signed {m : ℕ → ℕ} (fields : t.OpenFields team frame offsets control live ports bundles m)
    (controlWords : ∀ i : Fin 37, m (control+i.val)=t.controls i.val)
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (bank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (sort : BundleSort.SectionSpec room.markers owner header m t.p.bundlePayload)
    (padding : Padding.HeaderFits w frame m) (padFit : (Padding.Layout.fromFrame frame m).Fits w m)
    (hostFit : (HostScatter.Layout.fromFrame frame m).Fits w m)
    (hostDest : let h := HostScatter.Layout.fromFrame frame m
      ∀ i < h.count, ∀ side, h.Owned m i side → t.cube.cellBank ≤ h.dest m i side) :
    OpenSuffix.Ready (H) frame m w := by
  obtain ⟨hdr,banks,_⟩ := t.open_table_order
  have low : frame+112 ≤ t.cube.cellBank := by have := room.primary; omega
  obtain ⟨load,sections,total,rows⟩ := t.open_inputs_read owner header fields controlWords room.markers bank sort
    low (room.controlEnd.trans hdr) (room.rankEnd.trans hdr) hostDest
  exact ⟨padding,padFit,hostFit,padding.frameEnd,padding.declarationEnd,load,room.bundle_fit,sections,total,
    rfl,rows,room.controls_fit team⟩

/-- The profile bank certificate and signed controls can be read at their
original execution. Their entire lower geometry region and the ten indicated
frame fields suffice at entry to the post-ownership suffix. -/
theorem Layout.ready_of_resident {m profile : ℕ → ℕ}
    (fields : t.OpenFields team frame offsets control live ports bundles profile)
    (controlWords : ∀ i : Fin 37, profile (control+i.val)=t.controls i.val)
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (bank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (sort : BundleSort.SectionSpec room.markers owner header profile t.p.bundlePayload)
    (frameWords : ∀ i ∈ [0,1,7,15,65,66,67,72,87,92], m (frame+i)=profile (frame+i))
    (geometry : ∀ a, control ≤ a → a<t.cube.header.header → m a=profile a)
    (payload : control ≤ t.p.bundlePayload)
    (padding : Padding.HeaderFits w frame m) (padFit : (Padding.Layout.fromFrame frame m).Fits w m)
    (hostFit : (HostScatter.Layout.fromFrame frame m).Fits w m)
    (hostDest : let h := HostScatter.Layout.fromFrame frame m
      ∀ i < h.count, ∀ side, h.Owned m i side → t.cube.cellBank ≤ h.dest m i side) :
    OpenSuffix.Ready (H) frame m w := by
  have retained := sort.transfer (m':=m) (fun a lo hi => geometry a (payload.trans lo)
    (by have h := room.rankEnd; omega))
  exact t.ready_of_signed owner header (fields.transfer t frameWords) (fun i =>
    (geometry _ (Nat.le_add_right ..) (by have h := i.isLt; have hc := room.controlEnd; omega)).trans (controlWords i))
    room bank retained padding padFit hostFit hostDest

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeStopWord.lean
section

/-! # The cube's last address in a fitted evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

/-- A word which holds the signed evaluator's end address also holds every
address up to the end of its cube. The constant deck precedes the task arena. -/
theorem Layout.cube_stop_lt_word (t : Layout) {w u v k : ℕ}
    (fit : t.endAddress w u v k < 2^w) : t.cube.stop < 2^w := by
  apply lt_of_le_of_lt _ ((t.before_limit_le_endAddress w u v k).trans_lt fit)
  apply le_trans _ (show t.before.start ≤ t.before.limit by rw [t.before.footprint]; omega)
  apply le_trans _ t.constants_le_before
  unfold CubeConstants.arenaEnd CubeConstants.idBase
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeOpenReadback.lean
section

/-! # Opening the physical cube evaluator on the returned private word

The native owner traversal publishes the true directory count and packet
banks. The four following stages use the actual receiving-cell bank and
packed cable widths. The same cube lookup is ready at the end of the open
phase on every returning path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA

/-- Exact decomposition of the finite evaluator's opening code. -/
theorem openCells_eq {n b h K s : ℕ} {F : Type*} [Fintype F] (table : TableEntry n b h K s → F) :
    openCells table = .seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups n b h K s) code) := rfl

/-- All four suffix stages run without consuming further private choices or sign bits. -/
theorem unsigned : code.unsigned = true := by decide

/-- Readable numerical controls for the receiving cells and compact output arrays. -/
structure Placement (H : Inputs) (a : CubeArena.Layout) (allocated : DiagonalTallyAllocation.BeforeTasks)
    (base : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Frame word 72 points to the real two-word receiving-cell directory. -/
  pointer : mem (base+72) = a.hostDirectory
  /-- Each second directory word is the address of its actual receiving-cell bank. -/
  bank : ∀ c < a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride
  /-- Every owned endpoint of a delivered cable fits the assigned receiving-cell stride. -/
  ends : let host := HostScatter.Layout.fromFrame base mem
    ∀ i < host.count, ∀ side, host.Owned mem i side →
      host.cell mem i side < a.cells ∧ mem (host.relative+2*i+side.toNat)+host.width mem i ≤ a.cellStride
  /-- Compacted per-cell range directory in the report reservation. -/
  ranges : H.bundles.ranges = allocated.ranges
  /-- Six-word bundle rows in the same report reservation. -/
  bundles : H.bundles.output = allocated.bundleTable
  /-- Four-word owned-cell control array. -/
  four : H.control.four = allocated.four
  /-- Six-word owned-cell control array. -/
  six : H.control.six = allocated.six

variable {w n b h K d : ℕ} {F : Type*} (H : Inputs) (a : CubeArena.Layout)
variable (allocated : DiagonalTallyAllocation.BeforeTasks) (deckEnd : ℕ)
variable (P : CubePacket.Inputs n b h K d F) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r z : Bank w} {mem out : Memory w} {es : List (TeamRAM.Event w)}

/-- Physical receiving-cell geometry and a report reservation anywhere past the
field deck suffice for all the addressed inputs, including on the signed task arena. -/
theorem placed_words (ready : Ready H (pub 0).val (readings mem) w)
    (placed : Placement H a allocated (pub 0).val (readings mem))
    (returned : Runs pub mac code r mem es z out)
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd) (start : deckEnd ≤ allocated.start)
    (location : ∀ x, CubePacket.ReadAt P pub x → (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
      (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd)) :
    ∀ x, CubePacket.ReadAt P pub x → out x=mem x :=
  cube_words H P a deckEnd ready returned low past location
    (CubeAllocation.host_dest a (pub 0).val (readings mem) placed.pointer placed.bank placed.ends)
    (afterDeck_of_allocation H allocated start placed.ranges placed.bundles placed.four placed.six)

/-- On the genuine memory from the owned traversal the padding test supplies
the precise success condition. The remainder uses no private choices, and
its final memory retains the complete lookup. -/
theorem placed_run [Fintype F] (original : CubePacket.Prepared P pub mem)
    (ready : Ready H (pub 0).val (readings mem) w)
    (placed : Placement H a allocated (pub 0).val (readings mem))
    (valid : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd) (start : deckEnd ≤ allocated.start)
    (location : ∀ x, CubePacket.ReadAt P pub x → (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
      (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd)) :
    Owned.TraceRun pub mac code r mem [] (H.cost (pub 0).val (readings mem))
      (fun _ mt => readings mt=H.image (pub 0).val (readings mem) ∧ CubePacket.Prepared P pub mt) := by
  obtain ⟨events,last,mt,path,ok,cost,image⟩ := Owned.traceRun_unsigned ((run H ready).complete valid) unsigned
  exact ⟨events,last,mt,path,ok,cost,image,original.transfer P
    (placed_words H a allocated deckEnd P ready placed path low past start location)⟩

end FiniteEvaluator.OpenSuffix

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Arg → Word w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "single" => CubeArena.Layout.singleBank arena
local notation "A" => bankData V R raw packet single
local notation "scan" => CubeArena.Layout.scanner arena (Fin.val (pub 0)) (Fin.val t) (Fin.val axis) (CubeArena.Layout.rowSelectorBits arena)
local notation "vbase" => CubeArena.Layout.vertexBase arena
local notation "stop" => CubeArena.Layout.publicBase arena
local notation "power" => CubeArena.Layout.powerBase arena
local notation "fresh" => CubeArena.Layout.stop arena
local notation "f" => CubeAllocation.frame arena table B l sw bw (List.length (teamPairs V R raw t))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (CubeAllocation.after arena table B l sw bw)
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "Y" => cubeInputs V R raw t packet f rfl table fresh dst
local notation "deckEnd" => CubeConstants.arenaEnd fresh (CubeDeck.entry table)
local notation "reports" => CubeAllocation.before arena table B

variable (H : OpenSuffix.Inputs)
variable {mac : TeamOpcode.Macros w 8} {r z : Bank w} {es : List (TeamRAM.Event w)} {mem out : Memory w}

/-- Every word needed for the actual routed lookup survives all four stages of
the opening suffix, using the word addresses of its assigned host and report banks. -/
theorem open_cube_words (first : (pub 0).val+112 ≤ header)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (placed : OpenSuffix.Placement H arena reports (pub 0).val (readings mem))
    (returned : Runs pub mac OpenSuffix.code r mem es z out) :
    ∀ x, CubePacket.ReadAt Y pub x → out x = mem x := by
  have low : (pub 0).val+112 ≤ packet := first.trans (by unfold CubeHeaderInstall.Inputs.packetBase; change header ≤ header+13+2*_+_; omega)
  have past : fresh ≤ deckEnd := by unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  exact OpenSuffix.placed_words H arena reports deckEnd Y ready placed returned low past le_rfl
    (fun _ read => V.cubeRead_location R raw t header profile cells cables maxRows stride table B l sw bw pub read)

/-- The end of the actual owned-group scan and any return through all remaining
opening instructions together supply the complete pre-cell lookup in its final
word memory. All operand addresses are recovered from the given routed word. -/
theorem cube_ready_after_open (initial : Memory w)
    (observed : CubeTriple.Readback (l:=scan) A number power vbase stop initial mem)
    (boot : CubeDeck.At table f fresh (readings initial))
    (initialFrame : Frame.resident {f with count:=readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47)=ptr) (dstWord : readings initial ((pub 0).val+71)=dst)
    (first : (pub 0).val+112 ≤ header) (word : (CubeAllocation.after arena table B l sw bw).packed ≤ 2^w)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (placed : OpenSuffix.Placement H arena reports (pub 0).val (readings mem))
    (returned : Runs pub mac OpenSuffix.code r mem es z out) :
    CubePacket.Prepared Y pub out ∧ CubePacket.Sources Y (CubeAllocation.tasks arena table B l sw bw) := by
  obtain ⟨original,sources⟩ := V.cube_ready_of_readback R raw t header profile cells cables maxRows stride table B l sw bw
    pub initial mem observed boot initialFrame tableWord dstWord first word
  exact ⟨original.transfer Y (V.open_cube_words R raw t header profile cells cables maxRows stride table B l sw bw
    pub H first ready placed returned),sources⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveHeaderClaims.lean
section

/-! # Header fields forced by actual distributed declaration and subtotal scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned Cube.TeamRows DiagonalResidueRAM
open DiagonalTallyMaterialize (Operand)

variable {reserve axes groups cap teams dim tally w : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- Numerical contents of the proposed physical subtotal words, including guesses
that a subsequent tally check will reject. -/
def rawCounts (p : Fields) (u : Fin teams) (c : Fin dim) : ℕ :=
  (DiagonalTallyRAM.fieldWord tally p.tallyWords u c).val

/-- Every exact-width raw subtotal suffix is already the little-endian encoding
of its unverified numerical values. This allows geometry reconstruction to run
on an arbitrary parsed header before any claimed subtotal has been checked. -/
theorem tallyWords_rawCounts (p : Fields) : p.tallyWords = DiagonalTallyRAM.broadcast tally p.rawCounts := by
  have bound (u : Fin teams) (c : Fin dim) : p.rawCounts u c < 2^tally :=
    (DiagonalTallyRAM.fieldWord tally p.tallyWords u c).isLt
  have eq (u : Fin teams) (c : Fin dim) : DiagonalTallyRAM.fieldWord tally p.tallyWords u c = word tally (p.rawCounts u c) :=
    Fin.ext (word_val _ _ (bound u c)).symm
  apply (DiagonalTallyRAM.unique_broadcast p.rawCounts le_rfl bound).unique
  · exact ⟨p.tallyWords_length,p.tallyWords_width,eq⟩
  · exact ⟨field_count p.rawCounts tally,field_width p.rawCounts tally,DiagonalTallyRAM.fieldWord_broadcast _ bound⟩

/-- No extra bit follows the last subtotal digit in the parsed positive branch. -/
theorem bits_eq_emitted (p : Fields) :
    p.bits = Cube.RouteRecords.emittedHeader p.profile p.cube tally p.rawCounts 0 := by
  simp only [bits,Cube.RouteRecords.emittedHeader,padded,evaluation,JointHeader.spelling,
    List.replicate_zero,List.append_nil,List.append_assoc,← tallyWords_rawCounts,tallyWords_flatten]

/-- Native signed allocator and subtotal returns at every team force all of the
original received words, including every transmitted digit of every local count. -/
theorem tally_of_returns (p : Fields) (rows : Fin teams → Fin dim → ℕ)
    (fit : tally ≤ w) (bounded : ∀ i c, rows i c < 2^tally) (arenas : Fin teams → DiagonalTallyRAM.Arena)
    (pub : Fin teams → Arg → Word w) (mac : Fin teams → TeamOpcode.Macros w 8) (state : Fin teams → Bank w)
    (mem : Fin teams → Memory w) (os : Fin teams → List Operand) (ptr : Fin teams → ℕ)
    (dimensions : ∀ i, (arenas i).dim = dim) (team : ∀ i, (arenas i).team = i.val)
    (source : ∀ i, DiagonalTallyRAM.AlignedAllocationInput (arenas i) (pub i) (mem i) (os i) p.tallyWords (ptr i))
    (actual : ∀ i (c : Fin dim), (arenas i).localRow (os i) c.val = rows i c)
    (returns : ∀ i, ∃ es t mt, Runs (pub i) (mac i) DiagonalTallyRAM.alignedAllocateAndEvaluate (state i) (mem i) es t mt) :
    List.ofFn p.subtotals = (DiagonalTallyRAM.broadcast tally rows).flatten := by
  rw [← tallyWords_flatten]
  exact congrArg List.flatten (DiagonalTallyRAM.broadcast_of_aligned_runs rows p.tallyWords p.tallyWords_length
    p.tallyWords_width fit bounded arenas pub mac state mem os ptr dimensions team source actual returns)

variable {blocks b h K s : ℕ}
local notation "cubeCap" => declarationCap axes groups blocks b h s

/-- The native row checks and the returned public least-coordinate scan force
every raw cube declaration bit, including when a code word has surplus range. -/
theorem cube_of_returns (p : PositiveFields reserve axes groups cubeCap teams dim tally)
    (select : Packet axes groups blocks → Selector axes K h) (axis : Fin (axes+1))
    (coord : readCode (axes+1) p.cube.1 = axis.val) (owner : Fin groups → Fin teams)
    (pub : Fin teams → Arg → Word w) (mac : Fin teams → TeamOpcode.Macros w 8)
    (checks : CheckedScans owner pub mac (axis,fun row j => readCode _ (p.cube.2 row j)) select b s)
    (labels : groups^(axes+1) ≤ 2^w) (packets : packetTrials axes groups blocks*(h*s) < 2^w)
    (capacity : cubeCap < 2^w) {arg : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {es t mt}
    (minimum : Runs arg routines CubeLengths.publicMinimum r m es t mt) (fit : CubeLengths.Fits w (readings arg) (readings m))
    (shape : (CubeLengths.layout (readings arg) (readings m)).entries = groups*groups*(axes+1))
    (directions : (CubeLengths.layout (readings arg) (readings m)).coordinates = axes+1)
    (index : (CubeLengths.layout (readings arg) (readings m)).chosen = axis.val)
    (table : CubeLengths.StoredRows (readings m) (CubeLengths.layout (readings arg) (readings m)).claimed
      (fun row j => readCode _ (p.cube.2 row j))) : p.cube = Cube.Physical.broadcast b s select :=
  (passesBroadcast_iff b s select p.cube).mp ⟨axis,coord,
    (checks.passes labels packets capacity minimum fit shape directions index table).1⟩

/-- Fixed reconstructed source history, selector tuple and actual subtotal rows
determine the entire physical header. -/
theorem emitted_of_checked {I : Type*} {valid : (Fin reserve → Bool) → Prop} (encode : I ≃ {x // valid x})
    (p : PositiveFields reserve axes groups cubeCap teams dim tally) (history : I) (accept : valid p.profile)
    (source : encode.symm ⟨p.profile,accept⟩ = history) (select : Packet axes groups blocks → Selector axes K h)
    (rows : Fin teams → Fin dim → ℕ) (cube : p.cube = Cube.Physical.broadcast b s select)
    (bank : List.ofFn p.subtotals = (DiagonalTallyRAM.broadcast tally rows).flatten) :
    p.bits = Cube.RouteRecords.emittedHeader (encode history).val (Cube.Physical.broadcast b s select) tally rows 0 := by
  have profile := congrArg Subtype.val ((encode.symm_apply_eq).mp source).symm
  simp only [bits,Cube.RouteRecords.emittedHeader,padded,evaluation,JointHeader.spelling,
    List.replicate_zero,List.append_nil,List.append_assoc,profile,cube,bank]

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveFinishInput.lean
section

/-! # The shared subtotal field at a genuine post-cell native state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize (Operand)
open private finish_det from OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
open scoped BigOperators

variable {T dim width w : ℕ}

/-- The canonical finite bit vector for the actual natural subtotal rows, in
the public team/coordinate/little-endian order. -/
def canonicalSubtotals (width : ℕ) (rows : Fin T → Fin dim → ℕ) (i : Fin (T*dim*width)) : Bool :=
  (DiagonalTallyRAM.broadcast width rows).flatten[i.val]'(i.isLt.trans_eq (flat_length rows width).symm)

theorem ofFn_canonicalSubtotals (width : ℕ) (rows : Fin T → Fin dim → ℕ) :
    List.ofFn (canonicalSubtotals width rows) = (DiagonalTallyRAM.broadcast width rows).flatten := by
  apply List.ext_getElem (List.length_ofFn.trans (flat_length rows width).symm)
  intro i hi _
  simp only [canonicalSubtotals,List.getElem_ofFn]

/-- Real state and input of the selected-ID and aligned tally suffix. The claim
bank is arbitrary. Its comparison with the local row is performed by the native
program. The operand order and counts come from the actual completed cell path. -/
structure FinishInput (t : Fin T) (rows : Fin T → Fin dim → ℕ) (width : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (state : Bank w) (mem : Memory w)
    (fields : List (List Bool)) where
  /-- The reserved output arena for this team. -/
  post : AfterTasks
  /-- Address of its copied common subtotal field. -/
  raw : ℕ
  /-- The ordered cell and cube occurrences actually supplied. -/
  operands : List Operand
  /-- Events of the selected-ID and operand producer. -/
  earlier : List (TeamRAM.Event w)
  /-- Registers at entry to the aligned allocator. -/
  bank : Bank w
  /-- Memory at entry to the aligned allocator. -/
  selected : Memory w
  prepare : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
    state mem earlier bank selected
  allocation : AlignedAllocationInput (post.arenaFor operands.length raw dim T t.val width)
    pub selected operands fields post.descriptors
  counts : ∀ c : Fin dim, (post.arenaFor operands.length raw dim T t.val width).localRow operands c = rows t c
  capacity : operands.length ≤ post.bound.operands

variable {t : Fin T} {rows : Fin T → Fin dim → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {state : Bank w} {mem : Memory w} {xs : List (List Bool)}
local notation "Finish" => finishExpansion signedOccurrences
local notation "Result" => Returns Finish pub mac state mem

/-- Every successful finish at this actual native start constrains its own
transmitted row, also on subsequent zero-valued matrix continuations. -/
theorem FinishInput.sound (h : FinishInput t rows width pub mac state mem xs) (z : Result) (c : Fin dim) :
    fieldWord w xs t c = word w (rows t c) := by
  let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
  have check := signedFinish_sound a pub mac state h.bank mem h.selected h.earlier h.operands xs h.post.descriptors
    h.prepare h.allocation z.property c.val c.isLt
  rw [h.counts c,show a.team=t.val from rfl,claimWord_fieldWord a.frame (show a.dim=dim from rfl) xs t c] at check
  exact check.symm

/-- On the canonical subtotal word the linked finish really runs. Its result
retains the complete chronological unsigned trace and all serialized totals at
the fixed, count-independent address read by the residue stage. -/
theorem FinishInput.complete (h : FinishInput t rows width pub mac state mem xs)
    (canonical : xs = DiagonalTallyRAM.broadcast width rows)
    (bounded : ∀ i c, rows i c < 2^width) (sumFit : ∀ c, ∑ i, rows i c < 2^w) :
    ∃ z : Result, let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
      traceCost z.val.1 ≤ traceCost h.earlier+(alignTallies.slots+allocateTallies.slots+a.work w h.operands) ∧
      (∀ e∈z.val.1,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin dim,∀ j<w, z.val.2.2 (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) =
        word w (((∑ i, rows i c).testBit j).toNat) := by
  subst xs
  let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
  obtain ⟨es,z,mz,run,ticks,neutral,output⟩ := signedFinish_runs a pub mac state h.bank mem h.selected
    h.earlier h.operands h.post.descriptors (traceCost h.earlier) rows h.prepare le_rfl h.allocation h.counts bounded sumFit
  refine ⟨⟨(es,z,mz),run⟩,ticks,neutral,?_⟩
  intro c j hj
  exact (h.post.fixed_outputs h.capacity h.raw dim T t.val width w).2.2.2 ▸ output c j hj

/-- All true finish returns of a fixed post-cell state coincide, down to the
complete event sequence, registers and shared output memory. -/
theorem finish_eq (x y : Result) : x=y := by
  obtain ⟨trace,reg,ram⟩ := x.property.unique_of_deterministic
    (finish_det signedOccurrences signedOccurrences_deterministic) y.property
  exact Subtype.ext (Prod.ext trace (Prod.ext reg ram))

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveFinishClaim.lean
section

/-! # Eliminating exactly one shared claim from all true native finishing runs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM DiagonalTallyRAM
open scoped BigOperators Classical

variable {reserve axes groups cap T dim width w : ℕ}
local notation "Finish" => finishExpansion signedOccurrences

/-- Fix all source profile and cube bits, varying only the proposed shared
subtotal bank as the true native contraction does. -/
def withSubtotals (p : (PositiveFields reserve axes groups cap T dim width)) (raw : (Fin (T*dim*width) → Bool)) : (PositiveFields reserve axes groups cap T dim width) := {p with subtotals := raw}

theorem canonical_tallyWords (p : (PositiveFields reserve axes groups cap T dim width)) (rows : Fin T → Fin dim → ℕ) :
    (p.withSubtotals (canonicalSubtotals width rows)).tallyWords = DiagonalTallyRAM.broadcast width rows := by
  unfold tallyWords withSubtotals
  rw [ofFn_canonicalSubtotals,splitFields_broadcast]

/-- At one genuine collection of post-cell states, the all-team condition is
equivalent to equality of the complete raw common claim with its true bit vector. -/
theorem finishes_iff (p : (PositiveFields reserve axes groups cap T dim width)) (rows : Fin T → Fin dim → ℕ) (pub : Fin T → Arg → Word w)
    (mac : Fin T → TeamOpcode.Macros w 8) (state : Fin T → Bank w) (mem : Fin T → Memory w)
    (input : ∀ u, FinishInput u rows width (pub u) (mac u) (state u) (mem u) p.tallyWords)
    (wordFit : width ≤ w) (bounded : ∀ u c, rows u c < 2^width) (sumFit : ∀ c, ∑ u,rows u c < 2^w) :
    (∀ u, Nonempty (Returns Finish (pub u) (mac u) (state u) (mem u))) ↔ p.subtotals = canonicalSubtotals width rows := by
  constructor
  · intro returns
    have unique := JointHeader.unique_claim_bits rows wordFit bounded
    have canonical := ofFn_canonicalSubtotals width rows
    apply List.ofFn_inj.mp
    apply Eq.trans _ canonical.symm
    exact unique.unique (y₁:=List.ofFn p.subtotals) (y₂:=(DiagonalTallyRAM.broadcast width rows).flatten)
      ⟨List.length_ofFn,fun u c => (input u).sound (returns u).some c⟩
      ⟨flat_length rows width,fun u c => by rw [splitFields_broadcast,fieldWord_broadcast rows bounded]⟩
  · intro eq u
    have xs : p.tallyWords = DiagonalTallyRAM.broadcast width rows := by
      unfold tallyWords
      rw [eq,ofFn_canonicalSubtotals,splitFields_broadcast]
    exact ⟨((input u).complete xs bounded sumFit).choose⟩

variable (p : (PositiveFields reserve axes groups cap T dim width)) (rows : Fin T → Fin dim → ℕ)
variable (pub : (Fin (T*dim*width) → Bool) → Fin T → Arg → Word w) (mac : (Fin (T*dim*width) → Bool) → Fin T → TeamOpcode.Macros w 8)
variable (state : (Fin (T*dim*width) → Bool) → Fin T → Bank w) (mem : (Fin (T*dim*width) → Bool) → Fin T → Memory w)
variable (input : ∀ raw u, FinishInput u rows width (pub raw u) (mac raw u) (state raw u) (mem raw u)
    (p.withSubtotals raw).tallyWords)
variable (wordFit : width ≤ w) (bounded : ∀ u c, rows u c < 2^width) (sumFit : ∀ c, ∑ u,rows u c < 2^w)

/-- The genuinely dependent claim and all actual native finishing histories have
multiplicity exactly one. Even their starting memories may depend on the raw claim. -/
noncomputable def finishClaimEquiv : (Σ raw : (Fin (T*dim*width) → Bool), (u : Fin T) →
    Returns Finish (pub raw u) (mac raw u) (state raw u) (mem raw u)) ≃ Unit := by
  let canonical := canonicalSubtotals width rows
  let result := fun u : Fin T => ((input canonical u).complete (canonical_tallyWords p rows) bounded sumFit).choose
  refine { toFun := fun _ => ()
           invFun := fun _ => ⟨canonical,result⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  rintro ⟨raw,path⟩
  have eq : raw=canonical := (finishes_iff (p.withSubtotals raw) rows (pub raw) (mac raw) (state raw)
    (mem raw) (input raw) wordFit bounded sumFit).mp (fun u => ⟨path u⟩)
  subst raw
  exact congrArg (Sigma.mk canonical) (funext fun u => finish_eq (result u) (path u))

/-- The inverse puts the canonical digits on the wire. -/
theorem finishClaimEquiv_raw :
    ((finishClaimEquiv p rows pub mac state mem input wordFit bounded sumFit).symm ()).1 = canonicalSubtotals width rows := rfl

/-- The inverse retains the actual final memory. Its serialized total cells are
at the physical address needed by the entry reader, even when the reader returns zero. -/
theorem finishClaimEquiv_output (u : Fin T) (c : Fin dim) (j : ℕ) (hj : j<w) :
    let final := (finishClaimEquiv p rows pub mac state mem input wordFit bounded sumFit).symm ()
    let h := input final.1 u
    (final.2 u).val.2.2 (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) =
      word w (((∑ v,rows v c).testBit j).toNat) := by
  exact ((input (canonicalSubtotals width rows) u).complete (canonical_tallyWords p rows) bounded sumFit).choose_spec.2.2 c j hj

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveFinishTeam.lean
section

/-! # The unique transmitted subtotal bank on a genuine joint private candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalResidueRAM (word)
open scoped BigOperators Classical

variable {axes box lanes selectors symbols w T n reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}

/-- A fixed routing, pin and original private candidate as the shared claim is
varied. Every native prefix carries its actual report and builder memory. The
selected operand receipt counts that same source candidate at each possible claim. -/
structure PositiveClaimCandidate (id : TableEntry axes box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n w : ℕ) (p : (PositiveFields reserve axes groups cap T dim width)) where
  /-- Natural subtotal rows of the original physical source. -/
  rows : Fin T → Fin dim → ℕ
  /-- Physical positive teams at each proposed shared claim. -/
  team : (Fin (T*dim*width) → Bool) → Fin T → PositiveTeam id gen n w
  /-- The ordered owned cells of the actual team preparations. -/
  joined : ∀ raw (a : (u : Fin T) → (team raw u).Prefix),
    JoinedCells (fun u => (team raw u).pub) (fun u => (team raw u).postMemory) (fun u => (team raw u).generated) a
  /-- Native prefixes and private bit vectors at each claim. -/
  candidate : ∀ raw, PositiveAssignment (team raw) (joined raw)
  /-- The selected operand and allocation receipt at each post-cell state. -/
  input : ∀ raw u, let S := team raw u
    let a := (candidate raw).1 u
    let mac := install gen n S.routines
    PositiveFields.FinishInput u rows width S.pub mac (cellBank S.pub mac a.2.val.2.1 a.2.val.2.2) a.2.val.2.2
      (p.withSubtotals raw).tallyWords
  widthFit : width ≤ w
  rowFit : ∀ u c, rows u c < 2^width
  sumFit : ∀ c, ∑ u,rows u c < 2^w

namespace PositiveClaimCandidate

variable {p : (PositiveFields reserve axes groups cap T dim width)} (X : PositiveClaimCandidate id gen n w p)

/-- The shared bit vector of this candidate’s actual subtotal rows. -/
abbrev canonical := PositiveFields.canonicalSubtotals width X.rows

/-- On all actual finishing states, success is equivalent to transmitting the
one true claim. This comparison precedes and is independent of the lead residue. -/
theorem tallyReturns_iff (raw : (Fin (T*dim*width) → Bool)) :
    (∀ u, (X.team raw u).tallyReturns ((X.candidate raw).1 u)) ↔ raw=X.canonical :=
  PositiveFields.finishes_iff (p.withSubtotals raw) X.rows _ _ _ _ (X.input raw) X.widthFit X.rowFit X.sumFit

/-- The original private cell bank at its true reports. -/
noncomputable abbrev canonicalCellWeight := (X.joined X.canonical (X.candidate X.canonical).1).privateWeight (X.candidate X.canonical).2

/-- For this passing private candidate, the full positive predicate forces and
is forced by its canonical raw field. No condition is imposed on residue values. -/
theorem pass_iff (ok : X.canonicalCellWeight ≠ 0) (raw : (Fin (T*dim*width) → Bool)) :
    positivePass (X.team raw) (X.joined raw) (X.candidate raw) ↔ raw=X.canonical := by
  constructor
  · intro accepted
    exact (X.tallyReturns_iff raw).mp accepted.2
  · rintro rfl
    exact ⟨ok,(X.tallyReturns_iff X.canonical).mpr rfl⟩

/-- The selected native finish used by the actual entry reader stores the sum
of this original candidate's counts at every numbered bit of its fixed output. -/
theorem finish_output (raw : (Fin (T*dim*width) → Bool)) (pass : positivePass (X.team raw) (X.joined raw) (X.candidate raw))
    (u : Fin T) (c : Fin dim) (j : ℕ) (hj : j<w) :
    let h := X.input raw u
    ((X.team raw u).finish ((X.candidate raw).1 u) (pass.2 u)).val.2.2
      (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) = word w (((∑ v,X.rows v c).testBit j).toNat) := by
  have eq := (X.tallyReturns_iff raw).mp pass.2
  subst raw
  let h := X.input X.canonical u
  obtain ⟨z,_,_,image⟩ := h.complete (PositiveFields.canonical_tallyWords p X.rows) X.rowFit X.sumFit
  have same := PositiveFields.finish_eq ((X.team X.canonical u).finish ((X.candidate X.canonical).1 u) (pass.2 u)) z
  rw [same]
  exact image c j hj

/-- Forget the only returning shared claim while retaining the full source
candidate. The inverse installs the prescribed digits in precisely its native
prefix family, so the reader can reuse the returned memory above. -/
def sourceClaimEquiv {Source : Type*} (A : Source → PositiveClaimCandidate id gen n w p)
    (ok : ∀ a,(A a).canonicalCellWeight ≠ 0) :
    (Σ a : Source, {raw : (Fin (T*dim*width) → Bool) // positivePass ((A a).team raw) ((A a).joined raw) ((A a).candidate raw)}) ≃ Source where
  toFun x := x.1
  invFun a := ⟨a,(A a).canonical,((A a).pass_iff (ok a) _).mpr rfl⟩
  left_inv := by
    rintro ⟨a,raw,h⟩
    exact congrArg (Sigma.mk a) (Subtype.ext (((A a).pass_iff (ok a) _).mp h).symm)
  right_inv _ := rfl

end PositiveClaimCandidate
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalFinishReceipt.lean
section

/-! # The signed finish receipt for the parsed header of a physical path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open scoped BigOperators Classical

variable {l : ReportLayout} {n d blocks b h K s D B T w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Fin l.gadgets)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin T) (Fin l.parameters) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} l.gadgets)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)
    (reports : Cell → ReportCell l)
variable {reserve axes groups cap width : ℕ} (p : PositiveFields reserve axes groups cap T (l.parameters+l.gadgets) width)

local notation "rows" => physicalRow slot tags x pos words label team a
local notation "cs" => teamReports tags words label team a t o reports
local notation "Finish" => Evaluator.finishExpansion Evaluator.signedOccurrences

/-- The chronological operands whose addresses the team's selected-ID suffix
actually materializes, including all repeated table entries. -/
noncomputable abbrev receiptOperands (post : AfterTasks) (q : ReportCursor) (frame trueAddr : ℕ) : List Operand :=
  let earlier := cellOperands cs q
  let f := post.suffixFrame earlier.length o.nVertex l.zeroAddr l.parameters
  earlier++f.packetOperands frame trueAddr (fun i => (pathPacketID pos a (o.vertices i).val).val)

/-- A positive-header receipt at the actual post-cell state. The common claim is read
from the parsed bit bank. The local counts are obtained independently, from the
checked cells and native packet lookups of this same physical path. -/
noncomputable def finishReceipt (post : AfterTasks) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state bank : Bank w) (mem selected : Memory w) (es : List (TeamRAM.Event w))
    (q : ReportCursor) (raw trueAddr : ℕ)
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem es bank selected)
    (seed : SelectedSeed post pub mem raw (l.parameters+l.gadgets) T t.val width)
    (kept : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+T*(l.parameters+l.gadgets)*width ≤ post.start)
    (room : post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(l.parameters+l.gadgets)*w<2^w)
    (teamsFit : T<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ port => x port.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun port => x port.val))).2 g)
    (source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ u, let i := (source u).val
      occurrencePair cs u = (i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (digits : ∀ c g j,(reports c).counts g j=
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val))
    (rawBits : DiagonalTallyBits.WordsAt mem raw p.tallyWords)
    (bounded : ∀ j, rows t j<2^w) :
    let os := receiptOperands tags pos words label team a t o reports post q (pub 0).val trueAddr
    supplied selected post.fresh post.descriptors os → (selected ((pub 0).val+35)).val=os.length →
    os.length ≤ post.bound.operands →
    (∀ k,operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34) →
    FinishInput t rows width pub mac state mem p.tallyWords := by
  intro os suppliedRows count capacity sep
  let item (i : Fin o.nVertex) := packetOperand l.parameters (post.ids+i.val) l.zeroAddr ((pub 0).val+82)
    trueAddr (pathPacketID pos a (o.vertices i).val).val
  have perm : (os.map Operand.pair).Perm ((operands tags pos words label team a t o uses cells packets).map Operand.pair) :=
    emittedPairs_perm tags pos words label team a t o uses cells packets reports q item source align fields digits
      (fun _ => packetOperand_pair ..)
  have claims := signedClaim_source slot tags x pos words label team a t o uses cells packets post pub mac
    state bank mem selected es raw width os p.tallyWords prepared seed kept frame rawLo rawHi room teamsFit
    widthFit wpos suppliedRows count capacity sep rawBits p.tallyWords_length p.tallyWords_width perm
    useBit siteID bounded prepared
  exact ⟨post,raw,os,es,bank,selected,prepared,claims.1,claims.2,capacity⟩

omit [Fintype Cell] in
/-- On the canonical claim, every actual finish returns the typed path tally in
the query bank, with the parameter powers summed across their routed owner teams. -/
theorem finishReceipt_physical_bits (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (state : Bank w)
    (mem : Memory w) (receipt : FinishInput t rows width pub mac state mem p.tallyWords)
    (canonical : p.subtotals = canonicalSubtotals width rows)
    (bounded : ∀ i c,rows i c<2^width) (sumFit : ∀ c, ∑ i,rows i c<2^w)
    (z : Evaluator.Returns Finish pub mac state mem) (c : Fin (l.parameters+l.gadgets)) (j : ℕ) (hj : j<w) :
    z.val.2.2 (receipt.post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(c.val*w+j)) =
    word w (((∑ i : Fin T,tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  have eq : p.tallyWords=DiagonalTallyRAM.broadcast width rows := by
    change splitFields width (T*(l.parameters+l.gadgets)) (List.ofFn p.subtotals) = _
    rw [canonical,ofFn_canonicalSubtotals,splitFields_broadcast]
  obtain ⟨z',_,_,actual⟩ := receipt.complete eq bounded sumFit
  rw [finish_eq z z']
  exact (actual c j hj).trans (congrArg (fun v : ℕ => word w (v.testBit j).toNat)
    (sum_physicalRow slot tags x pos words label team a c))

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCanonicalFinishImage.lean
section

/-! # Concrete signed finish receipts for canonical common fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM DiagonalTallyRAM DiagonalTallyAllocation
open scoped BigOperators

variable {T dim digits w reserve axes groups cap : ℕ} (fields : PositiveFields reserve axes groups cap T dim digits)
    {t : Fin T} {rows : Fin T → Fin dim → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {state : Bank w} {mem : Memory w} (receipt : FinishInput t rows digits pub mac state mem fields.tallyWords)

/-- The actual native serializer destination, common to every accepted
operand list fitting the reserved arena. -/
def FinishInput.outputBase := receipt.post.localBase+dim+T*dim+dim+dim+1

/-- For canonical transmitted subtotals, the real native suffix has one
chronological positive return and writes the true current-owner totals. -/
theorem FinishInput.canonical_run (honest : fields.subtotals=canonicalSubtotals digits rows)
    (small : ∀ i c, rows i c < 2^digits) (sumFit : ∀ c,(∑ i, rows i c) < 2^w) :
    ∃ z : Returns (finishExpansion signedOccurrences) pub mac state mem,
      let arena := receipt.post.arenaFor receipt.operands.length receipt.raw dim T t.val digits
      traceCost z.val.1 ≤ traceCost receipt.earlier+(alignTallies.slots+allocateTallies.slots+arena.work w receipt.operands) ∧
      (∀ e∈z.val.1,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin dim, ∀ j<w, z.val.2.2 (receipt.outputBase fields+(c.val*w+j)) =
        word w (((∑ i,rows i c).testBit j).toNat) := by
  have canonical : fields.tallyWords=broadcast digits rows := by
    change splitFields digits (T*dim) (List.ofFn fields.subtotals)=_
    rw [honest,ofFn_canonicalSubtotals,splitFields_broadcast]
  exact receipt.complete canonical small sumFit


/-- Chronological successful execution with its real signed event trace, cost,
fixed output address and specified natural column values. -/
def FinishInput.ColumnRun (column : Fin dim → ℕ) : Prop :=
    ∃ z : Returns (finishExpansion signedOccurrences) pub mac state mem,
      let arena := receipt.post.arenaFor receipt.operands.length receipt.raw dim T t.val digits
      traceCost z.val.1 ≤ traceCost receipt.earlier+(alignTallies.slots+allocateTallies.slots+arena.work w receipt.operands) ∧
      (∀ e∈z.val.1,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin dim, ∀ j<w, z.val.2.2 (receipt.outputBase fields+(c.val*w+j)) =
        word w (((column c).testBit j).toNat)

/-- The selected returned memory reads the binary digit of its real column
at the fixed address reserved by the input arena. -/
def FinishInput.ColumnBit (column : Fin dim → ℕ) (z : Returns (finishExpansion signedOccurrences) pub mac state mem)
    (c : Fin dim) (j : ℕ) : Prop :=
  z.val.2.2 (receipt.outputBase fields+(c.val*w+j)) = word w (((column c).testBit j).toNat)

/-- The canonical native return written at its exact fixed address, with a
caller-specified column total proved equal to the actual current-owner sum. -/
theorem FinishInput.column_run (honest : fields.subtotals=canonicalSubtotals digits rows)
    (small : ∀ i c, rows i c < 2^digits) (sumFit : ∀ c,(∑ i, rows i c) < 2^w)
    (column : Fin dim → ℕ) (totals : ∀ c, (∑ i,rows i c)=column c) :
    receipt.ColumnRun fields column := by
  obtain ⟨z,cost,positive,out⟩ := receipt.canonical_run fields honest small sumFit
  exact ⟨z,cost,positive,fun c j hj => (out c j hj).trans (congrArg (fun x : ℕ => word w (x.testBit j).toNat) (totals c))⟩

/-- A caller's arbitrary returned suffix has the same serialized columns as
the canonical native run from its initial post-cell state. -/
theorem FinishInput.column_bits (honest : fields.subtotals=canonicalSubtotals digits rows)
    (small : ∀ i c, rows i c < 2^digits) (sumFit : ∀ c,(∑ i, rows i c) < 2^w)
    (column : Fin dim → ℕ) (totals : ∀ c, (∑ i,rows i c)=column c)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) (c : Fin dim) (j : ℕ) (hj : j<w) :
    receipt.ColumnBit fields column z c j := by
  obtain ⟨u,_,_,out⟩ := receipt.column_run fields honest small sumFit column totals
  exact (finish_eq u z) ▸ out c j hj

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalChosenFinishReceipt.lean
section

/-! # Reading the actual signed finish on supported paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots JointHeader.PositiveFields

variable {axes b h K s n w : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    (S : PositiveTeam id gen n w) (prep : S.Prefix) (ok : S.tallyReturns prep)
    (l : SignedTaskArena.Layout) (A : StartupArena)
    {T dim width : ℕ} {team : Fin T} {rows : Fin T → Fin dim → ℕ} {xs : List (List Bool)}
local notation "mac" => install gen n S.routines
local notation3 (prettyPrint := false) "before" => prep.2.val.2.2
local notation3 (prettyPrint := false) "regs" => cellBank S.pub mac prep.2.val.2.1 before

/-- On any locally successful suffix, the selected operands and aligned
allocation suffice to preserve the physical reader bank. The transmitted
subtotal bits may be arbitrary at every other team. -/
theorem readerKeptOfReceipt (receipt : FinishInput team rows width S.pub mac regs before xs)
    (post : receipt.post=l.after)
    (selected : ∀ k<l.after.start, k≠(S.pub 0).val+35 → receipt.selected k=before k)
    {entries pins : ℕ} (frame : (S.pub 0).val=A.frame) (packet : entries*w ≤ A.copied)
    (index : pins ≤ A.count) (placement : A.next ≤ l.cube.header.header)
    (kept : ReaderKept A entries pins S.memory (S.pins prep.1).val.2.2 before) :
    ReaderKept A entries pins S.memory (S.pins prep.1).val.2.2 (S.finish prep ok).val.2.2 := by
  have alloc := receipt.allocation
  have room := receipt.capacity
  rw [post] at alloc room
  exact ReaderKept.after_finish A entries pins l receipt.raw dim T team.val width S.pub mac regs receipt.bank
    S.memory (S.pins prep.1).val.2.2 before receipt.selected receipt.earlier receipt.operands xs
    receipt.prepare selected alloc (S.finish prep ok).property frame packet index placement room kept

/-- The final branch instruction consults the same team number as the
checked private-call directory. Other teams require no pin or reader
certificate for this test. -/
theorem teamOfFinishReceipt (receipt : FinishInput team rows width S.pub mac regs before xs)
    (post : receipt.post=l.after)
    (selected : ∀ k<l.after.start, k≠(S.pub 0).val+35 → receipt.selected k=before k)
    (frame : (S.pub 0).val=A.frame) (placement : A.next ≤ l.cube.header.header)
    (teamAt : (CellDispatch.Frame.ofMemory S.pub before).team=team.val) :
    ((S.finish prep ok).val.2.2 (S.pub 0).val).val=team.val := by
  have alloc := receipt.allocation
  have room := receipt.capacity
  rw [post] at alloc room
  have reflKeep : ReaderKept A 0 0 before before before := ⟨fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl⟩
  have keep := ReaderKept.after_finish A 0 0 l receipt.raw dim T team.val width S.pub mac regs receipt.bank
    before before before receipt.selected receipt.earlier receipt.operands xs receipt.prepare selected alloc
    (S.finish prep ok).property frame (by simp) (Nat.zero_le _) placement room reflKeep
  have same := keep.control 0 (by decide)
  rw [Nat.add_zero,←frame] at same
  exact (congrArg Fin.val same).trans teamAt

end RoutingISA.Evaluator.PositiveTeam

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyMaterialize
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- The lead reader receives the signed mathematical path's operands and
counts from the actual completed physical ledger and the copied chart packet.
The decoders address the bank written by this very suffix. -/
noncomputable def readerImageOfReceipt {dim b h C z n sites t link inner length B : ℕ}
    {id : TableEntry dim b h C z → ℕ} {gen : Fragment IO} {Edge : Type}
    (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    {reserve axes groups cap subt : ℕ} (fields : PositiveFields reserve axes groups cap (T+1) (par+Fintype.card J) subt)
    (rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ)
    (receipt : PositiveFields.FinishInput (0 : Fin (T+1)) rows subt S.pub (install gen n S.routines)
      (cellBank S.pub (install gen n S.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 fields.tallyWords)
    (post : receipt.post=l.after)
    (saved : ∀ k<l.after.start, k≠(S.pub 0).val+35 → receipt.selected k=p.2.val.2.2 k)
    (extension : Fin 81 → Word w) (W : Wiring T sites t bits link inner length Edge)
    (star : ℕ) (ext : Exterior T sites link → Bool) (row col : Fin bits → Bool)
    (f : BroadcastFrame) (off copied : ℕ) (hdr : List Bool)
    (tally : Tally (Fin (T+1)) (Fin par) J B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f ⟨off,copied,A.dense⟩
      packet S.pub hdr S.bank S.memory →
    (S.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row →
    S.pub 20=word w start → (S.pub 0).val=A.frame →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    A.next ≤ l.cube.header.header → bits ≤ A.count → packet.entry.length*w ≤ A.copied →
    l.endAddress w u v reader.gates < 2^w →
    ReaderKept A packet.entry.length bits S.memory (S.pins p.1).val.2.2 p.2.val.2.2 →
    fields.subtotals=PositiveFields.canonicalSubtotals subt rows →
    (∀ i c, rows i c<2^subt) → (∀ c, ∑ i,rows i c<2^w) →
    (∀ c, (∑ i,rows i c)=∑ i, DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) i c) →
    ReaderImage reader S.pub (S.finish p ok).val.2.2 row col tally.exponents (fun x ↦ ∑ a : Fin (T+1), tally.counts a x) := by
  intro u v start packet pins boot tape op frame stride extent total fit sep placed index advice endFit keep canonical small sumFit columns
  have claims : fields.tallyWords = DiagonalTallyRAM.broadcast subt rows := by
    change splitFields subt ((T+1)*(par+Fintype.card J)) (List.ofFn fields.subtotals)=_
    rw [canonical,PositiveFields.ofFn_canonicalSubtotals,splitFields_broadcast]
  have alloc := receipt.allocation
  have counts := receipt.counts
  have capacity := receipt.capacity
  rw [post] at alloc
  have aligned := (congrArg (fun fields₀ : List (List Bool) =>
    DiagonalTallyRAM.AlignedAllocationInput (l.after.arenaFor receipt.operands.length receipt.raw
      (par+Fintype.card J) (T+1) 0 subt) S.pub receipt.selected receipt.operands fields₀ l.after.descriptors) claims).mp alloc
  rw [post] at counts capacity
  exact readerImageOfPacketFinish reader S p ok l A pdim gdim teams receipt.raw subt extension W star ext row col f off copied
    hdr receipt.operands rows receipt.bank receipt.selected receipt.earlier tally boot tape op frame stride extent total fit sep
    placed index advice endFit capacity keep receipt.prepare saved aligned counts small sumFit columns

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedClaimClock.lean
section

/-! # Signed tally time and serialized words on every returning shared claim -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalResidueRAM

/-- A single team's returning aligned program writes the bits of the sum
of the actual claims in the header. Other teams may have guessed arbitrary
rows and the sum is taken at the physical machine word width. -/
theorem aligned_return_claim {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (input : AlignedAllocationInput a pub m os xs p) {es t mt}
    (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    ∀ c<a.dim, ∀ j<w, mt ((a.bitFrame w).dst+(c*w+j)) =
      word w (((∑ i : Fin a.teams,claimWord (w:=w) a.frame xs i.val c).val.testBit j).toNat) := by
  obtain ⟨_,u,mu,align,_,image,_⟩ := alignTallies_runs pub mac s m _ _ input.seed.2.1 input.seed.2.2.1
    (by have := input.frameFit; omega) (Nat.le_add_left _ _)
  change readings mu = Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  have h := input.after_align image
  obtain ⟨v,mv,_,_,_,first,rest⟩ := Runs.seq_iff.mp run
  obtain ⟨_,eq,mem⟩ := first.unique_of_deterministic (by decide) align
  subst v
  subst mv
  obtain ⟨_,q,mq,alloc,_,out,dir,frame,ptr⟩ := allocateTallies_runs a pub mac u mu p h.seed h.fit h.frameFit
  obtain ⟨z,mz,_,_,_,first,ev⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,eq,mem⟩ := first.unique_of_deterministic (by decide) alloc
  subst z
  subst mz
  have source := a.source_after_allocation pub mu mq os xs p h.fit out dir frame ptr h.operands
    h.operandsDisjoint h.broadcastDisjoint h.count h.coords h.sums h.raw h.number h.lengths
  have same := evaluateTallies_sound a pub mac q mq os xs p source ev
  obtain ⟨_,_,_,canonical,_,_,bits⟩ := evaluateTallies_runs a pub mac q mq os xs p source same
  obtain ⟨_,_,rfl⟩ := ev.unique_of_deterministic (by decide) canonical
  exact bits

end DiagonalTallyRAM

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyRAM DiagonalResidueRAM

/-- The real ID and cube-operand writer followed by the signed allocator has a
uniformly charged returning trace, even prior to checking the other teams. Its
serializer always writes the low bits of its own physically asserted column. -/
theorem FinishInput.returned {T dim width w : ℕ} {t : Fin T} {rows : Fin T → Fin dim → ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {state : Bank w} {mem : Memory w}
    {fields : List (List Bool)} (h : FinishInput t rows width pub mac state mem fields)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
    traceCost z.val.1 ≤ traceCost h.earlier+(alignTallies.slots+allocateTallies.slots+a.work w h.operands) ∧
      ∀ c : Fin dim, ∀ j<w, z.val.2.2 (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) =
        word w (((∑ i : Fin T,claimWord (w:=w) a.frame fields i.val c.val).val.testBit j).toNat) := by
  intro a
  obtain ⟨u,mu,ps,tail,order,first,aligned⟩ := Runs.seq_iff.mp (signedFinish_split.mp z.property)
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) h.prepare
  have ticks := aligned_return_cost a pub mac h.bank h.selected h.operands fields h.post.descriptors h.allocation aligned
  have bits := aligned_return_claim a pub mac h.bank h.selected h.operands fields h.post.descriptors h.allocation aligned
  refine ⟨?_,fun c j hj => ?_⟩
  · rw [order,show traceCost (h.earlier++tail)=traceCost h.earlier+traceCost tail from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add_left ticks _
  · exact (h.post.fixed_outputs h.capacity h.raw dim T t.val width w).2.2.2 ▸ bits c.val c.isLt j hj

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

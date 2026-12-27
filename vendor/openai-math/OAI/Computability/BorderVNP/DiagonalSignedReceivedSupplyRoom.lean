-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalRegisteredHostScan
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.DiagonalOwnedReportReconstruction
import OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.CubeRouteScheduledGuard
import OAI.Computability.BorderVNP.PackedGridSelectedNames
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom
import OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalOwnedControlReportSetup.lean
section

/-! # Preparing actual signed report guesses after a returning owned-control program

The compact owned rows come from the stable bundle and control producers. The
physical cell assignments are attached to those rows in that order. The signed
report setup follows from the true returned memory image and the address bounds
and delivered original-site words of the native directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open scoped Classical

/-- The report instruction and the positive native fiber use the same public
frame, seed, word bounds and genuine source reads at every possible tape. -/
theorem PreparedReportInput.reportSetup {l : ReportLayout} {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    {q : ReportCursor} {description : ℕ} (ss : List (AssignedCell l))
    (setup : PreparedReportInput pub m (ss.map AssignedCell.report) q description) :
    ReportSetup pub m q description ss :=
  ⟨setup.framePointer,setup.first,by simpa only [List.length_map] using setup.seeded,setup.frameRoom,setup.controlRoom,
    by simpa only [List.length_map] using setup.headerRoom,setup.rawRoom,setup.inputs⟩

namespace ReportDirectory

open Crossing Packing Packing.Inherited Packing.CellAddresses CellSparse
open FiniteEvaluator.OpenSuffix DiagonalTallyAllocation
open RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep

variable {D ns ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (siteOwner : Fin ns → ℕ) (state : N.Site → Site)
variable (g : ∀ c, Fin (guessedSize N cell c) → Bool)
variable (a : ∀ c, Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
variable (x : ∀ c, Fin (suppliedSize N cell c) → Bool)
variable (bottom : ℕ → List BottomReports.Bundle) (observed : ℕ → List (Bool × Option ℕ))

/-- Attach the actual private wire choices, supplied words and original box
inventory to each compact row at its own global cell. -/
noncomputable def assigned {l : ReportLayout} (cs : List (ReportCell l)) :=
  cs.map fun r => FinalCell.assignedReport N cell r.number siteID edgeID portID siteOwner state r
    (g r.number) (a r.number) (x r.number) (bottom r.number) (observed r.number)

/-- Erasing the private assignment leaves the native producer's original rows. -/
theorem assigned_report {l : ReportLayout} (cs : List (ReportCell l)) :
    (assigned N cell siteID edgeID portID siteOwner state g a x bottom observed cs).map AssignedCell.report = cs := by
  simp [assigned,FinalCell.assignedReport,List.map_map,Function.comp_def]

variable {w : ℕ} {p : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {l : ReportLayout} {q : ReportCursor}

/-- Every actual four-stage control return with its proved image enters signed
report preparation on the compact directory's real header, source and count
tables. No prior report choices are used in the source-read certification. -/
theorem setup_after_controls (d : BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (sortWidth description : ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (ret : Returns controls p mac s m) :
    let H : Inputs := ⟨d,BundleDirectory.groups owner fun j => (source j).header,sortWidth,rows⟩
    let raw := hostImage (p 0).val (readings m)
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    let ss := assigned N cell siteID edgeID portID siteOwner state g a x bottom observed cs
    H.ReturnImage ret → Bindings pre d rows l → (p 0).val=l.frame → l.seed q (raw (l.frame+90)) raw →
    rows.Room w → l.ScannerControls raw → l.control+28 ≤ banks.bankStart →
    (l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control) →
    (∀ j, (∃ c∈cs, (owner j).val=c.number) → (source j).delivered l description raw ∧ (source j).SiteRoom l w description) →
    l.fieldWidth ≤ w → l.parameters+l.gadgets < 2^w → l.fieldWidth+l.bodyCap < 2^w → post.fresh < 2^w →
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
    (∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w) → ReportSetup p ret.val.2.2 q description ss := by
  intro H raw middle cs ss actual bind fp seed room ctrl controlBefore apart delivered width coord rawRoom space alloc slots endFit
  have image : readings ret.val.2.2=rows.published middle := actual.2.2
  have real := preparedInput_owned d rows owner source raw counts bind fp seed room ctrl controlBefore apart
    delivered width coord rawRoom space alloc slots endFit image
  have original := assigned_report N cell siteID edgeID portID siteOwner state g a x bottom observed cs
  exact PreparedReportInput.reportSetup ss (original.symm ▸ real)

end ReportDirectory
end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLocalReportSetup.lean
section

/-! # Physical per-team report data on every chronological choice

The owned directory supplies the same cell descriptors on each control return.
The serializer reads the memory left by the report run for the chosen private
rows, so its fitting conditions can use the corresponding native return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA

/-- Recover the input of the executable report traversal from the physical
allocation, forgetting only the logical native assignments attached to its cells. -/
theorem ReportSetup.preparedInput {l : ReportLayout} {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    {q : ReportCursor} {description : ℕ} {ss : List (AssignedCell l)} (setup : ReportSetup pub m q description ss) :
    PreparedReportInput pub m (ss.map AssignedCell.report) q description :=
  ⟨setup.framePointer,setup.priorZero,by simpa only [List.length_map] using setup.seeded,setup.frameRoom,setup.controlRoom,
    by simpa only [List.length_map] using setup.headersRoom,setup.rawRoom,setup.arena⟩

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports

/-- Install the actual cell list from the owned directory. Every private row
choice runs on the genuine control return and supplies its own post-report
registers and memory to the sparse serializer. -/
noncomputable def LocalReportData.ofReportSetup {l : ReportLayout} {w : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} (cs : List (ReportCell l))
    (cursor : ReportCursor) (description : ℕ)
    (ss : (d : Returns controls pub mac s m) → List (AssignedCell l))
    (actual : ∀ d, (ss d).map AssignedCell.report=cs)
    (setup : ∀ d, ReportSetup pub d.val.2.2 cursor description (ss d))
    (arguments : ∀ (d : Returns controls pub mac s m) (r : Returns prepareCellReports pub mac d.val.2.1 d.val.2.2),
      ArgumentInput pub mac r.val.2.1 r.val.2.2) : LocalReportData pub mac s m where
  layout := l
  cells := cs
  cursor := cursor
  description := description
  seed d := actual d ▸ (setup d).preparedInput
  argumentsFit d rows := arguments d (assignedReportReturnEquiv (actual d ▸ (setup d).preparedInput) mac d.val.2.1 rows)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedReportEntry.lean
section

/-! # Seeding the genuine signed cell-report directory on the native control return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation DiagonalTallyCellReports
open ReportDirectory TeamContraction.JointHeader

variable (t : Layout) {w team frame offsets control live ports bundles b : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (source : Fin bundles → ReportBundle)

local_atom "r" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "d" => t.bundleLayout frame control bundles
local_atom "rows" => t.controlRows team frame offsets control live ports

/-- The actual directory layout identifies all row and bundle pointers. The
physical cell count can be strictly smaller than its padded table capacity. -/
theorem Layout.signedReportBindings (room : t.OpenRoom frame offsets control live ports bundles (2^b) w) :
    Bindings t.before d rows r :=
  ⟨rfl,room.cells,room.bundles,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Recover the descriptor, true zero address and parameter dimension from the
parsed tally frame and the same installed lookup deck used by the signed suffix. -/
theorem Layout.signedReportWords {n b' h K s reserve axes groups cap width : ℕ} {pub : Arg → Word w}
    {mem : Memory w} {P : CubePacket.Inputs n b' h K s ℕ} {id : TableEntry n b' h K s → ℕ}
    {p : PositiveFields reserve axes groups cap t.cube.teams t.dim width} {raw : ℕ}
    (ptr : (pub 0).val=frame) (seed : HeaderSeed t p pub raw team mem)
    (deck : CubePacket.WordPrepared P id pub mem) (zeroAddr : P.frame.zeroAddr=t.cube.stop) :
    readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters := by
  rw [←ptr]
  exact ⟨seed.seed.words.1,deck.frame.2.2.2.2.2.1.trans zeroAddr,seed.parameters⟩

variable {m : ℕ → ℕ}
variable (place : OpenSuffix.Placement (t.openInputs team frame offsets control live ports bundles b owner
    (fun j => (source j).header)) t.cube t.before frame m)
variable (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)

include place in
/-- Genuine host cable writes target the receiver banks. The reference frame,
geometry counters, and low control table retain their original values. -/
theorem Layout.signedHostWord (x : ℕ) (low : x<t.cube.cellBank) : OpenSuffix.hostImage frame m x=m x := by
  have destination := CubeAllocation.host_dest t.cube frame m place.pointer place.bank place.ends
  exact HostScatter.Layout.prefix_outside _ _ _ _ (fun i hi side own => .inl (low.trans_le (destination i hi side own).1))

include room place in
/-- Read all thirteen report seed words and four scanner controls on the actual
post-host image. The value of count word 90 is then supplied by the real cell
control publisher. -/
theorem Layout.signedReportSeed (base : m (frame+92)=control)
    (inputs : m (frame+44)=t.after.descriptors ∧ m (frame+81)=t.cube.stop ∧ m (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) :
    let host := OpenSuffix.hostImage frame m
    (r).seed t.after.reportCursor (host (frame+90)) host ∧ (r).ScannerControls host := by
  intro host
  have bank := t.open_table_order.2.1
  have primary := room.primary
  have upper := room.controlEnd.trans t.open_table_order.1
  have field (i : ℕ) (hi : i<112) : host (frame+i)=m (frame+i) :=
    t.signedHostWord owner source place _ (by omega)
  have word (i : Fin 37) : host (control+i.val)=t.controls i.val :=
    (t.signedHostWord owner source place _ (by have := i.isLt; omega)).trans (ctl i)
  refine ⟨⟨(field 92 (by decide)).trans base,rfl,(field 95 (by decide)).trans inputs.2.2,
    (field 81 (by decide)).trans inputs.2.1,(field 44 (by decide)).trans inputs.1,
    word 17,word 19,word 22,word 23,word 24,word 25,word 26,word 27⟩,
    ⟨word 12,word 13,word 14,word 7⟩⟩

include room place in
/-- Allocate the report cells that the genuine sorted directory actually owns,
using the physical receiver extent and the true global one-copy source bounds. -/
theorem Layout.signedDirectoryAllocation (axis : Fin (t.cube.n+1))
    (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
    (receive : ∀ c : Fin t.cube.cells, m (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses) :
    let host := OpenSuffix.hostImage frame m
    let cs := directoryCells d rows r owner source (grouped d owner source host) counts
    ReportAllocation t.before t.after (t.cube.cellWriter frame control axis) r cs t.after.reportCursor := by
  intro host cs
  have order := t.open_table_order
  have primary := room.primary
  have offsetTop := room.offsetsEnd
  have after : t.before.limit ≤ t.after.start := by
    change t.before.limit ≤ t.before.limit+3*t.cube.cells+7*t.cube.cells+
      t.p.scratchStride*t.cube.cells+t.p.burstStride*t.cube.cells
    omega
  have past : t.cube.stop ≤ t.before.start := by
    apply LE.le.trans _ t.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  apply allocation_le t.before t.after (t.cube.cellWriter frame control axis) d rows frame control t.p.parameters
    t.p.siteWidth t.p.bodyCap t.cube.stop (t.signedReportBindings room) owner source host counts le_rfl room.cells rfl
    (by change frame+96 ≤ t.cube.cellBank; omega) past after (order.2.1.trans order.2.2)
    (offsetTop.trans order.2.2) _ _ supp room.bundles marks expanded
  · intro c
    change host (t.cube.hostDirectory+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride
    have hc : c.val < t.cube.cells := c.isLt
    have hd := order.2.1
    exact (t.signedHostWord owner source place _ (by omega)).trans (place.bank c.val hc)
  · intro c
    change OpenSuffix.hostImage frame m (offsets+2*t.cube.cables+c.val)+_ ≤ t.cube.cellStride
    have hc : c.val < t.cube.cells := c.isLt
    rw [t.signedHostWord owner source place (offsets+2*t.cube.cables+c.val) (by omega)]
    exact receive c

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedReportSetup.lean
section

/-! # The real signed report setup on each returning owned control path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation DiagonalTallyCellReports
open ReportDirectory TeamContraction.JointHeader DiagonalResidueRAM Crossing Packing.Inherited Packing.CellAddresses CellSparse
open RoutingISA.Evaluator

variable {D ns ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
    (portID : P ↪ Fin np) (siteOwner : Fin ns → ℕ) (state : N.Site → Site)
    (g : ∀ c, Fin (guessedSize N cell c) → Bool)
    (a : ∀ c, Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : ∀ c, Fin (suppliedSize N cell c) → Bool)
    (bottom : ℕ → List BottomReports.Bundle) (observed : ℕ → List (Bool × Option ℕ))

variable (t : Layout) {w team frame offsets control live ports bundles b : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (source : Fin bundles → ReportBundle)
variable (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {mem : Memory w}

local_atom "r" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "d" => t.bundleLayout frame control bundles
local_atom "rows" => t.controlRows team frame offsets control live ports
local_atom "H" => t.openInputs team frame offsets control live ports bundles b owner (ReportBundle.header ∘ source)
local_atom "host" => OpenSuffix.hostImage frame (readings mem)
local_atom "cs" => directoryCells d rows r owner source (grouped d owner source host) counts

/-- Any authentic return of the four control stages supplies the signed report
input for precisely its owned cells. The original site strings and private
sizes are checked only where the native traversal reads them. -/
theorem Layout.signedReportSetup (axis : Fin (t.cube.n+1)) (description : ℕ)
    (ret : Returns SignedPrep.controls pub mac s mem)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (place : OpenSuffix.Placement H t.cube t.before frame (readings mem))
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (base : (pub 0).val=frame) (ctrlAt : readings mem (frame+92)=control)
    (inputs : readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, readings mem (control+i.val)=t.controls i.val) (frameEnd : frame+112 ≤ control)
    (receive : ∀ c : Fin t.cube.cells, readings mem (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses)
    (delivered : ∀ j,(∃ c∈cs,(owner j).val=c.number) → (source j).delivered r description host ∧
      (source j).SiteRoom r w description)
    (intervals : SiteIntervals cs description t.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : t.p.siteWidth ≤ w) (sourceFit : t.p.siteWidth+t.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : t.endAddress w u v k<2^w) :
    ReportSetup pub ret.val.2.2 t.after.reportCursor description
      (assigned N cell siteID edgeID portID siteOwner state g a x bottom observed cs) := by
  have returned := (OpenSuffix.control_return_facts H ready ret).2
  obtain ⟨seed,controls⟩ := t.signedReportSeed owner source place room ctrlAt inputs ctl
  have alloc := t.signedDirectoryAllocation owner source place room axis counts receive supp marks expanded
  have controlBound := room.controlEnd.trans t.open_table_order.1
  have space : t.after.fresh<2^w ∧ t.dim<2^w := by
    unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits AfterTasks.localBase at endFit
    omega
  have actual := setup_after_controls (banks:=t.cube.cellWriter frame control axis) (pre:=t.before) (post:=t.after) (l:=r) (q:=t.after.reportCursor) N cell siteID edgeID portID siteOwner state g a x bottom observed d rows owner source
    (2^b) description counts ret
  dsimp only at actual
  rw [base] at actual
  exact actual returned (t.signedReportBindings room) rfl seed (room.controls_fit team) controls
    (by change control+28 ≤ t.cube.cellBank; omega) (.inr (by change frame+96 ≤ control; omega))
    delivered widthFit space.2 sourceFit space.1 alloc intervals privateFit

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPhysicalReportData.lean
section

/-! # Physical local report rows and the sparse continuation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation DiagonalTallyCellReports
open ReportDirectory TeamContraction.JointHeader DiagonalResidueRAM Crossing Packing.Inherited Packing.CellAddresses CellSparse
open RoutingISA.Evaluator

variable (t : Layout) {w team frame offsets control live ports bundles b : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (source : Fin bundles → ReportBundle)
variable (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {mem : Memory w}

local_atom "r" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "d" => t.bundleLayout frame control bundles
local_atom "rows" => t.controlRows team frame offsets control live ports
local_atom "H" => t.openInputs team frame offsets control live ports bundles b owner (ReportBundle.header ∘ source)
local_atom "host" => OpenSuffix.hostImage frame (readings mem)
local_atom "cs" => directoryCells d rows r owner source (grouped d owner source host) counts

/-- The returned controls supply a fitted report scan and the true allocation
before the private report digits or the sparse argument have been chosen. -/
theorem Layout.signedReportPreparation (axis : Fin (t.cube.n+1)) (description : ℕ)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (place : OpenSuffix.Placement H t.cube t.before frame (readings mem))
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (base : (pub 0).val=frame) (ctrlAt : readings mem (frame+92)=control)
    (inputs : readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, readings mem (control+i.val)=t.controls i.val) (frameEnd : frame+112 ≤ control)
    (receive : ∀ c : Fin t.cube.cells, readings mem (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses)
    (delivered : ∀ j,(∃ c∈cs,(owner j).val=c.number) → (source j).delivered r description host ∧
      (source j).SiteRoom r w description)
    (intervals : SiteIntervals cs description t.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : t.p.siteWidth ≤ w) (sourceFit : t.p.siteWidth+t.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : t.endAddress w u v k<2^w)
    : ReportAllocation t.before t.after (t.cube.cellWriter frame control axis) r cs t.after.reportCursor ∧
      ∀ ret : Returns SignedPrep.controls pub mac s mem,
        PreparedReportInput pub ret.val.2.2 cs t.after.reportCursor description := by
  classical
  have alloc := t.signedDirectoryAllocation owner source place room axis counts receive supp marks expanded
  refine ⟨alloc,?_⟩
  intro ret
  obtain ⟨seed,controls⟩ := t.signedReportSeed owner source place room ctrlAt inputs ctl
  have controlBound := room.controlEnd.trans t.open_table_order.1
  have space : t.after.fresh<2^w ∧ t.dim<2^w := by
    unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits AfterTasks.localBase at endFit
    omega
  have image := (OpenSuffix.control_return_facts H ready ret).2.2.2
  change readings ret.val.2.2=(rows).published (grouped d owner source (OpenSuffix.hostImage (pub 0).val (readings mem))) at image
  rw [base] at image
  exact ReportDirectory.preparedInput_owned (banks:=t.cube.cellWriter frame control axis) (pre:=t.before) (post:=t.after)
    (l:=r) (q:=t.after.reportCursor) d rows owner source host counts (t.signedReportBindings room) base seed
    (room.controls_fit team) controls (by change control+28≤t.cube.cellBank; omega)
    (.inr (by change frame+96≤control; omega)) delivered widthFit space.2 sourceFit space.1
    alloc intervals privateFit image

/-- Construct the genuine per-team report directory immediately after its own
control scans. The original bundles and all received header widths determine
the cell list before any report digits or sparse calls have been sampled. -/
noncomputable def Layout.signedLocalReportData (axis : Fin (t.cube.n+1)) (description : ℕ)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (place : OpenSuffix.Placement H t.cube t.before frame (readings mem))
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (base : (pub 0).val=frame) (ctrlAt : readings mem (frame+92)=control)
    (inputs : readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, readings mem (control+i.val)=t.controls i.val) (frameEnd : frame+112 ≤ control)
    (receive : ∀ c : Fin t.cube.cells, readings mem (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses)
    (delivered : ∀ j,(∃ c∈cs,(owner j).val=c.number) → (source j).delivered r description host ∧
      (source j).SiteRoom r w description)
    (intervals : SiteIntervals cs description t.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : t.p.siteWidth ≤ w) (sourceFit : t.p.siteWidth+t.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : t.endAddress w u v k<2^w)
    (arguments : ∀ (ret : Returns SignedPrep.controls pub mac s mem)
      (report : Returns prepareCellReports pub mac ret.val.2.1 ret.val.2.2),
      Nonempty (SignedPrep.ArgumentInput pub mac report.val.2.1 report.val.2.2)) :
    SignedPrep.LocalReportData pub mac s mem := by
  classical
  have prepared := (t.signedReportPreparation (mac:=mac) (s:=s) owner source counts axis description ready place room base ctrlAt inputs
    ctl frameEnd receive supp marks expanded delivered intervals privateFit widthFit sourceFit endFit).2
  exact ⟨r,cs,t.after.reportCursor,description,prepared,fun ret choices =>
    (arguments ret (assignedReportReturnEquiv (prepared ret) mac ret.val.2.1 choices)).some⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveCoreSignedDirectory.lean
section

/-! # Global original-cell ordinals at the actual signed arena's host and bundle boundaries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory Cube.Physical.NativeAssignments

variable (t : Layout) {frame offsets control live ports bundles b T : ℕ}
    (host : Fin bundles → Fin t.cube.cells) (source : Fin T → Fin bundles → ReportBundle)
    (m : Fin T → ℕ → ℕ)

local notation3 "D" => t.bundleLayout frame control bundles
local notation3 "rows" u => t.controlRows (Fin.val u) frame offsets control live ports
local notation3 "before" u => OpenSuffix.hostImage frame (m u)
local notation3 "report" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable (place : ∀ u : Fin T, OpenSuffix.Placement
    (t.openInputs u.val frame offsets control live ports bundles b host (fun j => (source u j).header))
    t.cube t.before frame (m u))

include place in
/-- The first word of the installed host-directory record survives the cable
scatter and stable bundle publication. It is the exact owner word read while
enumerating the compact report rows. -/
theorem Layout.receivedOwnerWord (u : Fin T) (c : Fin t.cube.cells) :
    (rows u).owner (grouped D host (source u) (before u)) c.val = m u (t.cube.hostDirectory+2*c.val) := by
  let address := t.cube.hostDirectory+2*c.val
  have limit : address<t.cube.cellBank := by
    have := t.open_table_order.2.1
    have := c.isLt
    dsimp [address]
    omega
  exact t.open_bundle_low (team:=u.val) (b:=b) host (fun j => (source u j).header) (place u) address limit

variable (team : Fin t.cube.cells → Fin T) (installed : ∀ u (c : Fin t.cube.cells),
    m u (t.cube.hostDirectory+2*c.val)=(team c).val)
    (digits : Fin T → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

/-- The actual signed report layout on all teams, including empty owned rows,
with its global bijection derived from the original physical owner column. -/
noncomputable def Layout.receivedRows : ReceivedRows (fun _ : Fin T => report) t.cube.cells :=
  ReceivedRows.ofDirectories _ (fun _ => D) (fun u => rows u) (fun _ => host) source (fun u => before u)
    digits team (fun _ => rfl) (fun _ => rfl)
    (fun u c => (t.receivedOwnerWord host source m place u c).trans (installed u c))

local_atom "actualRows" => t.receivedRows (b:=b) (frame:=frame) (offsets:=offsets) (control:=control) (ports:=ports) (live:=live) host source m place team installed digits

/-- The compact ordinal on this actual arena belongs to its executing team. -/
theorem Layout.receivedRows_owner (u : Fin T) (i : Fin ((actualRows).cells u).length) :
    team ((actualRows).order ⟨u,i⟩)=u :=
  ReceivedRows.ofDirectories_owner (fun _ : Fin T => report) (fun _ => D) (fun u => rows u) (fun _ => host)
    source (fun u => before u) digits team (fun _ => rfl) (fun _ => rfl)
    (fun u c => (t.receivedOwnerWord host source m place u c).trans (installed u c)) u i

/-- The actual stable producer chooses the original one-copy sources of this
global cell in their source order. -/
theorem Layout.receivedRows_bundles (u : Fin T) (i : Fin ((actualRows).cells u).length) :
    (((actualRows).cells u).get i).bundles =
      (Packing.BundleDirectory.sourceRows host ((actualRows).order ⟨u,i⟩).val).map (source u) :=
  ReceivedRows.ofDirectories_bundles (fun _ : Fin T => report) (fun _ => D) (fun u => rows u) (fun _ => host)
    source (fun u => before u) digits team (fun _ => rfl) (fun _ => rfl)
    (fun u c => (t.receivedOwnerWord host source m place u c).trans (installed u c)) u i

/-- The owner's value on the owned traversal's output comes from the actual
directory entry computed by the native schedule, at the same global cell. -/
theorem Layout.retainedOwner {R : ℕ} {axis : Fin (t.cube.n+1)} {input initial written returned : ℕ → ℕ}
    (entry : Evaluator.NativeEntry t.cube frame control axis R input initial written)
    (retention : CubeAllocation.HostRetention t.cube frame initial written returned) (c : Fin t.cube.cells) :
    returned (t.cube.hostDirectory+2*c.val)=(t.cube.receivingOwner frame axis R input c.val).val := by
  obtain ⟨_,_,directory⟩ := entry.image
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := t.cube.writer_order
  have bound := c.isLt
  have saved := retention.tables (t.cube.hostDirectory+2*c.val) (by omega) (by omega)
  exact saved.trans (by simpa only [Nat.mul_comm c.val 2] using (directory.hostRows c.val bound).1)

/-- Construct the global row bijection directly on the installed receiving
owner of the native header and its actual retained host-table words. -/
noncomputable def Layout.receivedEntryRows {R : ℕ} (axis : Fin (t.cube.n+1))
    (payload : Fin (R+1) → Fin bundles → ReportBundle)
    (returned initial written : Fin (R+1) → ℕ → ℕ) (input : ℕ → ℕ)
    (placed : ∀ u, OpenSuffix.Placement (t.openInputs u.val frame offsets control live ports bundles b host
      (fun j => (payload u j).header)) t.cube t.before frame (returned u))
    (entry : ∀ u, Evaluator.NativeEntry t.cube frame control axis R input (initial u) (written u))
    (retention : ∀ u, CubeAllocation.HostRetention t.cube frame (initial u) (written u) (returned u))
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    ReceivedRows (fun _ : Fin (R+1) => report) t.cube.cells :=
  t.receivedRows host payload returned placed (fun c => t.cube.receivingOwner frame axis R input c.val)
    (fun u => t.retainedOwner (entry u) (retention u)) counts

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalActualSourceCellAllocation.lean
section

/-! # Allocation of the original signed report rows in the installed cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.SignedTaskArena

open Packing BundleDirectory DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory
open private sourceLocalOrder from OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup

variable (t : Layout) {frame control bundles : ℕ}
    (home : Fin bundles → Fin t.cube.cells) (source : Fin bundles → ReportBundle)
    (team : Fin t.cube.cells → Fin t.cube.teams) (who : ℕ → ℕ)
    (assigned : ∀ c : Fin t.cube.cells, who c.val=(team c).val) (supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local_atom "chart" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "bank" => fun c => t.cube.cellBank+c*t.cube.cellStride

include assigned in
/-- The stable original-bundle grouping fits the physical report allocation on
each selected team, including a team with an empty ownership fiber. -/
theorem Layout.sourceCellsAllocation (u : Fin t.cube.teams) (axis : Fin (t.cube.n+1))
    (frameBefore : frame+96 ≤ t.cube.cellBank) (cells : t.cube.cells ≤ t.p.report.cells)
    (bundlesFit : bundles ≤ t.p.report.bundles)
    (receive : ∀ c : Fin t.cube.cells, supply c.val+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((sourceRows home c.val).map source)) ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((sourceRows home c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j, (source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j, (source j).useCount) ≤ t.p.report.uses) :
    ReportAllocation t.before t.after (t.cube.cellWriter frame control axis) chart
      (sourceCells chart home source u.val who bank supply privateWidth digits) t.after.reportCursor := by
  let cs := sourceCells chart home source u.val who bank supply privateWidth digits
  let charts := fun _ : Fin t.cube.teams => chart
  let ordinal := sourceLocalOrder charts home source team who assigned bank supply privateWidth (fun _ => digits) u
  let rc := receivedSourceRows charts home source team who assigned bank supply privateWidth (fun _ => digits)
  have number (i : Fin cs.length) : cs[i].number=(ordinal i).val.val := rc.number u i
  have grouped (i : Fin cs.length) : cs[i].bundles=(sourceRows home (ordinal i).val.val).map source := by
    rw [←number i]
    have member : cs[i] ∈ cs := List.getElem_mem i.isLt
    obtain ⟨c,_,eq⟩ := List.mem_map.mp member
    exact (congrArg (fun row : ReportCell chart => row.bundles=(sourceRows home row.number).map source) eq).mp rfl
  have after : t.before.limit ≤ t.after.start := by
    change t.before.limit ≤ t.before.limit+3*t.cube.cells+7*t.cube.cells+
      t.p.scratchStride*t.cube.cells+t.p.burstStride*t.cube.cells
    omega
  have past : t.cube.stop ≤ t.before.start := by
    apply LE.le.trans _ t.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  apply ReportAllocation.of_sourceRows_le t.before t.after (t.cube.cellWriter frame control axis)
    frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop cs home team u ordinal source
    number grouped le_rfl cells rfl frameBefore past after _ supp bundlesFit marks expanded
  intro c hc
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  exact ⟨rfl,receive ⟨j,List.mem_range.mp (List.mem_filter.mp hj).1⟩⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedFrozenReportRows.lean
section

/-! # Signed report inputs for alternative claims on one physical geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator DiagonalTallyCellReports ReportDirectory Evaluator Packing Packing.BottomReports RoutingOutputs
open Evaluator.SignedPrep DiagonalTallyAllocation
open scoped Classical

variable (t : Layout) {frame origin ports bundles R b w : ℕ} (team : Fin (R+1))
    (axis : Fin (t.cube.n+1)) (owner : Fin bundles → Fin t.cube.cells)
local_atom "table" => bases origin t.cube.cables t.cube.cells bundles
local_atom "control" => controlsBase origin t.cube.cables t.cube.cells bundles ports
local_atom "rows" => t.controlRows team.val frame (Bases.ends table) control (Bases.livePairs table) ports
local_atom "dir" => t.bundleLayout frame control bundles
local_atom "report" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "room" => t.OpenRoom frame (Bases.ends table) control (Bases.livePairs table) ports bundles (2^b) w
local notation3 (prettyPrint := false) "open₀" f => t.openInputs team.val frame (Bases.ends table) control (Bases.livePairs table) ports bundles b owner (fun j => (f j).header)
local_atom "middle" => (fun (f : Fin bundles → ReportBundle) (m : ℕ → ℕ) => grouped dir owner f (OpenSuffix.hostImage frame m))

/-- The entry, owned return and stable grouping recover the team number and
both widths of each cell from the original geometry, while its bank pointer
is the explicit affine address of the physical receiving cell. -/
theorem Layout.signedReportColumns (f : Fin bundles → ReportBundle) (input initial written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame control axis R input initial written)
    (keep : CubeAllocation.HostRetention t.cube frame initial written returned)
    (place : OpenSuffix.Placement (open₀ f) t.cube t.before frame returned) (space : room)
    (c : Fin t.cube.cells) :
    (rows).owner (middle f returned) c.val=(t.cube.receivingOwner frame axis R input c.val).val ∧
    (middle f returned) ((rows).banks+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride ∧
    (middle f returned) ((rows).offsets+2*(rows).cables+c.val)=initial ((table).ends+2*t.cube.cables+c.val) ∧
    (middle f returned) ((rows).live+2*(rows).ports+c.val)=initial ((table).livePairs+2*ports+c.val) := by
  obtain ⟨owned,bank,sup⟩ := t.open_report_sources owner (fun j => (f j).header) place space axis entry keep
    (space.routing_width_end rfl) c.val c.isLt
  refine ⟨owned,bank,sup,?_⟩
  let a := (table).livePairs+2*ports+c.val
  have stop : a<t.cube.header.header := by
    have h := space.controlEnd
    have hc := c.isLt
    dsimp only [a,controlsBase] at *
    omega
  exact (t.open_bundle_low (team:=team.val) (b:=b) owner (fun j => (f j).header) place a
    (stop.trans_le t.open_table_order.1)).trans
    (keep.geometry space.liveLow a (by dsimp only [a]; omega) stop)

variable (header : Fin bundles → Packing.BottomReports.BundleHeader)
    (body original : Fin bundles → List CellSparse.Factor)
local notation3 (prettyPrint := false) "payload" src => fun j => physicalBundle (header j) (body j) (original j) (src j)

/-- Each guess and shared subtotal claim may give the teams different
private banks. The common selected lengths, labels and original widths force
the same native row order, IDs, factors and use positions on every return. -/
theorem Layout.same_signed_report_rows (left right : Fin bundles → ℕ → Bool)
    (p₁ a₁ wr₁ out₁ p₂ a₂ wr₂ out₂ : ℕ → ℕ)
    (entry₁ : NativeEntry t.cube frame control axis R p₁ a₁ wr₁)
    (entry₂ : NativeEntry t.cube frame control axis R p₂ a₂ wr₂)
    (keep₁ : CubeAllocation.HostRetention t.cube frame a₁ wr₁ out₁)
    (keep₂ : CubeAllocation.HostRetention t.cube frame a₂ wr₂ out₂)
    (place₁ : OpenSuffix.Placement (open₀ (payload left)) t.cube t.before frame out₁)
    (place₂ : OpenSuffix.Placement (open₀ (payload right)) t.cube t.before frame out₂)
    (space : room) (positive : 0<t.cube.header.d)
    (lengths : Sym2 (Fin t.cube.header.d) → Fin (t.cube.n+1) → ℕ)
    (stored₁ : CubeLengths.StoredRows p₁ (t.cube.header.header+13+t.cube.header.entries) lengths)
    (stored₂ : CubeLengths.StoredRows p₂ (t.cube.header.header+13+t.cube.header.entries) lengths)
    (measures : ∀ c<t.cube.cells, p₁ (t.cube.publicBase+c)=p₂ (t.cube.publicBase+c) ∧
      p₁ (t.cube.demands+c)=p₂ (t.cube.demands+c))
    (widths : ∀ c : Fin t.cube.cells, a₁ ((table).ends+2*t.cube.cables+c.val)=a₂ ((table).ends+2*t.cube.cables+c.val) ∧
      a₁ ((table).livePairs+2*ports+c.val)=a₂ ((table).livePairs+2*ports+c.val))
    (x y : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells dir rows report owner (payload left) (middle (payload left) out₁) x)
      (directoryCells dir rows report owner (payload right) (middle (payload right) out₂) y) := by
  have owned := (common_owners t.cube frame axis R positive lengths stored₁ stored₂ measures).2.2
  have col₁ := t.signedReportColumns team axis owner (payload left) p₁ a₁ wr₁ out₁ entry₁ keep₁ place₁ space
  have col₂ := t.signedReportColumns team axis owner (payload right) p₂ a₂ wr₂ out₂ entry₂ keep₂ place₂ space
  refine directoryCells_same_reports (l := report) (k := report) dir dir rows rows owner owner (payload left) (payload right)
    (middle (payload left) out₁) (middle (payload right) out₂) x y rfl ?_ rfl (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl⟩)
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro c hc
    have lhs := (col₁ ⟨c,hc⟩).1
    have rhs := (col₂ ⟨c,hc⟩).1
    rw [lhs,rhs,owned c hc]
  · intro c hc
    exact (col₁ ⟨c,hc⟩).2.1.trans (col₂ ⟨c,hc⟩).2.1.symm
  · intro c hc
    exact (col₁ ⟨c,hc⟩).2.2.1.trans ((widths ⟨c,hc⟩).1.trans (col₂ ⟨c,hc⟩).2.2.1.symm)
  · intro c hc
    exact (col₁ ⟨c,hc⟩).2.2.2.trans ((widths ⟨c,hc⟩).2.trans (col₂ ⟨c,hc⟩).2.2.2.symm)


/-- The fixed source rows used by the exterior decoder contain the original
headers, factors and use positions even on paths with arbitrary proposed
report bits. The source list is defined directly on the mathematical cells. -/
theorem Layout.signedReport_sourceCells (src : Fin bundles → ℕ → Bool)
    (input initial written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame control axis R input initial written)
    (keep : CubeAllocation.HostRetention t.cube frame initial written returned)
    (place : OpenSuffix.Placement (open₀ (payload src)) t.cube t.before frame returned)
    (space : room) (who supply privateWidth : ℕ → ℕ)
    (chosen : ∀ c : Fin t.cube.cells, (t.cube.receivingOwner frame axis R input c.val).val=who c.val)
    (widths : ∀ c : Fin t.cube.cells, initial ((table).ends+2*t.cube.cables+c.val)=supply c.val ∧
      initial ((table).livePairs+2*ports+c.val)=privateWidth c.val)
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells dir rows report owner (payload src) (middle (payload src) returned) digits)
      (sourceCells report owner (payload (fun _ _ => false)) team.val who
        (fun c => t.cube.cellBank+c*t.cube.cellStride) supply privateWidth (fun _ _ _ => false)) := by
  let empty : Fin bundles → ℕ → Bool := fun _ _ => false
  let zero : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool := fun _ _ _ => false
  have col := t.signedReportColumns team axis owner (payload empty) input initial written returned entry keep place space
  have unfilled := directoryCells_sourceCells report dir rows owner (payload empty) (middle (payload empty) returned)
    rfl who (fun c => t.cube.cellBank+c*t.cube.cellStride) supply privateWidth zero (fun c hc =>
      let i : Fin t.cube.cells := ⟨c,hc⟩
      ⟨(col i).1.trans (chosen i),(col i).2.1,(col i).2.2.1.trans (widths i).1,(col i).2.2.2.trans (widths i).2⟩)
  have same := directoryCells_same_reports (l := report) (k := report) dir dir rows rows owner owner (payload src) (payload empty)
    (middle (payload src) returned) (middle (payload empty) returned) digits zero rfl
    ⟨rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩ rfl (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl⟩)
  rw [unfilled] at same
  exact same

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOneTeamOpenedReports.lean
section

/-! # A single local opened report and the original source state it represents -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator Evaluator Evaluator.SignedPrep
open Packing Packing.BottomReports Packing.RoutingOutputs DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open scoped Classical

variable {R J : ℕ} (t : Layout) (u : Fin (R+1)) (frame origin ports : ℕ)
    (home : Fin J → Fin t.cube.cells) (header : Fin J → BundleHeader)
    (body factors : Fin J → List CellSparse.Factor) (who supply wire : ℕ → ℕ) (w : ℕ)
local_atom "table" => bases origin t.cube.cables t.cube.cells J
local_atom "ctl" => controlsBase origin t.cube.cables t.cube.cells J ports
local_atom "rep" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "directory" => t.bundleLayout frame ctl J
local_atom "rows" => t.controlRows u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports
local notation3 (prettyPrint := false) "packet" bits => fun j : Fin J => physicalBundle (header j) (body j) (factors j) (bits j)

/-- The single team's native state from writer entry through its directory
opening. The owner and width fields identify its actual published columns. -/
structure SingleOpenedReport where
  /-- Depth of the padded original bundle directory. -/
  bits : ℕ
  /-- Memory used to decode the receiving owner of each physical cell. -/
  input : ℕ → ℕ
  /-- Memory after publishing the geometry and the two per-cell width columns. -/
  published : ℕ → ℕ
  /-- Entry-writer memory whose retained tables are available to the owning team. -/
  written : ℕ → ℕ
  /-- Memory returned by this team’s owned traversal. -/
  owned : ℕ → ℕ
  /-- Coordinate of the cube declaration recovered by this team. -/
  axis : Fin (t.cube.n+1)
  /-- Bits read at each original bundle’s local input bank. -/
  bank : Fin J → ℕ → Bool
  /-- Count digits assigned to the native rows in global cell order. -/
  counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool
  entry : NativeEntry t.cube frame ctl axis R input published written
  keep : CubeAllocation.HostRetention t.cube frame published written owned
  placement : OpenSuffix.Placement
    (t.openInputs u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports J bits home (ReportBundle.header ∘ (packet bank)))
    t.cube t.before frame owned
  room : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) ports J (2^bits) w
  selected : ∀ c : Fin t.cube.cells, (t.cube.receivingOwner frame axis R input c.val).val=who c.val
  widths : ∀ c : Fin t.cube.cells, published ((table).ends+2*t.cube.cables+c.val)=supply c.val ∧
    published ((table).livePairs+2*ports+c.val)=wire c.val

variable {t u frame origin ports home header body factors who supply wire w}
    (o : SingleOpenedReport (R:=R) (J:=J) t u frame origin ports home header body factors who supply wire w)

/-- The installed local list comes from the actual post-open bank and stable
source ordering. Its digits and sampled bundle bank are those of this team. -/
noncomputable def SingleOpenedReport.cells : List (ReportCell rep) :=
  directoryCells directory rows rep home (packet o.bank)
    (grouped directory home (packet o.bank) (OpenSuffix.hostImage frame o.owned)) o.counts

/-- Clearing report choices yields the canonical source cells at the same
owner, bank and two physical packet widths. -/
theorem SingleOpenedReport.same_source :
    SameReportCells o.cells (sourceCells rep home (packet (fun _ _ => false)) u.val who
      (fun c => t.cube.cellBank+c*t.cube.cellStride) supply wire (fun _ _ _ => false)) :=
  t.signedReport_sourceCells u o.axis home header body factors o.bank o.input o.published o.written o.owned
    o.entry o.keep o.placement o.room who supply wire o.selected o.widths o.counts

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeOwnerBankObserved.lean
section

/-! # Dispatch ownership on the actually observed all-team positive preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

variable {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {gen : Fragment IO} {n w R : ℕ}

/-- All chronological stages of one true positive prefix, starting after its
own substituted pin guess. -/
noncomputable abbrev stages {dim box lanes choices supply : ℕ} {id : TableEntry dim box lanes choices supply → ℕ}
    (S : PositiveTeam id gen n w) (p : S.Prefix) :=
  (SignedPrep.visitsEquiv id S.pub (install gen n S.routines)
    (S.pins p.1).val.2.1 (S.pins p.1).val.2.2).symm p.2

/-- The actual public registers, RAM and owned histories for a simultaneous
tuple of returning positive preparations. -/
noncomputable abbrev ownedScans (S : Fin (R+1) → PositiveTeam id gen n w) (p : ∀ u, (S u).Prefix) :=
  SignedPrep.ownedHistory ar (fun u => (S u).pub) (fun u => install gen n (S u).routines)
    (fun u => ((S u).stages (p u)).constants.val.2.1) (fun u => ((S u).stages (p u)).constants.val.2.2)
    (fun u => ((S u).stages (p u)).owned)

end RoutingISA.Evaluator.PositiveTeam

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

variable {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {gen : Fragment IO} {n w R : ℕ}

/-- All chronological stages of one true positive prefix, starting after its
own substituted pin guess. -/
noncomputable abbrev visited {dim box lanes choices supply : ℕ} {id : TableEntry dim box lanes choices supply → ℕ}
    (S : PinStart gen n w) (p : S.Prefix id) :=
  (SignedPrep.visitsEquiv id S.pub (install gen n S.routines)
    (S.pins p.1).val.2.1 (S.pins p.1).val.2.2).symm p.2

/-- The actual public registers, RAM and owned histories for a simultaneous
tuple of returning positive preparations. -/
noncomputable abbrev ownedVisits (S : Fin (R+1) → PinStart gen n w) (p : ∀ u, (S u).Prefix id) :=
  SignedPrep.ownedHistory ar (fun u => (S u).pub) (fun u => install gen n (S u).routines)
    (fun u => ((S u).visited (p u)).constants.val.2.1) (fun u => ((S u).visited (p u)).constants.val.2.2)
    (fun u => ((S u).visited (p u)).owned)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical Scatter TeamRows Scatter.Assignment FiniteEvaluator
open CellDispatch CompactMachine CellMacro.Generator ScheduleClock PositiveTeam DiagonalTallyCellReports

section Bare

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {gen : Fragment IO} (S : Fin (R+1) → PinStart gen n w) (p : ∀ u, (S u).Prefix id)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {offsets live ports bundles b description ctl u₀ v₀ k : ℕ}
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
    (bundleOwner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {Site : Type}

set_option quotPrecheck false
local_atom "own" => greedyOwner R a.cube.b a.cube.s label recv width
local_atom "F" => PinStart.ownedVisits (ar:=a.cube) S p

set_option maxHeartbeats 800000 in
/-- Read the common selector's physical owner directly on every earlier
owned-scan result, before the private report source is chosen. Independent
team RAM images can contain different data away from the schedule. -/
theorem SharedWriters.bare_received_owner (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) own}
    (receipt : ObservedOwned a.cube decl group F own (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let V := (S u).visited (p u)
    let head := readings (S u).pub 0
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      (own q.1 (label c (chosen a.cube.b a.cube.s q.1))).val := by
  intro V head entry physical c
  have pubEq : (S u).pub=(hist u).pub := handoff.pub u
  have frame : head=readings (hist u).pub 0 := congrFun (congrArg readings pubEq) 0
  have keep := writer.owned_host_retention symbols handoff receipt u W data records source profile (frame ▸ entry)
  have pass : passesLengths a.cube.b a.cube.s q.1 decl := (passesLengths_iff ..).mpr receipt.observed.1.symm
  obtain ⟨scheduled,sched,_⟩ := entry.image
  let banks := a.cube.cellWriter head ctl decl.1
  have picked := selected_cell_owner q.1 pass label recv width (cell_schedule_layout a.cube head ctl R decl.1)
    sched physical c
  have positive : 0<a.cube.header.d := Nat.zero_lt_of_lt (label c decl.1).isLt
  have stored := (banks.written_at scheduled (show c.val < banks.cells from c.isLt)).1
  exact (a.retainedOwner entry keep c).trans
    ((a.cube.receivingOwner_eq head ctl decl.1 R profile scheduled sched positive c.val c.isLt).symm.trans
      (stored.symm.trans picked))

set_option maxHeartbeats 1600000 in
/-- Every complete positive team tuple on its recovered selector and routed
cube assignment has the true global row count, order and owner word on the
actual post-memory of each team. The native report scanner can return any
count or use assignment on its received cells. -/
theorem SharedWriters.bare_owner_roster (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) own}
    (receipt : ObservedOwned a.cube decl group F own (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let V := (S u).visited (p u)
    let head := readings (S u).pub 0
    let rows := a.controlRows u.val head offsets ctl live ports
    let H := a.openInputs u.val head offsets ctl live ports bundles b bundleOwner header
    let report := readings V.reports.val.2.2
    let fr := FragmentRows.Layout.fromFrame head report
    let parts := (argumentVisitsEquiv (S u).pub (install gen n (S u).routines)
      V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    a.OpenRoom head offsets ctl live ports bundles (2^b) w →
    OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2) →
    OpenSuffix.Ready H head (readings V.owned.val.2.2) w →
    PreparedReportInput (S u).pub V.controls.val.2.2 cs cursor description →
    ReportAllocation a.before a.after (a.cube.cellWriter head ctl decl.1) l cs cursor →
    a.SparsePlacement head ctl → fr.Fits w report → report (head+92)=ctl →
    (∀ j : Fin 37, report (ctl+j.val)=a.controls j.val) → fr.host.count=a.cube.cables →
    report (head+9)≤a.cube.maxRows → report (head+11)=a.cube.cells → a.endAddress w u₀ v₀ k<2^w →
    ∀ (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
      (packet : SparseCallInput (S u).pub parts.2.1.val.2.2),
    ProducedRoster a rows (readings parts.1.val.2.2) placed geom extra packet →
    (∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      (own q.1 (label c (chosen a.cube.b a.cube.s q.1))).val) ∧
    OwnerTable (S u).pub (p u).2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩
      (ownerWord (fun c : Fin a.cube.cells => own q.1 (label c (chosen a.cube.b a.cube.s q.1)))) := by
  intro V head rows H report fr parts entry physical room position ready seed alloc place fit ptr words cables raw cells high
    placed geom extra packet produced
  have pubEq : (S u).pub=(hist u).pub := handoff.pub u
  have frame : head=readings (hist u).pub 0 := congrFun (congrArg readings pubEq) 0
  have keep := writer.owned_host_retention symbols handoff receipt u W data records source profile (frame ▸ entry)
  have pass : passesLengths a.cube.b a.cube.s q.1 decl := (passesLengths_iff ..).mpr receipt.observed.1.symm
  constructor
  · exact writer.bare_received_owner S p label recv width symbols handoff receipt u W data records source profile entry physical
  have roster := selected_ownerTable_on_visits label recv width q.1 bundleOwner header V pass physical entry keep
    room position ready seed alloc place fit ptr words cables raw cells high placed geom extra packet produced
  let E := SignedPrep.visitsEquiv id (S u).pub (install gen n (S u).routines)
    ((S u).pins (p u).1).val.2.1 ((S u).pins (p u).1).val.2.2
  change OwnerTable _ (E (E.symm (p u).2)).val.2.2 _ _ at roster
  rw [E.apply_symm_apply] at roster
  exact roster

end Bare

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {gen : Fragment IO} (S : Fin (R+1) → PositiveTeam id gen n w) (p : ∀ u, (S u).Prefix)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {offsets live ports bundles b description ctl u₀ v₀ k : ℕ}
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
    (bundleOwner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {Site : Type}

set_option quotPrecheck false
local_atom "own" => greedyOwner R a.cube.b a.cube.s label recv width
local_atom "F" => ownedScans (ar:=a.cube) S p

set_option maxHeartbeats 1600000 in
/-- Every complete positive team tuple on its recovered selector and routed
cube assignment has the true global row count, order and owner word on the
actual post-memory of each team. The native report scanner can return any
count or use assignment on its received cells. -/
theorem SharedWriters.positive_owner_roster (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) own}
    (receipt : ObservedOwned a.cube decl group F own (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let V := (S u).stages (p u)
    let head := readings (S u).pub 0
    let rows := a.controlRows u.val head offsets ctl live ports
    let H := a.openInputs u.val head offsets ctl live ports bundles b bundleOwner header
    let report := readings V.reports.val.2.2
    let fr := FragmentRows.Layout.fromFrame head report
    let parts := (argumentVisitsEquiv (S u).pub (install gen n (S u).routines)
      V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    a.OpenRoom head offsets ctl live ports bundles (2^b) w →
    OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2) →
    OpenSuffix.Ready H head (readings V.owned.val.2.2) w →
    PreparedReportInput (S u).pub V.controls.val.2.2 cs cursor description →
    ReportAllocation a.before a.after (a.cube.cellWriter head ctl decl.1) l cs cursor →
    a.SparsePlacement head ctl → fr.Fits w report → report (head+92)=ctl →
    (∀ j : Fin 37, report (ctl+j.val)=a.controls j.val) → fr.host.count=a.cube.cables →
    report (head+9)≤a.cube.maxRows → report (head+11)=a.cube.cells → a.endAddress w u₀ v₀ k<2^w →
    ∀ (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
      (packet : SparseCallInput (S u).pub parts.2.1.val.2.2),
    ProducedRoster a rows (readings parts.1.val.2.2) placed geom extra packet →
    OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,a.before.limit,a.cube.cells⟩
      (ownerWord (fun c : Fin a.cube.cells => own q.1 (label c (chosen a.cube.b a.cube.s q.1)))) := by
  intro V head rows H report fr parts entry physical room position ready seed alloc place fit ptr words cables raw cells high
    placed geom extra packet produced
  exact (SharedWriters.bare_owner_roster (fun u => (S u).start) p label recv width bundleOwner header writer
    symbols handoff receipt u W data records source profile entry physical room position ready seed alloc place fit ptr
    words cables raw cells high placed geom extra packet produced).2

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBareOwnedHandoff.lean
section

/-! # Carrying the observed transmission into the original native owned scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep RoutingISA.Transmission
open RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Physical Routing
open scoped Classical

variable {R n w : ℕ} (ar : CubeArena.Layout)
    {gen : Fragment IO} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    (U : Fin (R+1) → PinStart gen n w) (a : ∀ u, (U u).Prefix id)
    (H : Fin (R+1) → TeamHistory w)
local notation3 (prettyPrint := false) "V(" u ")" => (U u).visited (a u)
local_atom "F" => PinStart.ownedVisits (ar:=ar) U a

variable (pub : ∀ u, (U u).pub=(H u).pub)
    (macEq : ∀ u, RoutingISA.CompactMachine.install gen n (U u).routines=(H u).macros)
    (routed : ∀ u, (H u).history.val.2=((U u).visited (a u)).routing.val.2)

private theorem runAt {p p' : Arg → Word w} {q q' : TeamOpcode.Macros w 8} {bs bs' : Bank w} {m m' : Memory w}
    {code : Code} {events : List (TeamRAM.Event w)} {last : Bank w} {saved : Memory w}
    (hp : p=p') (hq : q=q') (hs : (bs,m)=(bs',m')) (run : Runs p q code bs m events last saved) :
    Runs p' q' code bs' m' events last saved := by
  obtain rfl := hp
  obtain rfl := hq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
  exact run

include pub macEq routed in
/-- The installer recorded in a complete native preparation is a true run
from the public transition's exact returned registers and memory. -/
theorem installed_on_bare (u : Fin (R+1)) :
    ∃ es, Runs (H u).pub (H u).macros (CubeConstants.install id) (H u).history.val.2.1 (H u).history.val.2.2
      es ((F).initialRegs u) ((F).input u) := by
  refine ⟨(V(u)).constants.val.1,?_⟩
  exact runAt (pub u) (macEq u) (routed u).symm (V(u)).constants.property

/-- Relabeling the inputs of a joint owned scan along equal functions
preserves every chronological event and both of its output arrays. -/
private theorem ownedHistory_transport
    {p p' : Fin (R+1) → Arg → Word w} {m m' : Fin (R+1) → TeamOpcode.Macros w 8}
    {b b' : Fin (R+1) → Bank w} {h h' : Fin (R+1) → Memory w}
    (pubEq : p=p') (macEq : m=m') (regsEq : b=b') (memEq : h=h') (z : OwnedRuns ar p m b h) :
    ∃ z' : OwnedRuns ar p' m' b' h', ownedHistory ar p' m' b' h' z'=ownedHistory ar p m b h z := by
  subst p'; subst m'; subst b'; subst h'
  exact ⟨z,rfl⟩

include pub macEq routed in
/-- The canonical constant table installer used by the physical owned
equivalence reaches exactly the state of the original chronological
preparation. The resulting joint owned run carries every native event. -/
theorem bare_owned_after_install
    (canonical : ∀ u, Returns (CubeConstants.install id) (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2) :
    let p := fun u => (H u).pub
    let m := fun u => (H u).macros
    let b := fun u => (canonical u).val.2.1
    let h := fun u => (canonical u).val.2.2
    ∃ z : OwnedRuns ar p m b h, ownedHistory ar p m b h z=F := by
  intro p m b h
  have states (u : Fin (R+1)) : (V(u)).constants.val.2=(canonical u).val.2 := by
    obtain ⟨es,run⟩ := installed_on_bare ar U a H pub macEq routed u
    let actual : Returns (CubeConstants.install id) (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2 :=
      ⟨(es,(F).initialRegs u,(F).input u),run⟩
    have empty : (canonical u).val.1.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun v hv =>
      ((canonical u).property.unsigned_events (CubeConstants.install_unsigned id).1 v hv).1
    have native := (CubeConstants.install id).nativeOnly_of_unsigned (CubeConstants.install_unsigned id).1
    have same := return_eq_of_empty (H u).pub (H u).macros native (canonical u) actual empty
    exact congrArg (fun z => z.val.2) same.symm
  exact ownedHistory_transport ar (funext pub) (funext macEq) (funext fun u => congrArg Prod.fst (states u))
    (funext fun u => congrArg Prod.snd (states u)) fun u => (V(u)).owned

variable {r t d link inner : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {pins : Fin (R+1) → Pins.Layout} {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride H pins}
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}

include pub routed in
/-- Reuse the actual fitted scanner words, pointer layout and complete
constant table from the received wire image. The handoff into the original
tuple uses its own recorded constant-installer run. -/
theorem OwnedHandoff.onBareVisits {prior : TeamRows.Returns (Fin (R+1)) ar w}
    (old : OwnedHandoff f g src ar decl group template id count prior)
    (sameMacro : ∀ u, RoutingISA.CompactMachine.install gen n (U u).routines = (H u).macros) :
    OwnedHandoff f g src ar decl group template id count (PinStart.ownedVisits (ar:=ar) U a) := by
  refine ⟨pub,?_,old.banks,old.spacing,old.room,old.table,old.frame,old.source,old.fits,old.fields,?_⟩
  · exact sameMacro
  · exact installed_on_bare ar U a H pub sameMacro routed

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalPrefixRegistration.lean
section

/-! # Applying an issued prefix on the positive run that owns its first-stage state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA

/-- The issued local continuation has been built on a particular physical
ownership return. It may now be read on the original processor that reaches
that same public register bank, event sequence and memory. -/
structure RegisteredOriginalPrefix {w : ℕ}
    (active issued : (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w) (result : Prop) : Prop where
  /-- Read the prepared result on the named original prefix once the decoder
      has identified its complete return with the issued one. -/
  atSource : active=issued → result

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPinnedLookupMemory.lean
section

/-! # The selected gadget lookup in the inverse of the pinned route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports
open FiniteEvaluator SignedTaskArena Scatter.Assignment

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
local_atom "cap" => declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s
variable (width : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (S : SourceReports sa.cube owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local_atom "Fields" => PositiveFields reserve sa.cube.n sa.cube.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local_atom "head" => fun c : RawBroadcast sa.cube => (p(c)).bits
local_atom "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (wire : RawBroadcast sa.cube → WireLayout (R+1) r link) (extent : ∀ c, (wire c).header=L.header)
local notation3 (prettyPrint := false) "extentEquiv(" c ")" =>
  HeaderExterior.changeLayout L (wire c) (extent c) (p(c)).bits
local notation3 (prettyPrint := false) "team(" c "," ext "," u ")" => U ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u
local notation3 (prettyPrint := false) "afterPin(" c "," ext "," u ")" => (team(c,ext,u)).pins
  ((Equiv.arrowCongr (finCongr (pinWidth ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u))
local_atom "pubAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (team(c,ext,u)).pub
local_atom "macAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => CompactMachine.install gen n (team(c,ext,u)).routines
local_atom "regAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.1
local_atom "memAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.2
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth sa.id ((headers).symm ⟨p(c),ext⟩) rawPin)

/-- The public words and chronological ownership return at a specified
team of the joint positive pinned preparation. -/
noncomputable def pinnedOwnedStateAt (full : Σ c : RawBroadcast sa.cube, runs(c)) (u : Fin (R+1)) :=
  let ext := (headers).symm ⟨p(full.1),full.2.1⟩
  let start := U ext u
  let pr : start.Prefix sa.id := ⟨(Equiv.arrowCongr (finCongr (pinWidth ext u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u),full.2.2 u⟩
  (start.pub,(start.visited pr).owned.val)

local_atom "snap" => pinnedOwnedStateAt G args live L fixed hw size base fit sa width U ib hb sb
  pinWidth rawPin profile claim

local notation3 (prettyPrint := false) "sourceBroadcast(" x ")" => routeBroadcast sa.cube owners x

set_option maxHeartbeats 850000
set_option maxRecDepth 7800

/-- Recover all public argument words and the complete ownership return
from the checked source in the actual pinned machine. This simultaneously
identifies the selected register bank and its physical RAM. -/
theorem routedPinnedPreparations_ownedState
    (allowed : RawBroadcast sa.cube → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners,
      allowed (routeBroadcast sa.cube owners q).val)
    (frames : ∀ c : CheckedBroadcast sa.cube, allowed c.val → PreparationFrame G (wire c.val) sa.cube (decodedBroadcast sa.cube c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast sa.cube) (a : allowed c.val), (frames c a).Builders fixed sa.id owners)
    (source : ∀ (c : CheckedBroadcast sa.cube) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (q : {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    let route := routedPinnedPreparations G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let full := route.symm ⟨q,reports⟩
    let c := routeBroadcast sa.cube owners q.val
    let original := (PreparationFrame.sourceEquiv (G:=G) (L:=wire (sourceBroadcast(q.val)).val) (ar:=sa.cube)
      (decl:=decodedBroadcast sa.cube (sourceBroadcast(q.val)).val) (header:=head (sourceBroadcast(q.val)).val) (pin:=live)
      (pub:=pubAt (sourceBroadcast(q.val)).val) (mac:=macAt (sourceBroadcast(q.val)).val) (reg:=regAt (sourceBroadcast(q.val)).val) (mem:=memAt (sourceBroadcast(q.val)).val)
      (id:=sa.id) (owners:=owners) fixed S (frames (sourceBroadcast(q.val)) (honest q.val)) (builders (sourceBroadcast(q.val)) (honest q.val))
      (source (sourceBroadcast(q.val)) (honest q.val))).symm
      ⟨⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,q.property⟩,reports⟩
    let v := (visitsEquiv sa.id (pubAt c.val original.1 u) (macAt c.val original.1 u)
      (regAt c.val original.1 u) (memAt c.val original.1 u)).symm (original.2 u)
    snap full u = (pubAt c.val original.1 u,v.owned.val) := by
  let retitle (k : RawBroadcast sa.cube) :
      runs(k) ≃ BroadcastPreparations sa.cube sa.id wire head pubAt macAt regAt memAt k :=
    Equiv.sigmaCongr (extentEquiv(k)) (fun _ => Equiv.refl _)
  let accepted := fun k z => checked k ((retitle k).symm z)
  let read (v : (k : RawBroadcast sa.cube) × BroadcastPreparations sa.cube sa.id wire head pubAt macAt regAt memAt k) :=
    let visits := (visitsEquiv sa.id (pubAt v.1 v.2.1 u) (macAt v.1 v.2.1 u) (regAt v.1 v.2.1 u)
      (memAt v.1 v.2.1 u)).symm (v.2.2 u)
    (pubAt v.1 v.2.1 u,visits.owned.val)
  have move (full : (k : RawBroadcast sa.cube) × BroadcastPreparations sa.cube sa.id wire head pubAt macAt regAt memAt k) :
      snap ((Equiv.sigmaCongrRight retitle).symm full) u = read full := by
    obtain ⟨k,ext,ret⟩ := full
    rfl
  let relay := allBroadcastPreparedEquiv G sa.cube owners sa.id S wire fixed head live pubAt macAt regAt memAt
    allowed accepted honest frames builders source
  intro route full c original v
  have restore : full = (Equiv.sigmaCongrRight retitle).symm (relay.symm ⟨q,reports⟩) := by
    dsimp only [full,route,routedPinnedPreparations,relay,accepted,retitle]
    simp only [Equiv.symm_trans_apply]
  rw [restore]
  refine (move (relay.symm ⟨q,reports⟩)).trans ?_
  change read (relay.symm ⟨q,reports⟩)=read ⟨c.val,original⟩
  apply congrArg
  dsimp only [relay,accepted,retitle,c,original]
  exact allBroadcastPreparedEquiv_restored G sa.cube owners sa.id S wire fixed head live pubAt macAt
    regAt memAt allowed (fun k z => checked k ((retitle k).symm z)) honest frames builders source q reports

/-- The word-by-word lookup certified at the source ownership return applies
at the actual positive pinned prefix, with that route's payload and owner
numbers and its very public words. -/
theorem routedPinnedPreparations_ownedLookup
    (allowed : RawBroadcast sa.cube → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners,
      allowed (routeBroadcast sa.cube owners q).val)
    (frames : ∀ c : CheckedBroadcast sa.cube, allowed c.val → PreparationFrame G (wire c.val) sa.cube (decodedBroadcast sa.cube c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast sa.cube) (a : allowed c.val), (frames c a).Builders fixed sa.id owners)
    (source : ∀ (c : CheckedBroadcast sa.cube) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (q : {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) (demand : ℕ) :
    let route := routedPinnedPreparations G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let full := route.symm ⟨q,reports⟩
    let ext := (headers).symm ⟨p(full.1),full.2.1⟩
    let start := U ext u
    let pr : start.Prefix sa.id := ⟨(Equiv.arrowCongr (finCongr (pinWidth ext u).symm) (Equiv.refl Bool))
      ((G.jointGuess ib hb sb).symm rawPin u),full.2.2 u⟩
    let c := routeBroadcast sa.cube owners q.val
    let original := (PreparationFrame.sourceEquiv (G:=G) (L:=wire (sourceBroadcast(q.val)).val) (ar:=sa.cube)
      (decl:=decodedBroadcast sa.cube (sourceBroadcast(q.val)).val) (header:=head (sourceBroadcast(q.val)).val) (pin:=live)
      (pub:=pubAt (sourceBroadcast(q.val)).val) (mac:=macAt (sourceBroadcast(q.val)).val) (reg:=regAt (sourceBroadcast(q.val)).val) (mem:=memAt (sourceBroadcast(q.val)).val)
      (id:=sa.id) (owners:=owners) fixed S (frames (sourceBroadcast(q.val)) (honest q.val)) (builders (sourceBroadcast(q.val)) (honest q.val))
      (source (sourceBroadcast(q.val)) (honest q.val))).symm
      ⟨⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,q.property⟩,reports⟩
    let v := (visitsEquiv sa.id (pubAt c.val original.1 u) (macAt c.val original.1 u)
      (regAt c.val original.1 u) (memAt c.val original.1 u)).symm (original.2 u)
    let numbers := Fin.valEmbedding ∘ owners q.val.1
    let banks := bankData q.val.2 sa.cube.header.packetBase sa.cube.singleBank
    CubePacket.WordPrepared (gadgetLookup sa (pubAt c.val original.1 u) numbers u.val demand banks) sa.id
      (pubAt c.val original.1 u) v.owned.val.2.2 →
      CubePacket.WordPrepared (gadgetLookup sa start.pub numbers u.val demand banks) sa.id
        start.pub (start.visited pr).owned.val.2.2 := by
  let test (s : (Arg → Word w) × (List (TeamRAM.Event w) × Bank w × Memory w)) :=
    CubePacket.WordPrepared (gadgetLookup sa s.1 (Fin.valEmbedding ∘ owners q.val.1) u.val demand
      (bankData q.val.2 sa.cube.header.packetBase sa.cube.singleBank)) sa.id s.1 s.2.2.2
  exact (congrArg test (routedPinnedPreparations_ownedState G args live L fixed hw size base fit sa width U ib hb sb
    pinWidth owners S rawPin profile claim wire extent allowed checked honest frames builders source q reports u)).mpr

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedReceivedSupplyRoom.lean
section

/-! # True source-supplied and report widths at every final physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs CellSparse
open RoutingISA DiagonalTallyCellReports

variable {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table rows digitBound : ℕ}
    (bound : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows digitBound)

include bound in
/-- The native call compiler's received bounds control the actual supplied wires and full
expanded report on every cell, including cells outside this team's output and empty cells.
The sparse input used to measure the two lengths may have arbitrary report bits. -/
theorem ReceivedBounds.report_supply_room {j : ℕ} (homes : Fin j → Fin C) (source : Fin j → ReportBundle)
    (g w : ℕ) (parameters : ∀ t,(layout t).gadgets=g ∧ (layout t).countWidth=w)
    (grouped : ∀ u i,((R.cells u).get i).bundles=(BundleDirectory.sourceRows homes (R.order ⟨u,i⟩).val).map source)
    (c : Fin C) :
    suppliedSize N (fun v => (cell v).val) c.val+
      (g*w+weightedCopies ((BundleDirectory.sourceRows homes c.val).map source))≤E := by
  let z := R.order.symm c
  let v := R.order z
  have toCell : v=c := R.order.apply_symm_apply c
  let row := (R.cells z.1).get z.2
  let field : SparseExterior.Field := ⟨suppliedSize N (fun s => (cell s).val) v.val,[],List.replicate row.tailWidth false⟩
  have limit := (ReceivedBounds.fieldInputs R N cell siteID owner state host bundle origins bound (u:=z.1) (i:=z.2)
    field rfl List.length_replicate).2.1
  change suppliedSize N _ v.val+(List.replicate row.tailWidth false).length≤E at limit
  rw [List.length_replicate] at limit
  have b : row.bundles=(BundleDirectory.sourceRows homes v.val).map source := grouped z.1 z.2
  change suppliedSize N _ v.val+((layout z.1).gadgets*(layout z.1).countWidth+(row.bundles.map ReportBundle.useCount).sum)≤E at limit
  simpa only [b,toCell,(parameters z.1).1,(parameters z.1).2,weightedCopies] using limit

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

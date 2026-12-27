-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalAdmittedOriginalRegistrations
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.DiagonalCanonicalIndividualReturns
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
import OAI.Computability.BorderVNP.DiagonalCompletedReader

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalSupportedSourceRoster.lean
section

/-! # The real sparse roster from the bare routed tuple on a supported team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CellMacro.Generator CompactMachine ScheduleClock BorderVNP.Cube

/-- Public operand words, fragment publication memory, and built argument
memory on exactly the two recorded sparse preparation visits. -/
noncomputable def argumentRosterCut {n w axes b h K letters : ℕ} {gen : Fragment IO}
    {id : TableEntry axes b h K letters → ℕ} (M : PinStart gen n w) (p : M.Prefix id) :
    (Arg → Word w) × Memory w × Memory w :=
  let visit := M.visited p
  let parts := (argumentVisitsEquiv M.pub (install gen n M.routines) visit.reports.val.2.1 visit.reports.val.2.2).symm
    visit.arguments
  (M.pub,parts.1.val.2.2,parts.2.1.val.2.2)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local_atom "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local_atom "U" => fun x u => (B x u).start
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local_atom "active" => PinStart.preCallSupport U id
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)


open RoutingISA.Evaluator.ScheduleClock DiagonalTallyCellReports _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

variable (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport
      (fun x u => (B x u).start) id ext}) (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)
    {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl)
          id i ⟨code q,c,claim⟩) ≃ Σ v : Route q,Report i q v)
    (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) (u : Fin (R+1))

local_atom "T" => supportedTeam id B limit burst room next
local_atom "activePrefix" => (decoder.supported limit burst room next Route Report routed).val.symm f
local_atom "bare" => routedBareTuple routed f

set_option maxHeartbeats 500000 in
/-- The funded bare input and the supported team have exactly the same
public word bank, fragment rows RAM and sparse-call input RAM. -/
theorem PreparedHistoryDecoder.supported_sparseCut :
    ((T (activePrefix).1 u).start.argumentRosterCut ((activePrefix).2 u)) =
      (B (bare).1 u).start.argumentRosterCut ((bare).2 u) := by
  obtain ⟨i,h,v,c,reports⟩ := f
  let observe (z : Σ M : PinStart gen n w, M.Prefix id) := z.1.argumentRosterCut z.2
  exact congrArg observe (PreparedHistoryDecoder.supported_restored_pair gen id G pub reg pin L headerWidth
    code args fixed hw size base fit B decoder limit burst room next Route Report routed i h v c reports u)

set_option maxHeartbeats 500000 in
/-- Transport the funded launcher's actual source on its post-builder RAM
with the same rows, placement, geometry and supplemental records. The
target is precisely the `production` field of the positive finish. -/
theorem PreparedHistoryDecoder.supported_producedRoster (sa : SignedTaskArena.Layout) (rows : CellControlRows.Layout)
    {Site : Type} (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let orig := (B (bare).1 u).start.argumentRosterCut ((bare).2 u)
    let st := T (activePrefix).1 u
    let pr := (activePrefix).2 u
    let v := prefixVisits st pr
    let parts := (argumentVisitsEquiv st.pub (install gen n st.routines) v.reports.val.2.1 v.reports.val.2.2).symm v.arguments
    (∃ src : SparseCallInput orig.1 orig.2.2, ProducedRoster sa rows (readings orig.2.1) placed geom extra src) →
      ∃ src : SparseCallInput st.pub parts.2.1.val.2.2,
        ProducedRoster sa rows (readings parts.1.val.2.2) placed geom extra src := by
  let isProduced (s : (Arg → Word w) × Memory w × Memory w) :=
    ∃ src : SparseCallInput s.1 s.2.2, ProducedRoster sa rows (readings s.2.1) placed geom extra src
  exact (congrArg isProduced (PreparedHistoryDecoder.supported_sparseCut gen id G pub reg pin L headerWidth code
    args fixed hw size base fit B decoder limit burst room next routed f u)).mpr

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOwnedReportExtentRows.lean
section

/-! # The report extent bound on the native owner's actual cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open VPVNP.BurstRAM Packing RoutingISA TypedTaskBuilder
open CellControlRows

/-- Reading the completed cell-control publisher, every reported row has
the stated supply and every owned global cell has an actual report row. -/
theorem directoryCells_published_inputs (d : BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (home : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    {w : ℕ} (room : rows.Room w) :
    let cs := directoryCells d rows l home source m counts
    (∀ r∈cs, rows.published m (rows.offsets+2*rows.cables+r.number)=r.supplied) ∧
    ∀ c<rows.cells, rows.published m (rows.banks+2*c)=rows.team → ∃ r∈cs,r.number=c := by
  intro cs
  have kept (c : ℕ) (hc : c<rows.cells) (z : ℕ) (hz : rows.inputs c z) : rows.published m z=m z := by
    have protectedWord := room.inputApart c hc z hz
    have diff : z≠rows.frame+90 := fun eq => protectedWord (.inr (.inr eq))
    rw [CellControlRows.Layout.published,Function.update_of_ne diff, image_outside rows m le_rfl protectedWord]
  constructor
  · intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    let c := globalCell rows.toLayout m j.val
    have hc : c<rows.cells := (global_spec rows.toLayout m j.isLt).1
    exact kept c hc _ (.inr (.inr (.inl rfl)))
  · intro c hc own
    have orig : rows.toLayout.owner m c=rows.team := (kept c hc _ (.inl rfl)).symm.trans own
    let i : Fin (rows.before m rows.cells) := ⟨rows.before m c,rows.toLayout.before_strict m hc orig⟩
    refine ⟨directoryCell d rows l home source m counts (globalCell rows.toLayout m i),List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    exact global_at rows.toLayout m hc orig

end DiagonalTallyCellReports.ReportDirectory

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

/-- Recover the complete owned roster and every supplied width from the
actual control return on which the next report traversal begins. -/
theorem Layout.signedReport_owned_inputs (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (base : (pub 0).val=frame) (ret : Returns SignedPrep.controls pub mac s mem) :
    (∀ r₀∈cs, readings ret.val.2.2 (offsets+2*t.cube.cables+r₀.number)=r₀.supplied) ∧
    ∀ c<t.cube.cells, readings ret.val.2.2 (t.cube.hostDirectory+2*c)=team →
      ∃ r₀∈cs,r₀.number=c := by
  have image := (OpenSuffix.control_return_facts H ready ret).2.2.2
  change readings ret.val.2.2=(rows).published (grouped d owner source (OpenSuffix.hostImage (pub 0).val (readings mem))) at image
  rw [base] at image
  rw [image]
  exact directoryCells_published_inputs d rows r owner source _ counts ready.controls

section Returned

open GeometryAdvice Packing.RoutingOutputs FragmentRows
variable {fresh profile gates outputs bitWidth descriptorColumn : ℕ}
local_atom "head₀" => readings pub 0
local_atom "origin₀" => Allocation.dest fresh profile gates outputs bitWidth
local_atom "tables₀" => bases origin₀ t.cube.cables t.cube.cells bundles
local_atom "ctl₀" => controlsBase origin₀ t.cube.cables t.cube.cells bundles ports
local_atom "layout₀" => reportLayout t.before t.after head₀ ctl₀ t.p.parameters
  t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "bundle₀" => t.bundleLayout head₀ ctl₀ bundles
local_atom "rows₀" => t.controlRows team head₀ (tables₀).ends ctl₀ (tables₀).livePairs ports
local_atom "prog₀" => t.openInputs team head₀ (tables₀).ends ctl₀ (tables₀).livePairs ports
  bundles b owner (ReportBundle.header ∘ source)
local_atom "cs₀" => directoryCells bundle₀ rows₀ layout₀ owner source
  (grouped bundle₀ owner source (OpenSuffix.hostImage head₀ (readings mem))) counts

/-- Source geometry of an arbitrary returned report run following this
actual control return. The real owned directory supplies both the complete
roster and its widths before any report digits are consumed. -/
theorem Layout.signedReport_task_geometry (ready : OpenSuffix.Ready prog₀ head₀ (readings mem) w)
    (opened : Returns SignedPrep.controls pub mac s mem) {banks : CellBanks.Layout} {q : ReportCursor} {description : ℕ}
    (alloc : ReportAllocation t.before t.after banks layout₀ cs₀ q)
    (seed : PreparedReportInput pub opened.val.2.2 cs₀ q description)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (start : head₀+112 ≤ fresh) (cap : t.cube.cells ≤ t.p.report.cells)
    (total : t.cube.cables*3+(RoutingOutputs.count t.cube.cables t.cube.cells bundles ports+
      ((t.cube.cells+(bundles+t.cube.cells))+(37+(descriptorColumn+2*t.p.padded)))) ≤ outputs)
    (cube : t.cube.header.header=Allocation.stop fresh profile gates outputs bitWidth w)
    (sorted : t.p.sorted=ctl₀+37+descriptorColumn)
    (ranks : (GeometryDirectories.mk t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse).MarkerBounds
      t.cube.cells (readings opened.val.2.2))
    (bank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride) :
    t.SparsePlacement head₀ ctl₀ ∧ TaskSourceGeometry t head₀ (tables₀).ends ctl₀ (readings report.val.2.2) (some team) := by
  obtain ⟨supply,roster⟩ := t.signedReport_owned_inputs owner source counts ready rfl opened
  obtain ⟨tape,rfl⟩ := (reportReturnEquiv seed mac opened.val.2.1).surjective report
  exact reportReturn_task_geometry_owned alloc seed mac opened.val.2.1 tape start cap total cube sorted ranks rfl bank
    stride supply team roster

end Returned
end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

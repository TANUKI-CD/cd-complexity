-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom
import OAI.Computability.BorderVNP.DiagonalFundedWriterCableIndex
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.CubeRouteCalibratedPinned
import OAI.Computability.BorderVNP.FiniteEvaluatorSparseTaskMatrices
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
import OAI.Computability.BorderVNP.CellPacketSourceSize
import OAI.Computability.BorderVNP.PackedReportPrivateWords
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.PackedSparseArgumentControls
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/FiniteEvaluatorOwnedReportSeed.lean
section

/-! # The finite report seed on the actual opening image

The host writes inside the receiving-cell banks. The bundle writer and the
cell-control writer place their tables above the banks, and the latter stores
the owned count in frame word 90. This identifies the report setup words,
the receiving-team and bank columns, and the earlier canonical input widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing FiniteEvaluator BorderVNP.Cube VPVNP.BurstRAM

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
local_atom "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- Physical layout of the finite report preparation on the signed arena. -/
noncomputable def Layout.allocatedReports (frame control : ℕ) : Reports.Layout :=
  Reports.allocatedLayout t.before frame control t.p.report.gadgets t.p.report.countWidth

variable {m : ℕ → ℕ}
variable (place : OpenSuffix.Placement (t.openInputs team frame offsets control live ports bundles b owner header)
  t.cube t.before frame m)
include place

/-- The host's true destinations and both compact bundle tables leave every
word below the cell banks intact at the input of the control writer. -/
theorem Layout.open_bundle_low (a : ℕ) (low : a<t.cube.cellBank) :
    (H).bundleImage frame m a=m a := by
  have dest := CubeAllocation.host_dest t.cube frame m place.pointer place.bank place.ends
  have clear := OpenSuffix.afterDeck_of_allocation (H) t.before t.open_table_order.2.2
    place.ranges place.bundles place.four place.six
  apply ((H).bundles.image_outside _ _ _ _ (.inl (low.trans_le clear.ranges))
    (.inl (low.trans_le clear.bundles))).trans
  exact HostScatter.Layout.prefix_outside _ _ _ _ (fun i hi side own => .inl (low.trans_le (dest i hi side own).1))

/-- The complete opening additionally writes the populated count in frame word
90. Every other address below the cell banks still has its original word. -/
theorem Layout.open_image_low (a : ℕ) (low : a<t.cube.cellBank) (count : a≠frame+90) :
    (H).image frame m a=m a := by
  have clear := OpenSuffix.afterDeck_of_allocation (H) t.before t.open_table_order.2.2
    place.ranges place.bundles place.four place.six
  have four := low.trans_le clear.four
  have six := low.trans_le clear.six
  have ne : a≠(H).control.frame+90 := count
  have outside : ¬(H).control.outputs a :=
    fun h => h.elim (fun v => four.not_ge v.1) (fun v => v.elim (fun z => six.not_ge z.1) ne)
  rw [OpenSuffix.Inputs.image,CellControlRows.Layout.published,Function.update_of_ne ne,
    CellControlRows.image_outside _ _ le_rfl outside]
  exact t.open_bundle_low owner header place a low

variable (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
include room

/-- All seven setup words for the finite preparer come from the actual control
vector and the freshly published count of the preceding owned-cell scan. -/
theorem Layout.allocatedReport_seed (ready : OpenSuffix.Ready (H) frame m w)
    (controls : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) (first : frame+112 ≤ control) :
    (t.allocatedReports frame control).Seed ((H).control.before ((H).bundleImage frame m) (H).control.cells)
      ((H).image frame m) := by
  have hctl := room.controlEnd.trans t.open_table_order.1
  have atControl (i : Fin 37) : (H).image frame m (control+i.val)=t.controls i.val :=
    (t.open_image_low owner header place _ (by have := i.isLt; omega) (by omega)).trans (controls i)
  have kept (a : ℕ) (low : a<t.cube.cellBank) (ne : a≠frame+90) :
      (H).image frame m a=(H).bundleImage frame m a :=
    (t.open_image_low owner header place a low ne).trans (t.open_bundle_low owner header place a low).symm
  have fw : (H).bundleImage frame m (frame+92)=control := ready.fields.frame.2.2.2.2.2.2.2
  refine ⟨(kept (frame+92) (by omega) (by omega)).trans fw,?_,atControl 17,atControl 27,atControl 22,atControl 14,atControl 7⟩
  exact Function.update_self _ _ _

/-- The signed arena's finite seed at the exact output of any native execution
of all four opening stages. -/
theorem Layout.report_seed_after_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s z : Bank w} {input output : Memory w} {events : List (TeamRAM.Event w)}
    (base : (pub 0).val=frame) (initial : readings input=m)
    (ready : OpenSuffix.Ready (H) frame m w)
    (controls : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) (first : frame+112 ≤ control)
    (run : Runs pub mac OpenSuffix.code s input events z output) :
    (t.allocatedReports frame control).Seed ((H).control.before ((H).bundleImage frame m) (H).control.cells)
      (readings output) := by
  have native : OpenSuffix.Ready (H) (pub 0).val (readings input) w := by rwa [base,initial]
  have image : readings output=(H).image (pub 0).val (readings input) := ((OpenSuffix.run (H) native).sound run).2
  rw [image,base,initial]
  exact t.allocatedReport_seed owner header place room ready controls first

/-- A genuine native directory entry supplies the owner and bank address of each
physical cell. The canonical width comes from the earlier routing geometry,
preserved through both native writers and the first three opening stages. -/
theorem Layout.open_report_sources {input original written : ℕ → ℕ} {R : ℕ}
    (axis : Fin (t.cube.n+1))
    (entry : Evaluator.NativeEntry t.cube frame control axis R input original written)
    (keep : CubeAllocation.HostRetention t.cube frame original written m)
    (widthEnd : offsets+2*t.cube.cables+t.cube.cells ≤ t.cube.header.header)
    (c : ℕ) (hc : c<t.cube.cells) :
    (H).bundleImage frame m (t.cube.hostDirectory+2*c)=(t.cube.receivingOwner frame axis R input c).val ∧
    (H).bundleImage frame m (t.cube.hostDirectory+2*c+1)=t.cube.cellBank+c*t.cube.cellStride ∧
    (H).bundleImage frame m (offsets+2*t.cube.cables+c)=original (offsets+2*t.cube.cables+c) := by
  have high := t.open_table_order.2.1
  have lower := room.offsetsLow
  have upper := room.offsetsEnd
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := t.cube.writer_order
  obtain ⟨_,_,dir⟩ := entry.image
  have own := (dir.hostRows c hc).1
  rw [Nat.mul_comm c 2] at own
  refine ⟨(t.open_bundle_low owner header place _ (by omega)).trans ((keep.tables _ (by omega) (by omega)).trans own),
    (t.open_bundle_low owner header place _ (by omega)).trans (place.bank c hc),?_⟩
  exact (t.open_bundle_low owner header place _ (by omega)).trans (keep.geometry lower _ (by omega) (by omega))

omit place room

/-- The physical routing allocator places the whole canonical-width column
before the signed control vector. This supplies the header bound for every
owned cell's canonical-width readback. -/
theorem Layout.OpenRoom.routing_width_end {t : Layout} {frame origin control live ports bundles width w : ℕ}
    (room : t.OpenRoom frame (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).ends control
      live ports bundles width w)
    (address : control=RoutingOutputs.controlsBase origin t.cube.cables t.cube.cells bundles ports) :
    (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).ends+2*t.cube.cables+t.cube.cells ≤
      t.cube.header.header := by
  have hi := room.controlEnd
  rw [address] at hi
  dsimp only [RoutingOutputs.bases,RoutingOutputs.controlsBase] at hi ⊢
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeOwnerBank.lean
section

/-! # Physical receiving-team words at the signed task builder

The two-word cell directory precedes the transfer records, the private receiving
banks and the signed fragment arrays. Its owner column survives every report
choice and the subsequent stable fragment bucket.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open FragmentRows

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- Every signed report return leaves the lower region intact apart from the
single descriptor count. The actual tape is recovered from the return, so the
claim applies to arbitrary digits, use flags, and empty owner lists. -/
theorem report_return_before_cells {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (alloc : ReportAllocation pre post banks l cs q)
    (r : Returns prepareCellReports pub mac s m) {x : ℕ} (low : x<banks.bankStart) (ne : x≠l.frame+35) :
    r.val.2.2 x=m x := by
  let E := reportReturnEquiv seed mac s
  let tape := E.symm r
  have eq : E tape=r := E.apply_symm_apply r
  have im := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [prepareWrites_image] at im
  have allocated : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  rw [←eq]
  exact ReaderKept.afterReports_word allocated im x low ne

variable {a : SignedTaskArena.Layout} {ctl u v k : ℕ}
local_atom "head" => readings pub 0
local_atom "f" => FragmentRows.Layout.fromFrame head (readings m)

/-- The emitter publishes only its occupied count at control slot 29 below the
fragment arena. The following bucket retains every other word below the cells. -/
theorem fragment_return_before_cells (fit : (f).Fits w (readings m)) (ptr : readings m (head+92)=ctl)
    (words : ∀ i : Fin 37, readings m (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : readings m (head+9) ≤ a.cube.maxRows) (cells : readings m (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (r : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m)
    {x : ℕ} (low : x<a.cube.cellBank) (ne : x≠ctl+29) : readings r.val.2.2 x=readings m x := by
  have order := a.sparse_order place.cells
  have below : ctl+37 ≤ a.fragments.quads := place.beforeBank.trans (order.1.trans order.2.1)
  obtain ⟨e,_,out⟩ := emission_of_return pub mac s m a fit ptr words place.beforeControl below cables raw cells high r.property
  rw [←out]
  have control : (f).control=ctl := ptr
  exact e.original x (control ▸ ne) (.inl (low.trans_le (order.1.trans order.2.1)))

variable {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {R team offsets live ports bundles b : ℕ} {axis : Fin (a.cube.n+1)}
    {input orig written : ℕ → ℕ} {l : ReportLayout} {q : ReportCursor}
    {cs : List (ReportCell l)} {description : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)

local_atom "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local_atom "banks" => a.cube.cellWriter head ctl axis
local_atom "weights" => LocalRow.weightLayout a.cube head axis.val
local_atom "teams" => LocalRow.teamLayout a.cube R

/-- The exact word input of the real task builder on a complete signed return
is the owner column published by the actual checked team schedule. The owned
handoff supplies the protected public tables, and all following word images
are recovered from the consecutive native returns. -/
theorem owner_bank_on_visits (V : SignedPrep.Visits id pub mac s m)
    (entry : NativeEntry a.cube head ctl axis R input orig written)
    (kept : CubeAllocation.HostRetention a.cube head orig written (readings V.owned.val.2.2))
    (openRoom : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (words : ∀ i : Fin 37, readings V.reports.val.2.2 (ctl+i.val)=a.controls i.val)
    (cables : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (raw : readings V.reports.val.2.2 (head+9) ≤ a.cube.maxRows)
    (cells : readings V.reports.val.2.2 (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w) :
    let parts := (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    ∃ scheduled, GroupWeights.ScheduleResult weights teams input scheduled ∧
      ∀ c : Fin a.cube.cells, readings parts.1.val.2.2 ((banks).dest+2*c.val)=
        (banks).written scheduled (banks).cells ((banks).dest+2*c.val) := by
  intro parts
  obtain ⟨scheduled,actual,dir⟩ := entry.image
  refine ⟨scheduled,actual,fun c => ?_⟩
  let x := a.cube.hostDirectory+2*c.val
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have lt := c.isLt
  have bankEnd := a.open_table_order.2.1
  have floor := kept.primary
  have lower : a.cube.publicBase ≤ x := by dsimp only [x]; omega
  have records : x<a.cube.records := by dsimp only [x]; omega
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have gt : head+112 ≤ x := by omega
  have above : ctl+37 ≤ x := by have := openRoom.controlEnd; omega
  have cut := fragment_return_before_cells fit ptr words place cables raw cells high parts.1 inside (by omega)
  have frame : l.frame=head := seed.framePointer.symm
  have reports := report_return_before_cells seed alloc V.reports (x:=x) inside (by omega)
  have img : readings V.controls.val.2.2=(H).image head (readings V.owned.val.2.2) :=
    ((OpenSuffix.run (H) ready).sound V.controls.property).2
  have clear := a.open_image_low owner header position x inside (by omega)
  have pairEnd : (a.cube.pairWriter head).table+3*(a.cube.pairWriter head).count=a.cube.hostDirectory := by
    change a.cube.pairDirectory+3*(a.cube.alphabet*a.cube.alphabet)=a.cube.pairDirectory+3*a.cube.alphabet^2
    rw [pow_two]
  exact cut.trans ((congrArg Fin.val reports).trans ((congrFun img x).trans (clear.trans
    ((kept.tables x lower records).trans (dir.pairRows.outside x (.inr (by dsimp only [x]; omega)))))))

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedArgumentReadback.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Saved operands across the six signed cell argument writers -/

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TypedTaskBuilder CellPacket.Supplement.Batch
open DiagonalTallyAllocation

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
variable {Site : Type} (a : SignedTaskArena.Layout) (team offsets ctl live ports : ℕ)
set_option quotPrecheck false
local_atom "head" => (pub 0).val
local_atom "rows" => a.controlRows team head offsets ctl live ports
local_atom "task" => a.tasks team head offsets ctl
local_atom "fr" => FragmentRows.Layout.fromFrame head (readings m)

private theorem outside_after_tasks {l : Layout} {raw : ℕ → ℕ} {tasks : ℕ → TypedBatch.Task}
    (ar : l.Arenas raw w tasks) {i addr : ℕ} (hi : i<l.before raw l.cells)
    (high : l.bursts+l.burstStride*l.cells ≤ addr) : (tasks i).Outside w addr := by
  obtain ⟨cr,sr,br⟩ := ar.starts i hi
  obtain ⟨p,b⟩ := ar.widths i hi
  have hc := (global_spec l raw hi).1
  have srEnd := Nat.mul_le_mul_left l.scratchStride hc
  have brEnd := Nat.mul_le_mul_left l.burstStride hc
  rw [Nat.mul_succ] at srEnd brEnd
  have cs := ar.calls
  have bs := ar.scratch
  simp only [TypedBatch.Task.Outside,cr,sr,br,Layout.call]
  exact ⟨Or.inr (by omega),Or.inr (by omega),by omega,by omega⟩

/-- The actual sparse argument return keeps both the earlier packet/ID
words and the later operand ledger. The two fixed frame writes and the
short sorted-descriptor patches are excluded at their true addresses. -/
theorem arguments_saved_word {u v k : ℕ} (res : Returns SignedPrep.arguments pub mac s m)
    (place : a.SparsePlacement head ctl) (fit : (fr).Fits w (readings m)) (pointer : readings m (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings m (ctl+j.val)=a.controls j.val)
    (nc : (fr).host.count=a.cube.cables) (nr : readings m (head+9)≤a.cube.maxRows)
    (cc : readings m (head+11)=a.cube.cells) (space : a.endAddress w u v k<2^w)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac s m).symm res
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2, ProducedRoster a rows old placed geom extra src →
    ∀ addr, addr≠ctl+29 → addr≠head+90 → (addr<(rows).sorted ∨ (rows).sorted+(rows).padded≤addr) →
      (addr<a.fragments.start ∨ (a.fragments.limit≤addr ∧ addr<a.before.merged) ∨ a.after.start≤addr) → res.val.2.2 addr=m addr := by
  intro parts old src data addr ctl29 frame90 sorted region
  let t := (rows).toLayout
  have taskBefore := a.task_bounds team head offsets ctl
  change a.before.merged ≤ t.calls ∧ a.before.merged ≤ t.tasks ∧
    t.bursts+t.burstStride*t.cells=a.after.start ∧ t.frame=head at taskBefore
  have taskRoom : t.Arenas old w src.tasks := data.taskArena
  have sc := taskRoom.calls
  have tbl := taskRoom.table
  have bs := taskRoom.scratch
  have merged : a.before.start ≤ a.before.merged := by
    unfold BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement BeforeTasks.tailWidths; omega
  have cm : (rows).merged+t.cells ≤ t.calls := data.callsHigh.2
  have frag : a.fragments.start ≤ a.fragments.limit := by rw [a.fragments.footprint]; omega
  have external : a.fragments.start ≤ a.fragments.external := by
    unfold FragmentArena.Layout.external FragmentArena.Layout.cursors FragmentArena.Layout.triples
      FragmentArena.Layout.pairs FragmentArena.Layout.quads
    omega
  have floor : a.fragments.limit=a.before.start := rfl
  have merged₀ : (rows).merged=a.before.merged := rfl
  have control₀ : (rows).control=ctl := rfl
  have low₀ : a.fragments.start≤t.calls := by omega
  have ptr₀ : t.frame=head := rfl
  obtain ⟨callLo,tableLo,burstEnd,_⟩ := taskBefore
  have quiet : t.scratch ≤ t.bursts := (Nat.le_add_right ..).trans bs
  have burstUpper : t.bursts ≤ a.after.start := (Nat.le_add_right ..).trans burstEnd.le
  have endCall := sc.trans (quiet.trans burstUpper)
  have endTable := tbl.trans (quiet.trans burstUpper)
  have endFrag := floor.le.trans (merged.trans (callLo.trans ((Nat.le_add_right ..).trans endCall)))
  have ctrl : (fr).control=ctl := pointer
  have emit := FragmentRows.emission_of_return pub mac s m a fit pointer controls place.beforeControl
    (place.beforeBank.trans ((a.sparse_order place.cells).1.trans (a.sparse_order place.cells).2.1))
    nc nr cc space parts.1.property
  obtain ⟨e,_,emission⟩ := emit
  have orig : old addr=readings m addr := by
    change readings parts.1.val.2.2 addr=_
    rw [←emission]
    exact e.original addr (by change addr≠(fr).control+29; rw [ctrl]; exact ctl29) (region.imp_right fun high => high.elim And.left (fun h => endFrag.trans h))
  obtain ⟨es,z,mt,run,_,image⟩ := program_run pub mac parts.1.val.2.1 parts.1.val.2.2 t rfl data.fields data.room
  have actual : readings parts.2.1.val.2.2=t.published old := by
    rw [(parts.2.1.property.unique_of_deterministic (by decide) run).2.2]
    exact image
  let patch : SignedTaskArena.SparsePatch Site rows old :=
    ⟨parts.2.1.val.2.2,placed,geom,extra,data.room,actual,data.span⟩
  have no : ¬t.outputAt addr := by
    rintro (h|⟨c,hc,eqn⟩|eqn)
    · rcases region with low|mid|hi <;> omega
    · change addr=t.calls+3*c at eqn
      rcases region with low|mid|hi <;> omega
    · exact frame90 (ptr₀ ▸ eqn)
  have outsideMerge : addr<(rows).merged ∨ (rows).merged+t.cells≤addr := by
    rcases region with lo|mid|hi <;> omega
  have saved := patch.original addr sorted outsideMerge no
  have comp : readings src.compressed addr=old addr := by
    rw [src.image]
    rw [SparseExterior.written_preserve _ _ _ (i:=0) (Nat.zero_le _) addr]
    · change readings (written _ _ _) addr=_
      rw [data.merge,data.count]
      exact saved
    · intro i _ hi
      rw [data.layout] at hi ⊢
      apply SparseExterior.inputRegion_outside a (rows).frame (rows).control src.count src.owned data.globals data.widths hi
      change addr<a.fragments.external ∨ _ ∨ (a.tasks 0 0 0 0).tasks+7*src.count≤addr
      have countMax : src.count≤t.cells := data.count.trans_le (t.before_le old t.cells)
      change addr<a.fragments.external ∨ (a.fragments.limit≤addr ∧ addr<t.tasks) ∨ t.tasks+7*src.count≤addr
      rcases region with h|h|h <;> omega
  have final := congrArg (fun z : Returns SignedPrep.arguments pub mac s m => z.val.2.2)
    ((argumentVisitsEquiv pub mac s m).apply_symm_apply res)
  change parts.2.2.val.2.2=res.val.2.2 at final
  rw [←final,src.return_memory parts.2.2]
  apply Fin.ext
  rw [TypedBatch.preserve src.compressed src.tasks (i:=0) (Nat.zero_le _) addr]
  · exact comp.trans orig
  · intro i _ hi
    rw [data.count] at hi
    rcases region with lo|mid|high
    · exact below t old taskRoom hi (by omega) (.inl (by omega))
    · exact below t old taskRoom hi (by omega) (.inl (by omega))
    · exact outside_after_tasks taskRoom hi (by omega)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPreparedOperands.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Report operands and raw lookup words on one complete signed preparation -/

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
open private supplied_unchanged from OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) (team offsets ctl live ports : ℕ)
    (owner : Fin a.cube.header.d → ℕ) (demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
set_option quotPrecheck false
local_atom "X" => gadgetLookup a pub owner team demand A
local_atom "head" => (pub 0).val
local_atom "controlRows" => a.controlRows team head offsets ctl live ports

/-- These are exactly the three dynamic inputs of the final operand scan,
on the memory reached by the entire argument writer of the native team. -/
theorem prepared_operands_on_visits {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {description : ℕ} {banks : CellBanks.Layout} (V : SignedPrep.Visits a.id pub mac s m)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (deck : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (packet : A.packetBase=a.cube.header.packetBase)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : l.zeroAddr=a.cube.stop) (wpos : 0<w) (dim : l.parameters+l.gadgets≤2^w) (width : l.countWidth≤w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (sortedLo : head+112≤(controlRows).sorted) (sortedHi : (controlRows).sorted+(controlRows).padded≤a.cube.header.packetBase)
    (ctlLo : head+112≤ctl) (ctlHi : ctl+37≤a.cube.header.packetBase)
    {u v k : ℕ} (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings V.reports.val.2.2 (head+11)=a.cube.cells)
    (space : a.endAddress w u v k<2^w)
    {Site : Type} (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster a controlRows (readings parts.1.val.2.2) placed geom extra src) :
    let rows := cellsOfTape cs ((reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    CubePacket.WordPrepared X a.id pub V.arguments.val.2.2 ∧
      supplied V.arguments.val.2.2 (cellEnd rows q) q.descriptors (cellOperands rows q) ∧
      (V.arguments.val.2.2 (head+35)).val=(cellOperands rows q).length := by
  intro rows
  obtain ⟨src,produced⟩ := production
  have keep := ScheduleClock.arguments_saved_word a team offsets ctl live ports V.arguments place fit pointer controls
    nc nr cc space placed geom extra src produced
  have readyDeck := wordPrepared_on_reports a owner team demand A V H deck packet (ctlLo.trans (by omega))
    openPlace openReady seed alloc seed.framePointer.symm start count stride
  have actual : ReportAllocation a.before a.after banks l rows q := alloc.tape _ _
  have lo : a.cube.header.packetBase≤a.cube.cellBank := by
    have base := a.cube.group_order.1
    have sp := a.cube.separated
    have b : a.cube.pairBase ≤ a.cube.cellBank := Nat.le_add_right ..
    have p : a.cube.header.packetBase ≤ a.cube.packetEnd := Nat.le_add_right ..
    have q : a.cube.packetEnd ≤ a.cube.singleBank := by unfold CubeArena.Layout.singleBank; omega
    omega
  have past : a.cube.stop<a.fragments.start := by
    change a.cube.stop < CubeConstants.arenaEnd a.cube.stop a.id
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
    omega
  have before := a.literal_bounds.2
  have cb := a.literal_bounds.1
  have cd : a.cube.cellBank≤a.cube.stop := cb ▸ Nat.le_add_right ..
  have frame := seed.framePointer
  have hz : a.cube.stop ≠ l.frame+35 := by have h := alloc.frameBefore; omega
  have zd := alloc.read_before_tasks seed mac _ V.reports a.cube.stop hz (.inr (by rw [start,count,stride,cb]; omega))
  have passed : (V.controls.val.2.2 l.zeroAddr).val=0 := by rw [zero,←zd]; exact readyDeck.zero
  obtain ⟨os,num⟩ := receivedOperands alloc seed mac _ V.reports start count stride zero passed wpos dim width source
  constructor
  · apply CubePacket.WordPrepared.transfer X readyDeck
    intro addr read
    rcases gadgetLookup_readAt a pub owner team demand A packet read with ⟨j,hj,rfl⟩ | h | h
    · simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      exact keep _ (by omega) (by omega) (.inl (by omega)) (.inl (by omega))
    · exact keep _ (by omega) (by omega) (.inr (by omega)) (.inl (by omega))
    · change a.cube.stop ≤ addr ∧ addr<a.fragments.start at h
      exact keep _ (by omega) (by omega) (.inr (by omega)) (.inl (by omega))
  constructor
  · apply supplied_unchanged V.reports.val.2.2 _ _ _ (cellOperands rows q) os
    intro addr read
    obtain ⟨lower,region⟩ := actual.signedOperand_region addr read start count stride zero
    exact keep addr (by omega) (by omega) (.inr (by omega)) region
  · exact (congrArg Fin.val (keep _ (by omega) (by omega) (.inl (by omega)) (.inl (by omega)))).trans num

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorRetainedClockGeometry.lean
section

/-! # The public geometry counts used by the finite post-routing clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator Packing BorderVNP.Cube VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ScheduleClock
open private host_order from OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits

variable (a : Layout) {team frame offsets control live ports bundles b : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (hdr : Fin bundles → BottomReports.BundleHeader)
local_atom "H" => a.openInputs team frame offsets control live ports bundles b owner hdr

/-- The published label chooser and later host scan use precisely the same
cable count. The three remaining opening-loop lengths fit in the physical
word array of the retained emitter, including its private controls and tail. -/
theorem Layout.retained_open_counts {initial written ready : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention a.cube frame initial written ready)
    (liveCount controls packetWords : ℕ) :
    let out := a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells bundles liveCount+
      ((a.cube.cells+(bundles+a.cube.cells))+(controls+packetWords)))
    (HostScatter.Layout.fromFrame frame ready).count=(LabelIndex.layout frame initial).cableCount ∧
      (H).bundles.cells ≤ out ∧ (H).bundles.bundles ≤ out ∧ (H).control.cells ≤ out ∧ packetWords ≤ out := by
  intro out
  have base := keep.primary
  refine ⟨keep.lower (frame+7) (by omega) (by omega) (by omega),?_⟩
  change a.cube.cells ≤ out ∧ bundles ≤ out ∧ a.cube.cells ≤ out ∧ packetWords ≤ out
  dsimp only [out]
  omega

/-- The physical task columns lie in the same public power-of-two buffer as
the actual packet geometry template, including the degenerate empty grid. -/
theorem Layout.retained_cell_fit {E I Orig : Type} {s : ℕ}
    (T : CellPacketGeometry.LiveWords.Template E I Orig s a.cube.cells) (team frame offsets control : ℕ) :
    (a.tasks team frame offsets control).cells ≤ 2^T.publicDepth := by
  change a.cube.cells ≤ 2^T.publicDepth
  exact (Nat.le_add_right a.cube.cells T.atoms.length).trans ((Nat.le_add_right _ _).trans T.sort_rooms.1)

variable {w : ℕ} {s : Bank w} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {entry : Memory w}
    {initial written : ℕ → ℕ} (base : (pub 0).val=frame)
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (valid : OpenSuffix.Ready (a.openInputs team frame offsets control live ports bundles b owner hdr) frame (readings entry) w)
    (place : OpenSuffix.Placement (a.openInputs team frame offsets control live ports bundles b owner hdr)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac s entry)
    {banks : CellBanks.Layout} {scalars digits : ℕ} {source : ℕ → ℕ}
    (directory : Reports.Directory pub opened.val.2.2 a.before banks
      (a.controlRows team frame offsets control live ports) source scalars digits)
    (bankAt : banks.bankStart=a.cube.cellBank)
    (reported : Returns prepareReports pub mac opened.val.2.1 opened.val.2.2)
    (fr : FragmentDirectoryInput pub reported.val.2.2)

include base keep valid place directory bankAt in
/-- On every actual open and scalar-report return, the three sparse input scans
use exactly the earlier charged public chooser counts, including holes in the
cable table and only populated delivery rows. The report matrix can be arbitrary. -/
theorem Layout.retained_fragment_counts :
    fr.layout.host.count=(LabelIndex.layout frame initial).cableCount ∧
      fr.layout.count=(LabelIndex.layout frame initial).deliveryCount ∧
      fr.layout.cells=(LabelIndex.layout frame initial).cells := by
  have atFrame : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by
    simpa only [base] using valid
  have read : readings opened.val.2.2=(H).image (pub 0).val (readings entry) :=
    ((OpenSuffix.run (H) atFrame).sound opened.property).2
  have image : readings opened.val.2.2=(H).image frame (readings entry) :=
    read.trans (congrArg (fun z => (H).image z (readings entry)) base)
  have preserves (j : ℕ) (old : j<112) (h13 : j ≠ 13) (h46 : j ≠ 46) (h90 : j ≠ 90) :
      readings reported.val.2.2 (frame+j)=initial (frame+j) := by
    have rb := keep.primary
    have low : frame+j<a.cube.cellBank := (show frame+j < a.cube.header.header by omega).trans_le (host_order a.cube).1
    exact (directory.low reported _ (bankAt.symm ▸ low)).trans ((congrFun image _).trans
      ((a.open_image_low owner hdr place _ low (by omega)).trans (keep.lower _ (by omega) (by omega) (by omega))))
  rw [fr.loaded]
  change readings reported.val.2.2 ((pub 0).val+7)=initial (frame+7) ∧
    readings reported.val.2.2 ((pub 0).val+9)=initial (frame+9) ∧
    readings reported.val.2.2 ((pub 0).val+11)=initial (frame+11)
  rw [base]
  exact ⟨preserves 7 (by decide) (by decide) (by decide) (by decide),
    preserves 9 (by decide) (by decide) (by decide) (by decide),
    preserves 11 (by decide) (by decide) (by decide) (by decide)⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorFragmentReportWords.lean
section

/-! # Original words at a finite scalar reporter return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator Packing BorderVNP.Cube VPVNP.BurstRAM RoutingISA.Evaluator ScheduleClock
open private host_order from OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits

/-- The immutable part of the primary frame and the actual cell bank pointers
at a scalar report exit. A signed report may additionally write the descriptor count at frame word 35. -/
structure ReportWords (a : Layout) (frame : ℕ) (initial written result : ℕ → ℕ) (signed : Bool := false) : Prop where
  primary : frame+112 ≤ a.cube.header.header
  lower : ∀ x < a.cube.header.header, x≠frame+13 → x≠frame+46 → x≠frame+90 → (signed = true → x≠frame+35) → result x=initial x
  banks : ∀ c<a.cube.cells, result (a.cube.hostDirectory+c*2+1)=written (a.cube.hostDirectory+c*2+1)

variable (a : Layout) {team frame offsets control live ports bundles b : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (hdr : Fin bundles → BottomReports.BundleHeader)
local_atom "H" => a.openInputs team frame offsets control live ports bundles b owner hdr

/-- A chronological report can only touch its assigned banks and report
directories. Below those banks the opened control count is the one extra
primary word changed by the four opening passes. -/
theorem Layout.report_words {w : ℕ} {s : Bank w} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {entry : Memory w} {initial written : ℕ → ℕ} (base : (pub 0).val=frame)
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (valid : OpenSuffix.Ready (H) frame (readings entry) w)
    (place : OpenSuffix.Placement (H) a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac s entry) {banks : CellBanks.Layout} {scalars digits : ℕ} {source : ℕ → ℕ}
    (dir : Reports.Directory pub opened.val.2.2 a.before banks (a.controlRows team frame offsets control live ports)
      source scalars digits) (bankAt : banks.bankStart=a.cube.cellBank)
    (reported : Returns prepareReports pub mac opened.val.2.1 opened.val.2.2) :
    ReportWords a frame initial written (readings reported.val.2.2) := by
  have atFrame : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by simpa only [base] using valid
  have img := ((OpenSuffix.run (H) atFrame).sound opened.property).2
  rw [base] at img
  have opening (x : ℕ) (low : x<a.cube.cellBank) (ne : x≠frame+90) :
      readings reported.val.2.2 x=readings entry x :=
    (dir.low reported _ (bankAt.symm ▸ low)).trans ((congrFun img x).trans (a.open_image_low owner hdr place x low ne))
  obtain ⟨headBelow,_,_,hostBelow,_,_⟩ := host_order a.cube
  refine ⟨keep.primary,fun x hx n13 n46 n90 _ => (opening x (hx.trans_le headBelow) n90).trans
    (keep.lower x hx n13 n46),?_⟩
  intro c hc
  obtain ⟨first,pubEnd,link,ownerEnd,pairEnd,hostEnd,_,_⟩ := a.cube.writer_order
  have before := keep.primary
  have inTable : a.cube.publicBase ≤ a.cube.hostDirectory+c*2+1 ∧
      a.cube.hostDirectory+c*2+1 < a.cube.records := by omega
  exact (opening _ (by omega) (by omega)).trans (keep.tables _ inTable.1 inTable.2)

variable {a : Layout} {initial written result : ℕ → ℕ} {signed : Bool} (h : ReportWords a frame initial written result signed)

include h

/-- Original primary words outside the three updated counters. -/
theorem ReportWords.frame_word (j : ℕ) (old : j<112) (a13 : j≠13) (a46 : j≠46) (a90 : j≠90)
    (a35 : signed = true → j≠35 := by simp) :
    result (frame+j)=initial (frame+j) := by
  have low := h.primary
  exact h.lower _ (by omega) (by omega) (by omega) (by omega) (by intro hs; have := a35 hs; omega)

/-- The whole geometry buffer survives the report below the secondary arena. -/
theorem ReportWords.geometry (x : ℕ) (lo : frame+112 ≤ x) (hi : x<a.cube.header.header) : result x=initial x :=
  h.lower x hi (by omega) (by omega) (by omega) (by intro; omega)

/-- All native label chooser frame words remain available at the later report. -/
theorem ReportWords.labelLayout : LabelIndex.layout frame result = LabelIndex.layout frame initial := by
  dsimp only [LabelIndex.layout]
  congr 1 <;> exact h.frame_word _ (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)

/-- Endpoints decoded by the reported fragment generator are exactly the
earlier populated endpoints, including all zero-width cable slots. -/
theorem ReportWords.endpoints (e : LabelIndex.Endpoints (LabelIndex.layout frame initial) initial)
    {origin cableCount raw count : ℕ} (cables : initial (frame+6)=origin) (edges : initial (frame+7)=cableCount)
    (delivery : initial (frame+8)=raw) (entries : initial (frame+9)=count)
    (cableLow : frame+112 ≤ origin) (cableHigh : origin+3*cableCount ≤ a.cube.header.header)
    (rawLow : frame+112 ≤ raw) (rawHigh : raw+7*count ≤ a.cube.header.header) :
    LabelIndex.Endpoints (LabelIndex.layout frame result) result := by
  rw [h.labelLayout]
  constructor
  · intro i hi
    have src := (e.cables i hi).1
    have dst := (e.cables i hi).2
    change i < initial (frame+7) at hi
    rw [edges] at hi
    dsimp only [LabelIndex.cableAt,LabelIndex.layout] at src dst ⊢
    rw [cables] at src dst ⊢
    rw [h.geometry (origin+i*3) (by omega) (by omega),h.geometry (origin+i*3+1) (by omega) (by omega)]
    exact ⟨src,dst⟩
  · intro i hi
    have row := e.deliveries i hi
    change i < initial (frame+9) at hi
    rw [entries] at hi
    dsimp only [LabelIndex.deliveryAt,LabelIndex.layout] at row ⊢
    rw [delivery] at row ⊢
    rw [h.geometry (raw+i*7+4) (by omega) (by omega)]
    exact row

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorOpenBoxDelivery.lean
section

/-! # Retained opaque finite boxes across all four genuine opening passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube RoutingISA Packing Crossing

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)
local_atom "H" => HostScatter.Layout.fromFrame frame mem

/-- An opaque word above its cell's supplied prefix is outside the true host
scatter destination on either endpoint and on every other cell. Empty cable
rows require no address assumption. -/
theorem host_avoids_private (supply : Fin a.cells → ℕ) (room : ∀ c, supply c≤a.cellStride)
    (pointer : mem (frame+72)=a.hostDirectory)
    (banks : ∀ c<a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride)
    (ends : ∀ i<(H).count, ∀ side, (H).width mem i ≠ 0 → ∃ c : Fin a.cells,
      (H).cell mem i side=c.val ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ supply c)
    (c : Fin a.cells) (k : ℕ) (after : supply c ≤ k) (inside : k < a.cellStride) :
    ∀ i<(H).count, ∀ side, (H).Owned mem i side →
      a.cellBank+c.val*a.cellStride+k < (H).dest mem i side ∨
        (H).dest mem i side+(H).width mem i ≤ a.cellBank+c.val*a.cellStride+k := by
  intro i hi side _
  by_cases zero : (H).width mem i=0
  · rw [zero,Nat.add_zero]
    omega
  obtain ⟨other,codes,bound⟩ := ends i hi side zero
  have dest : (H).dest mem i side = a.cellBank+other.val*a.cellStride+mem ((H).relative+2*i+side.toNat) := by
    change mem (mem (frame+72)+2*(H).cell mem i side+1)+_ = _
    rw [pointer,codes,banks _ other.isLt]
  rw [dest]
  rcases lt_trichotomy other.val c.val with before|same|later
  · have edge := (Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt before))
    rw [Nat.succ_mul] at edge
    have fits := bound.trans (room other)
    omega
  · obtain rfl := Fin.ext same
    omega
  · have edge := (Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt later))
    rw [Nat.succ_mul] at edge
    omega

end FiniteEvaluator.CubeAllocation

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs BorderVNP.Cube
open CellSparse.Packet.Source (Delivered)
open private host_order from OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits

variable (a : Layout) {team frame offsets control live portCount bundles b bits : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
    {D s m n d k J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {width : P → ℕ}
    (N : Network D P width) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cube.cells d k bits σ) {x : σ → Bool} {original : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^bits)
    (space : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
local_atom "H" => a.openInputs team frame offsets control live portCount bundles b owner header

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {entry : Memory w}
    {geo : ℕ → ℕ} (atFrame : (pub 0).val=frame)
    (old : Header frame origin m a.cube.cells J (readings entry)) (image : Image F original ports x origin geo)
    (retained : ∀ z, origin ≤ z → z<origin+5*m → readings entry z=geo z)
    (first : frame+112 ≤ a.cube.header.header)
    (ready : OpenSuffix.Ready (a.openInputs team frame offsets control live portCount bundles b owner header)
      frame (readings entry) w)
    (placed : OpenSuffix.Placement (a.openInputs team frame offsets control live portCount bundles b owner header)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac reg entry)

include rep codes fit space old image retained atFrame first ready placed in
/-- Every meaningful bit of an actually delivered opaque original remains at
its emitted absolute address on the successful open return, even within a bank
whose other slots receive both endpoints of nonempty crossing cables. -/
theorem Layout.opened_delivered {description : ℕ} (c : Fin a.cube.cells) (start length : ℕ)
    (fs : List CellSparse.Factor) (beyond : suppliedSize N cell c ≤ start)
    (small : start+description ≤ a.cube.cellStride)
    (received : Delivered (description:=description) (readings entry) (a.cube.cellBank+c.val*a.cube.cellStride+start) length fs) :
    Delivered (description:=description) (readings opened.val.2.2) (a.cube.cellBank+c.val*a.cube.cellStride+start) length fs := by
  have past : a.cube.stop ≤ a.before.start := by
    apply le_trans _ a.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have deck := OpenSuffix.afterDeck_of_allocation (H) a.before past
    placed.ranges placed.bundles placed.four placed.six
  have atBase : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by simpa only [atFrame] using ready
  have output : readings opened.val.2.2=(H).image (pub 0).val (readings entry) :=
    ((OpenSuffix.run (H) atBase).sound opened.property).2
  rw [atFrame] at output
  have ends := CubeAllocation.host_ends_supplied a.cube frame (readings entry) N cell aux siteID edgeID portID F
    rep codes fit old image retained
  intro j used
  let addr := a.cube.cellBank+c.val*a.cube.cellStride+(start+j.val)
  have smaller : start+j.val<a.cube.cellStride := by have := j.isLt; omega
  have below : addr<a.cube.stop := by
    have bound := Nat.mul_le_mul_right a.cube.cellStride c.isLt
    rw [Nat.succ_mul] at bound
    change a.cube.cellBank+c.val*a.cube.cellStride+(start+j.val)<a.cube.cellBank+a.cube.cells*a.cube.cellStride
    omega
  have bankLow : frame+112 ≤ a.cube.cellBank := first.trans (host_order a.cube).1
  have clear := OpenSuffix.image_outside (H) frame (readings entry) addr
    (CubeAllocation.host_avoids_private a.cube frame (readings entry) (fun c => suppliedSize N cell c) space
      placed.pointer placed.bank ends c (start+j.val) (beyond.trans (Nat.le_add_right ..)) smaller)
    (.inl (below.trans_le deck.ranges)) (.inl (below.trans_le deck.bundles)) (by
      have four := deck.four
      have six := deck.six
      have base : (H).control.frame=frame := rfl
      simp only [CellControlRows.Layout.outputs,base]
      dsimp only [addr] at *
      omega)
  have preserved := (congrFun output addr).trans clear
  change readings opened.val.2.2 (a.cube.cellBank+c.val*a.cube.cellStride+start+j.val)=_
  rw [Nat.add_assoc _ start j.val]
  exact preserved.trans (by simpa only [addr,Nat.add_assoc] using received j used)


include atFrame ready placed in
/-- All unchanged public packet words between the primary frame and the cube
header survive the owned traversal and all four opening passes. This single
range includes public box descriptors, serialized records and the original
pointer directory wherever their native output extent lies in it. -/
theorem Layout.opened_public_word {initial written : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (addr : ℕ) (lo : frame+112 ≤ addr) (hi : addr<a.cube.header.header) :
    readings opened.val.2.2 addr = initial addr := by
  have atBase : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by simpa only [atFrame] using ready
  have got := congrFun ((OpenSuffix.run (H) atBase).sound opened.property).2 addr
  change readings opened.val.2.2 addr=(H).image (pub 0).val (readings entry) addr at got
  rw [atFrame] at got
  exact got.trans ((a.open_image_low owner header placed addr (hi.trans_le (host_order a.cube).1) (by omega)).trans
    (keep.lower addr hi (by omega) (by omega)))

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorOpenedHostWords.lean
section

/-! # Real post-host supplied words across the remaining finite opening passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator Packing BorderVNP.Cube
open private host_order from OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits

/-- The true bundle and control writer preserve each word from the host
scatter inside the selected cell deck, including both crossing endpoints
and the original free-port operands. -/
theorem Layout.opened_host_word (a : Layout) {w : ℕ} {pub : Arg → Word w} {entry : Memory w}
    {regs : Bank w} {mac : TeamOpcode.Macros w 8} (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings entry) w)
    (placed : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings entry))
    (first : (pub 0).val+112 ≤ a.cube.header.header)
    (opened : Returns OpenSuffix.code pub mac regs entry) (c : Fin a.cube.cells)
    (j : Fin a.cube.cellStride) :
    let k := a.cube.cellBank+c.val*a.cube.cellStride+j.val
    readings opened.val.2.2 k=OpenSuffix.hostImage (pub 0).val (readings entry) k := by
  intro k
  have past : a.cube.stop ≤ a.before.start := by
    apply le_trans _ a.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have deck := OpenSuffix.afterDeck_of_allocation H a.before past placed.ranges placed.bundles placed.four placed.six
  have below : k<a.cube.stop := by
    have limit := Nat.mul_le_mul_right a.cube.cellStride c.isLt
    rw [Nat.succ_mul] at limit
    change a.cube.cellBank+c.val*a.cube.cellStride+j.val<a.cube.cellBank+a.cube.cells*a.cube.cellStride
    have := j.isLt
    omega
  apply HostScatter.read_host_after_controls H ready opened.property k
  · exact Or.inl (below.trans_le deck.ranges)
  · exact Or.inl (below.trans_le deck.bundles)
  · have start := first.trans (host_order a.cube).1
    have four := deck.four
    have six := deck.six
    simp only [CellControlRows.Layout.outputs,ready.controlBase]
    dsimp only [k] at *
    omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeOwnerBankRoster.lean
section

/-! # The reached selector's cell owners on the native positive prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CellPacket CellPacket.Supplement.Batch TypedTaskBuilder
open BorderVNP.Cube Physical FiniteEvaluator DiagonalTallyCellReports PositiveTeam

variable {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {Site : Type}

/-- The actual two-word cell writer shares the checked native scheduler's label,
digit, and owner fields. The layout proof uses the length-only cube address order. -/
theorem cell_schedule_layout (ar : CubeArena.Layout) (head ctl R : ℕ) (axis : Fin (ar.n+1)) :
    CellBanks.ScheduleLayout (ar.cellWriter head ctl axis) (LocalRow.weightLayout ar head axis.val) (LocalRow.teamLayout ar R) := by
  obtain ⟨_,labels,owner,_,_,_,_,_⟩ := ar.writer_order
  have totals : ar.groupWeights≤ar.teamTotals := Nat.le_add_right ..
  exact ⟨rfl,rfl,rfl,rfl,rfl,labels,labels.trans totals,labels.trans owner⟩

variable {a : SignedTaskArena.Layout} {ctl u v k R team offsets live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {input orig written : ℕ → ℕ}
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    (select : Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h)
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)

set_option quotPrecheck false
local_atom "head" => readings pub 0
local_atom "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local_atom "rows" => a.controlRows team head offsets ctl live ports
local_atom "banks" => a.cube.cellWriter head ctl decl.1
local_atom "weights" => LocalRow.weightLayout a.cube head decl.1.val
set_option quotPrecheck false in
local_atom "actualOwner" => fun c : Fin a.cube.cells =>
  greedyOwner R a.cube.b a.cube.s label recv width select (label c (chosen a.cube.b a.cube.s select))

set_option maxHeartbeats 1200000 in
/-- The actual complete positive preparation returns a directory of all global
cells whose first column contains the selector-dependent greedy owner. Its
source includes the received physical declaration, the original report headers
and the sparse input on this very prefix's native task-builder output. -/
theorem selected_ownerTable_on_visits (V : SignedPrep.Visits id pub mac s m)
    (passing : passesLengths a.cube.b a.cube.s select decl)
    (physical : GroupWeights.PhysicalImage weights input a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width)
    (entry : NativeEntry a.cube head ctl decl.1 R input orig written)
    (kept : CubeAllocation.HostRetention a.cube head orig written (readings V.owned.val.2.2))
    (openRoom : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (words : ∀ i : Fin 37, readings V.reports.val.2.2 (ctl+i.val)=a.controls i.val)
    (cables : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (raw : readings V.reports.val.2.2 (head+9) ≤ a.cube.maxRows)
    (cells : readings V.reports.val.2.2 (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2, ProducedRoster a rows old p geom extra src →
    OwnerTable pub (SignedPrep.visitsEquiv id pub mac s m V).val.2.2 ⟨team,a.before.limit,a.cube.cells⟩
      (ownerWord actualOwner) := by
  intro parts old src data
  obtain ⟨scheduled,sched,held⟩ := owner_bank_on_visits owner header V entry kept openRoom position ready seed alloc
    place fit ptr words cables raw cells high
  have roster := ownerTable_on_arguments V.arguments rows a ctl p geom extra src rfl data.fields data.room data.span
    data.frameLow.1 data.frameLow.2 data.callsHigh.1 data.callsHigh.2 data.merge data.count data.layout
    data.globals data.widths data.early rfl le_rfl
  rw [SignedPrep.visitsEquiv_outState id pub mac V]
  exact OwnerTable.from_selected_bank (pub := pub) (m := V.arguments.val.2.2)
    (g := weights) (teams := LocalRow.teamLayout a.cube R) («banks» := banks)
    (orig := input) (scheduled := scheduled) (decl := decl)
    select passing label recv width (cell_schedule_layout a.cube head ctl R decl.1) sched physical
    (rows).toLayout old team a.before.limit rfl rfl rfl rfl held roster

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalVisitedReaderWords.lean
section

/-! # Protected words through all signed controls, reports, and private task writers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation
open DiagonalTallyCellReports TeamContraction.ProcessorSlots CellPacket CellPacket.Supplement.Batch
open SignedTaskArena
set_option maxHeartbeats 1600000

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {a : SignedTaskArena.Layout} {u v k ctl team offsets live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
local_atom "head" => readings pub 0
local_atom "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local_atom "rows" => a.controlRows team head offsets ctl live ports

/-- A returning public suffix through its actual published compact task list
preserves all low startup banks. Only the report and owned-task counts are
published below the public control directory. -/
def KeptToCalls {w : ℕ} (A : StartupArena) (frame : ℕ) (owned calls : Memory w) : Prop :=
  ∀ x < A.next, x≠frame+35 → x≠frame+90 → calls x=owned x

/-- Inspect the actual emitted reports and all six returning argument stages.
The physical task source bounds the writes of the sparse compressor and typed
serializer at their true destination row, even for a zero-length task list. -/
theorem keptToCalls_on_visits {Site : Type} (A : StartupArena)
    (V : SignedPrep.Visits id pub mac s m) (axis : Fin (a.cube.n+1))
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (words : ∀ i : Fin 37,readings V.reports.val.2.2 (ctl+i.val)=a.controls i.val)
    (cables : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (rawCount : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows)
    (cells : readings V.reports.val.2.2 (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w)
    (belowCube : A.next ≤ a.cube.header.header) (belowControl : A.next ≤ ctl)
    (belowGeometry : A.next ≤ a.p.sorted)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2, ProducedRoster a rows old p geom extra src →
      KeptToCalls A head V.owned.val.2.2 (SignedPrep.visitsEquiv id pub mac s m V).val.2.2 := by
  intro parts old src roster x hx ne35 ne90
  obtain ⟨bank,_,_,_,_,_,external,counts,_,merged,calls,tasks,_⟩ :=
    a.reader_bounds A team head offsets ctl belowCube
  have cellLow : x < a.cube.cellBank := hx.trans_le bank
  have controls := ((OpenSuffix.run H ready).sound V.controls.property).2
  have ctlWord : V.controls.val.2.2 x = V.owned.val.2.2 x :=
    Fin.ext ((congrFun controls x).trans (a.open_image_low owner header position x cellLow ne90))
  have repWord := report_return_before_cells seed alloc V.reports (x:=x) cellLow
    (by rw [←seed.framePointer]; exact ne35)
  have frWord := fragment_return_before_cells fit ptr words place cables rawCount cells high parts.1 cellLow (by omega)
  obtain ⟨_,_,_,taskRun,_,taskImage⟩ := TypedTaskBuilder.program_run pub mac parts.1.val.2.1 parts.1.val.2.2
    (rows).toLayout rfl roster.fields roster.room
  have im : readings parts.2.1.val.2.2=(rows).toLayout.published old := by
    rw [(parts.2.1.property.unique_of_deterministic (by decide) taskRun).2.2]
    exact taskImage
  let patched := written parts.2.1.val.2.2 src.merge src.count
  have patch : patched x=parts.1.val.2.2 x := by
    dsimp only [patched]
    rw [roster.merge,roster.count]
    exact ReaderKept.afterSupplement_word (rows) parts.1.val.2.2 parts.2.1.val.2.2 p geom extra
      roster.room im roster.span A.next x hx ne90 ⟨calls,tasks,belowGeometry,merged⟩
  have sparse := ReaderKept.afterSparse_word src.layout src.owned src.image A.next x hx (by
    rw [roster.layout]; exact ⟨external,tasks,counts⟩)
  have tab : TypedBatch.written src.compressed src.tasks src.count x=src.compressed x := by
    apply TypedBatch.preserve src.compressed src.tasks (i:=0) (Nat.zero_le _) x
    intro i _ hi
    rw [roster.count] at hi
    exact TypedTaskBuilder.below (rows).toLayout old roster.taskArena hi
      (hx.trans_le (calls.trans ((Nat.le_add_right ..).trans roster.taskArena.calls))) (.inl (hx.trans_le calls))
  have endState := congrArg (fun r : Returns SignedPrep.arguments pub mac V.reports.val.2.1 V.reports.val.2.2 => r.val.2.2)
    ((argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).apply_symm_apply V.arguments)
  change parts.2.2.val.2.2=V.arguments.val.2.2 at endState
  rw [SignedPrep.visitsEquiv_outState,←endState,src.return_memory parts.2.2]
  exact tab.trans (sparse.trans (patch.trans ((Fin.ext frWord).trans (repWord.trans ctlWord))))

/-- Reader snapshot at the actual entry to the private calls. -/
theorem KeptToCalls.reader {A : StartupArena} {entries pins : ℕ} {boot pinMem owned calls : Memory w}
    (h : KeptToCalls A A.frame owned calls) (old : ReaderKept A entries pins boot pinMem owned)
    (packet : entries*w≤A.copied) (index : pins≤A.count) : ReaderKept A entries pins boot pinMem calls := by
  apply old.advance
  intro x hx
  exact h x (hx.below packet index) (hx.ne_field (by decide) (by decide)) (hx.ne_field (by decide) (by decide))

/-- The copied subtotal field and every boot operand used for its later
comparison are protected by the same stage-by-stage word equality. -/
theorem KeptToCalls.headerSeed {reserve axes groups cap width : ℕ} {A : StartupArena} {a : SignedTaskArena.Layout}
    {u : ℕ} {owned calls : Memory w}
    (p : TeamContraction.JointHeader.PositiveFields reserve axes groups cap a.cube.teams a.dim width)
    (h : KeptToCalls A (pub 0).val owned calls) (frame : (pub 0).val=A.frame)
    (size : A.header=TeamContraction.JointHeader.PositiveFields.width reserve axes groups cap a.cube.teams a.dim width) :
    let raw := rawAddress A reserve axes groups cap
    HeaderSeed a p pub raw u owned → HeaderSeed a p pub raw u calls := by
  intro raw old
  apply old.transfer
  intro x hx
  have read := frame ▸ hx
  obtain ⟨low,_,next⟩ := rawAddress_room a A size
  exact h x ((seedRead_before_pins a A size read).trans_le next)
    (frame ▸ headerSeedRead_other read low (j:=35) (by decide) (by decide))
    (frame ▸ headerSeedRead_other read low (j:=90) (by decide) (by decide))

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedVisitFinish.lean
section

/-! # Actual finish receipts and clocks after the full supported pre-call program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.Evaluator.ScheduleClock

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) (team : Fin a.cube.teams) (offsets ctl live ports : ℕ)
    (owner : Fin a.cube.header.d → ℕ) (demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
set_option quotPrecheck false
local_atom "X" => gadgetLookup a pub owner team.val demand A
local_atom "head" => (pub 0).val
local_atom "controlRows" => a.controlRows team.val head offsets ctl live ports

/-- From the original owned packet and actually returned pin/route/report/task
instructions, construct the receipt and uniform finish charge at each subsequent
private-call return. Guesses from the report tape may be arbitrary. -/
theorem finish_on_supported_visits {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {description : ℕ} {banks : CellBanks.Layout} (V : SignedPrep.Visits a.id pub mac s m)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (deck : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (packet : A.packetBase=a.cube.header.packetBase)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : l.zeroAddr=a.cube.stop) (wpos : 0<w) (dim : l.parameters+l.gadgets≤2^w) (width : l.countWidth≤w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (sortedLo : head+112≤(controlRows).sorted) (sortedHi : (controlRows).sorted+(controlRows).padded≤a.cube.header.packetBase)
    (ctlLo : head+112≤ctl) (ctlHi : ctl+37≤a.cube.header.packetBase)
    {u v k : ℕ} (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings V.reports.val.2.2 (head+11)=a.cube.cells)
    (space : a.endAddress w u v k<2^w)
    {Site : Type} (placedSide : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster a controlRows (readings parts.1.val.2.2) placedSide geom extra src)
    {reserve axes groups hdrCap subt : ℕ} (startup : StartupArena)
    (fields : PositiveFields reserve axes groups hdrCap a.cube.teams a.dim subt)
    (initial : HeaderSeed a fields pub (rawAddress startup reserve axes groups hdrCap) team.val V.arguments.val.2.2)
    (headEq : head=startup.frame) (layout : l.parameters=a.p.parameters ∧ l.gadgets=a.p.report.gadgets)
    (vertices : (X).frame.count ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (ids : ∀ i,a.id (((X).visits i).entry demand)<l.gadgets)
    (header : startup.header=PositiveFields.width reserve axes groups hdrCap a.cube.teams a.dim subt)
    (position : startup.next≤a.cube.header.header) (teamFit : a.cube.teams<2^w) (subtWidth : subt≤w)
    (call : Returns callOwnedCells pub mac V.arguments.val.2.1 V.arguments.val.2.2)
    (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2) :
    let reports := cellsOfTape cs ((reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    ∃ rows : Fin a.cube.teams → Fin a.dim → ℕ,
    ∃ receipt : FinishInput team rows subt pub mac call.val.2.1 call.val.2.2 fields.tallyWords,
      receipt.post=a.after ∧
      (∀ i<a.after.start, i≠head+35 → receipt.selected i=call.val.2.2 i) ∧
      ∀ pubWords powers units, reports.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords →
        teamWeighted reports ≤ powers → 1 ≤ units →
        (X).frame.count ≤ TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s * units →
        traceCost z.val.1 ≤ cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s (X).frame.width*units +
          64*(pubWords+powers+TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s*units)+
          512*(a.cube.teams+1)*(a.dim+1)*(w+1) ∧
        ∀ P L, pubWords≤P → powers≤L → units≤2*L →
          Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) team a P L
            (cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s (X).frame.width)
            (TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
            pub mac call.val.2.1 call.val.2.2 z) := by
  intro reports
  have generated := prepared_operands_on_visits a team.val offsets ctl live ports owner demand A V seed alloc deck H
    openPlace openReady packet start count stride zero wpos dim width source sortedLo sortedHi ctlLo ctlHi place fit
    pointer controls nc nr cc space placedSide geom extra production
  obtain ⟨ready,words,written⟩ := generated
  have unchanged := CellDispatch.memory_after_owned_calls call.property
  have actual : ReportAllocation a.before a.after banks l reports q := alloc.tape _ _
  have result := localPacketFinish a startup fields pub owner team demand A reports q actual mac call.val.2.1 call.val.2.2
    start count stride zero seed.framePointer.symm layout.1 headEq layout.2 (unchanged.symm ▸ initial)
    (unchanged.symm ▸ ready) (unchanged.symm ▸ words) (by rw [unchanged,←seed.framePointer]; exact written)
    vertices digits ids header position space teamFit subtWidth wpos z
  obtain ⟨receipt,post,_,_,keep,_,cost⟩ := result
  refine ⟨_,receipt,post,keep,?_⟩
  intro pubWords powers units fieldsFit useFit liveUnits verticesFit
  have bound := cost pubWords powers units fieldsFit useFit liveUnits verticesFit
  exact ⟨bound,fun _ _ words slots paid =>
    ⟨⟨_,_,receipt,post,keep,pubWords,powers,units,words,slots,paid,bound⟩⟩⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointPhysicalPost.lean
section

/-! # The all-team clock from a physical receipt on each returning owned finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Tally ScheduleClock
open TeamContraction TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields TeamContraction.ProcessorSlots
open DiagonalTallyCellReports SignedTaskArena

variable {R n w dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "pin(" a "," u ")" => (U u).pins (a u).1

variable (used : Fin (R+1) → ℕ) (l : Fin (R+1) → SignedTaskArena.Layout) (A : Fin (R+1) → StartupArena)
    (batch X P L fixed K F H d subt read : ℕ)
local_atom "cost" => uniformWindows batch (R+1) X P L K fixed F H

/-- Combine each real local finish, including those obtained from inconsistent
shared subtotals, into the uniform window. On the lead team the claimed bits
are passed to the staged reader. On all other teams the original team number
is retained and the reader's ordinary guard returns immediately. -/
theorem JointClock.ofPhysicalPost
    (before : ∀ (a : JointPrefix id U) u, let v := visits id U (a u)
      used u+traceCost pin(a,u).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤ (cost).core+(cost).before)
    (arguments : ∀ (a : JointPrefix id U) u, let input := afterRoute id U (a u)
      traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2 ≤ (cost).argumentsCalls)
    (post : ∀ (a : JointPrefix id U) u, let p := (a u).2
      ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2,
      ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac(u) q.val.2.1 q.val.2.2,
        Nonempty (PhysicalPost (d:=d) (width:=subt) u (l u) P L F H (U u).pub mac(u) q.val.2.1 q.val.2.2 z))
    (frame : ∀ u, ((U u).pub 0).val=(A u).frame)
    (placement : ∀ u,(A u).next ≤ (l u).cube.header.header)
    (number : ∀ (a : JointPrefix id U) u, let p := (a u).2
      ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2, (q.val.2.2 ((U u).pub 0).val).val=u.val)
    (rectangle : 512*((R+1)+1)*(d+1)*(w+1)+(7+read) ≤ batch)
    (lead : ∀ (a : JointPrefix id U), let p := (a (0 : Fin (R+1))).2
      ∀ q : Returns callOwnedCells (U 0).pub mac(0) p.val.2.1 p.val.2.2,
      ∀ z : Returns (finishExpansion signedOccurrences) (U 0).pub mac(0) q.val.2.1 q.val.2.2,
      PhysicalPost (d:=d) (width:=subt) (0 : Fin (R+1)) (l 0) P L F H (U 0).pub mac(0) q.val.2.1 q.val.2.2 z →
      ∀ v : Returns leadEntry (U 0).pub mac(0) z.val.2.1 z.val.2.2, traceCost v.val.1 ≤ 7+read) :
    JointClock id U used cost := by
  refine ⟨before,arguments,?_,?_⟩
  · intro a u p q z
    obtain ⟨b⟩ := post a u q z
    exact uniform_finish_of_packet b.measured b.occupied b.slots b.localUnits (by omega)
  · intro a u p q z v
    obtain ⟨b⟩ := post a u q z
    change traceCost v.val.1 ≤ batch
    by_cases same : u=0
    · subst u
      exact (lead a q z b v).trans (by omega)
    · have off : u.val≠0 := fun h => same (Fin.ext (by simpa only [Fin.val_zero] using h))
      exact (b.receipt.nonleadTicks (l u) (A u) b.location b.retained (frame u) (placement u) (number a u q)
        off z v).trans (by omega)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedJointCharge.lean
section

/-! # Full native clock on the original returned source tuples -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator TeamContraction.ProcessorSlots
open RoutingISA.SignedTaskArena ScheduleClock

/-- The measured front and constructor on one genuine native prefix, together
with the preserved reader and actual physical receipts for every returning call
and its suffix. All registers, traces and memories come from the same visit. -/
def ChargedVisit {R n w a b h K s : ℕ} (id : Cube.TableEntry a b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (used : Fin (R+1) → ℕ)
    (cost : PhaseCharges) (task : SignedTaskArena.Layout) (A : StartupArena)
    (entryWords indexBits dim subt P L F H : ℕ) (run : JointPrefix id U) (u : Fin (R+1)) : Prop :=
  let p := run u
  let v := visits id U p
  let input := afterRoute id U p
  let mac := install SparseExterior.driver n (U u).routines
  used u+traceCost ((U u).pins p.1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
      cost.core+cost.before ∧
  traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2≤cost.argumentsCalls ∧
  ReaderKept A entryWords indexBits (U u).memory ((U u).pins p.1).val.2.2 p.2.val.2.2 ∧
  ∀ call : Returns callOwnedCells (U u).pub mac p.2.val.2.1 p.2.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac call.val.2.1 call.val.2.2,
      Nonempty (PhysicalPost (teams:=R+1) (d:=dim) (width:=subt) u task P L F H
        (U u).pub mac call.val.2.1 call.val.2.2 z)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local_atom "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local_atom "U" => fun x u => (B x u).start
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local_atom "active" => PinStart.preCallSupport U id
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local_atom "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local_atom "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local_atom "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local_atom "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
local notation3 (prettyPrint := false) "measuredAt(" z ")" =>
  ∀ u : Fin (R+1), PinStart.ChargedVisit id (U (z).1) (fun u => (B (z).1 u).used) cost task A entryWords
    indexBits tallyDim subt P L₀ F H (z).2 u

set_option maxHeartbeats 1100000 in
include decoder in
/-- The issued source suffices for every supported native tuple: invert the
public routing and reporting returns, keeping the reached memory of every
team, then assemble the calibrated clock on the original tuple. No terminal
consistency is required of the issued reports. -/
theorem PreparedHistoryDecoder.clockFromIssued
    (source : ∀ f : Issued, measuredAt(routedBareTuple routed f))
    (x : {e // PositiveExterior G args pin w e ∧ active e}) :
    let nodes := B ⟨x.val,x.property.1⟩
    let starts := fun i => (nodes i).start
    let used := fun i => (nodes i).used
    ((∀ (tuple : PinStart.JointPrefix id starts) u, let v := PinStart.visits id starts (tuple u)
        used u+traceCost ((starts u).pins (tuple u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
          cost.core+cost.before) →
      (∀ (tuple : PinStart.JointPrefix id starts) u, let arg := PinStart.afterRoute id starts (tuple u)
        traceCost arg.val.1+privateDirectoryTicks (pub u) arg.val.2.2 ≤ cost.argumentsCalls) →
      (∀ (tuple : PinStart.JointPrefix id starts) u, let path := tuple u
        let lib := install SparseExterior.driver n (starts u).routines
        ReaderKept A entryWords indexBits (nodes u).memory ((nodes u).pins path.1).val.2.2 path.2.val.2.2 ∧
        ∀ call : Returns callOwnedCells (pub u) lib path.2.val.2.1 path.2.val.2.2,
          ∀ z : Returns (finishExpansion signedOccurrences) (pub u) lib call.val.2.1 call.val.2.2,
            Nonempty (PinStart.PhysicalPost (teams:=R+1) (d:=tallyDim) (width:=subt) u task P L₀ F H (pub u) lib
              call.val.2.1 call.val.2.2 z)) →
      PinStart.JointClock id starts used cost) →
    PinStart.JointClock id starts used cost := by
  intro nodes starts used close
  let original := decoder.issuedNative routed (fun z : Bare => measuredAt(z)) source
  have observations (tuple : PinStart.JointPrefix id starts) :=
    original ⟨⟨x.val,x.property.1⟩,tuple⟩
  exact close (fun tuple u => (observations tuple u).1) (fun tuple u => (observations tuple u).2.1)
    (fun tuple u => (observations tuple u).2.2)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

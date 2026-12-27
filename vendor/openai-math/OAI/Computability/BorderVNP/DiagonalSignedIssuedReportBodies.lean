-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalSignedReportFragmentHeader
import OAI.Computability.BorderVNP.DiagonalScheduledEmissionOwners
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.DiagonalSourceReportVisitWords
import OAI.Computability.BorderVNP.DiagonalSignedRetainedPacket
import OAI.Computability.BorderVNP.PackedSparseArgumentControls
import OAI.Computability.BorderVNP.DiagonalReportEmissionOwners
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.PackedLocatedEmitterOperands
import OAI.Computability.BorderVNP.PackedReportPrivateWords
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalSignedParticipantMerge.lean
section

/-! # All native supplemental parser fields at a compact signed cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena CellPacket CellPacket.Supplement CellPacket.Supplement.Batch
open DiagonalTallyAllocation DiagonalTallyCellReports TypedTaskBuilder CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry.History.Native

variable {w description team frame offsets ctl live ports : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {s : Bank w} {mac : TeamOpcode.Macros w 8}
    {source : ℕ → ℕ}
local_atom "R" => a.controlRows team frame offsets ctl live ports

/-- The public counter address vectors contribute exactly the word count installed
in the native supplemental task control row. -/
theorem count_packet_words (base gadgets digits : ℕ) :
    (fieldList vector (countFields base gadgets digits)).length=1+gadgets*(1+digits) := by
  simp [fieldList,vector,countFields,List.length_flatMap,List.map_ofFn,List.sum_ofFn,Nat.add_comm]

/-- Instantiate the complete private parser receipt on the physical source and
destination of the signed typed-task builder. All seven and four header words,
supplemental counters, emitted binding records and original body exposures
refer to the same compact ordinal of the actual report return. -/
theorem signed_participant_merge {Site : Type} (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f r.val.2.2 fit cells)
    (patch : SparsePatch (w:=w) Site (R) (readings e.output))
    (controls : (R).Room w) (image : readings m=(R).published source)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (fitBefore : a.before.limit<2^w)
    (j : Fin reports.length) (owned : j.val<(R).before (readings e.output) (R).cells) (last : ℕ) :
    let raw := readings e.output
    let c := globalCell (R).toLayout raw j.val
    let p := patch.placed c
    let o := produced (R) raw patch.placed patch.geometry patch.extra j.val
    reports[j].number=c →
    raw ((R).offsets+2*(R).cables+c)+raw ((R).tails+c)=p.external.length →
    (R).sorted+raw ((R).sorted+(R).padded+c)+1=p.descriptorBase →
    CellMemory p (patch.geometry c) last (readings r.val.2.2) →
    ctl+37≤p.descriptorBase ∧ last≤a.cube.header.header →
    ctl+37≤p.publicBase ∧ p.publicBase+((prefixParts p).flatMap Part.publicBuffer).length≤a.cube.header.header →
    ctl+37≤patch.geometry c ∧ patch.geometry c+(fieldList record p.rows++fieldList vector p.reports).length≤a.cube.header.header →
    (∀ u, Part.original u∈prefixParts p →
      Delivered (description:=description) (readings r.val.2.2) (p.slot u) p.headerWidth (p.factors u)) →
    (∀ u, Part.original u∈prefixParts p → a.cube.cellBank≤p.slot u ∧ p.slot u+description≤a.fragments.start) →
    (∀ u, p.headerWidth+(boxBody (p.factors u)).length≤description) →
    (∀ u, (boxBody (p.factors u)).length<2^p.headerWidth) →
    patch.extra c=bindingRows reports[j].bundles (reports[j].localStart ((reports.take j.val).foldl (fun z row => row.after z) q)) →
    (∃ base, p.reports=countFields base a.before.bound.gadgets a.before.bound.countWidth) →
    MergeFields o (R).tasks (R).four j.val patch.built := by
  intro raw c p o num extent marker packet desc words geometry delivery slots bodies widths bindings reportSize
  have member := (global_spec (R).toLayout raw owned).1
  have zlt : c < a.cube.cells := member
  have beforeCount : a.cube.cells≤a.before.bound.cells := place.cells
  obtain ⟨countBase,countSet⟩ := reportSize
  have order := a.sparse_order place.cells
  have placeFrame := place.beforeControl
  have placeHeader := gp.controller
  have placeBank := place.beforeBank
  have startBound : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have bankRoom := a.open_table_order.1
  have parts := signed_producer_merge_rows alloc seed r e patch controls image physical frameEq place gp owned extent
  have original : CellMemory o.placed o.geometry last (readings r.val.2.2) :=
    packet.atTask (R) raw patch.placed marker
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈⟩ := a.before.ordered
  have step : a.before.start=a.fragments.limit := rfl
  have post : a.before.tailWidths=a.fragments.limit := rfl
  have promised : c+1≤a.before.bound.cells := by omega
  have byCell := Nat.mul_le_mul_right a.before.bound.supplementStride promised
  rw [Nat.succ_mul] at byCell
  have cap := alloc.supplements reports[j] (List.getElem_mem j.isLt)
  have count : ((patch.extra c).flatMap record).length≤a.before.bound.supplementStride := by
    rw [bindings,binding_words]
    exact cap
  apply signedBuilder_mergeFields (R).toLayout patch.built alloc seed r j e patch.image
    (by change frame+112≤a.fragments.limit; omega)
    (by rw [gp.control]; omega)
    (by exact ⟨le_rfl,Nat.le_add_right ..⟩) o original parts.1 parts.2.1 parts.2.2 (ctl+37) a.cube.header.header
  · change _ ∧ (frame+90<_ ∨ _) ∧ _
    rw [gp.control]
    exact ⟨by omega,Or.inl (by omega),Or.inl (by omega)⟩
  · change ctl+37≤(R).sorted+raw ((R).sorted+(R).padded+c)+1 ∧ _
    rw [marker]
    exact desc
  · exact words
  · exact geometry
  · exact delivery
  · intro u yes
    obtain ⟨lo,hi⟩ := slots u yes
    change p.slot u+description≤a.fragments.start ∧ (frame+90<p.slot u ∨ _) ∧ _
    rw [gp.control]
    refine ⟨hi,Or.inl (by omega),Or.inl ?_⟩
    change ctl+29<p.slot u
    omega
  · exact bodies
  · exact widths
  · exact bindings
  · change a.before.supplement+a.before.bound.supplementStride*c=rl.supplement+reports[j].number*rl.supplementStride
    rw [alloc.supplement,alloc.stride,num,Nat.mul_comm]
  · change a.before.counters+2*c=rl.counters+2*reports[j].number
    rw [alloc.counters,num]
  · change 1+a.before.bound.gadgets*(1+a.before.bound.countWidth)=(fieldList vector p.reports).length
    rw [countSet,count_packet_words]
  · change a.before.counters+2*c+1<2^w
    omega
  · change last≤a.before.merged+c
    omega
  · change a.cube.header.header≤a.before.supplement+a.before.bound.supplementStride*c
    omega
  · change a.before.supplement+a.before.bound.supplementStride*c+((patch.extra c).flatMap record).length<2^w
    rw [Nat.mul_comm a.before.bound.supplementStride c]
    omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedNativePacketSeeds.lean
section

/-! # Initializing signed parser placements from actual report and sort memories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA CellSparse

/-- Bind the weighted supplemental records to the unique compact row carrying
this global cell number. A cell that the report program did not visit has no
such records. -/
noncomputable def seedExtras {l : ReportLayout} (rows : List (ReportCell l)) (q : ReportCursor) (c : ℕ) : List Record :=
  if h : ∃ i : Fin rows.length, rows[i].number=c then
    let j := Classical.choose h
    bindingRows rows[j].bundles (rows[j].localStart ((rows.take j.val).foldl (fun z row => row.after z) q))
  else []

/-- The same unique row used by the original native report gives its actual
supplemental section after arbitrary signed count and use guesses. -/
theorem ReportAllocation.seedExtras_owned {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {rows : List (ReportCell l)} {q : ReportCursor} (alloc : ReportAllocation pre post banks l rows q)
    (i : Fin rows.length) :
    seedExtras rows q rows[i].number =
      bindingRows rows[i].bundles (rows[i].localStart ((rows.take i.val).foldl (fun z row => row.after z) q)) := by
  classical
  have witness : ∃ j : Fin rows.length, rows[j].number=rows[i].number := ⟨i,rfl⟩
  rw [seedExtras,dite_eq_left witness]
  obtain ⟨embed,num⟩ := alloc.owned
  have pick : Classical.choose witness=i := by
    apply embed.injective
    apply Fin.ext
    rw [←num,←num]
    exact Classical.choose_spec witness
  exact congrArg (fun j : Fin rows.length => bindingRows rows[j].bundles
    (rows[j].localStart ((rows.take j.val).foldl (fun z row => row.after z) q))) pick

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena CellPacket CellPacket.Supplement
open CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry.History.Native
open DiagonalTallyAllocation DiagonalTallyCellReports TypedTaskBuilder

variable {w C desc team frame offsets ctl live ports : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {s : Bank w} {mac : TeamOpcode.Macros w 8}

/-- The original seven-word task declared the dense extent before its later
sparse patch. Its witness uses the actual fixed receiving-bank words, including
this execution's particular streamed report suffix. -/
def denseReportBits (l : TypedTaskBuilder.Layout) (src : ℕ → ℕ) (c : ℕ) : List Bool :=
  List.ofFn fun b : Fin (src (l.offsets+2*l.cables+c)+src (l.tails+c)) => src (src (l.banks+2*c+1)+b.val) == 1

@[simp] theorem denseReportBits_length (l : TypedTaskBuilder.Layout) (src : ℕ → ℕ) (c : ℕ) :
    (denseReportBits l src c).length=src (l.offsets+2*l.cables+c)+src (l.tails+c) := by simp [denseReportBits]

/-- Every scalar in the entire emitted public packet region, including both
inverse rank loads, remains at the same address after the report and the
actual two stable fragment passes. -/
theorem signed_geometry_on_fragment (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q desc) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f r.val.2.2 fit cells)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (pre : ℕ → ℕ) (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=pre z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (z : ℕ) (lo : ctl+37≤z) (hi : z<a.cube.header.header) :
    readings e.output z=pre z := by
  let equiv := reportReturnEquiv seed mac s
  let tape := equiv.symm r
  have returned := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=r from equiv.apply_symm_apply r,prepareWrites_image] at returned
  have bank := a.open_table_order.1
  have top := a.sparse_order place.cells
  have base := place.beforeControl
  have safe := e.original z (by rw [gp.control]; omega) (.inl (by omega))
  rw [safe,returned]
  exact ((alloc.tape _ _).prepare_geometry_word _ _ (by rw [physical]; omega) (by rw [frameEq]; omega)).trans (fromControls z lo hi)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedFragmentDescriptorOrder.lean
section

/-! # Cross-cell descriptor order on the actual fragment return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports CellPacketGeometry

variable {w description frame ctl offsets db : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- The report traversal and the stable fragment passes preserve both endpoints
of the descriptor interval of every real cell. Their disjoint order, including
empty neighboring cells, follows from the actual frozen inverse permutation. -/
theorem signed_fragment_descriptor_order (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (reported : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings reported.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f reported.val.2.2 fit cells) (place : a.SparsePlacement frame ctl)
    (geo : SparseGeometry a f offsets ctl) (base : ℕ → ℕ)
    (kept : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (fp : rl.frame=frame) (l : CellControlRows.Layout)
    (count : l.cells=a.cube.cells) (padded : l.padded=2^db) (lo : ctl+37≤l.sorted)
    (hi : l.sorted+2*l.padded≤a.cube.header.header) (markers : l.stops+(a.cube.cells+1)≤2^db)
    (ordered : DescriptorRanks (a.cube.cells+1) l.stops db l.sorted base) :
    ∀ c c' : Fin l.cells, c<c' →
      readings e.output (l.sorted+l.padded+(l.stops+c.val)) < readings e.output (l.sorted+l.padded+c'.val) := by
  have agree (i : Fin (2^db)) : readings e.output (l.sorted+(2^db+i.val))=base (l.sorted+(2^db+i.val)) := by
    apply signed_geometry_on_fragment alloc seed reported e place geo base kept physical fp
    · omega
    · have := i.isLt
      omega
  have recovered := ordered.readback markers agree
  intro c c' less
  let b : Fin (a.cube.cells+1) := ⟨c.val,by have := c.isLt; omega⟩
  let b' : Fin (a.cube.cells+1) := ⟨c'.val,by have := c'.isLt; omega⟩
  have separate := recovered.separate b b' (show b<b' from less)
  simpa only [padded,Nat.add_assoc,b,b'] using separate

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalVisitedReportArguments.lean
section

/-! # The emitted supplemental fields at an actual owned report visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA TypedTaskBuilder CellSparse
open private bundleCursor_tape from OAI.Computability.BorderVNP.DiagonalScheduledEmissionOwners

variable {l : ReportLayout} (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (q : ReportCursor)

local_atom "cs" => visitedReportRows rows raw atCell

/-- The local supplemental cursor reflects all preceding owned report writes. -/
noncomputable def visitedLocalCursor (c : ℕ) : LocalReportCursor :=
  (atCell c).localStart (previousReportCursor cs q (rows.before raw c))

/-- The actual original-bundle read follows the count writer at this local row. -/
noncomputable def visitedBundleMemory {w : ℕ} (buf : Memory w) (c : ℕ) : ℕ → ℕ :=
  let i := rows.before raw c
  ((atCell c).countFrame (previousReportCursor cs q i)).image .count (previousReportMemory cs q (readings buf) i)

/-- Genuine numbered rows of the owner scan cannot repeat, and the readback
of their global number recovers the exact prefix index. -/
theorem visitedReportRows_rank (numbers : ∀ c, (atCell c).number=c) (j : Fin (cs).length) :
    rows.before raw ((cs).get j).number=j.val := by
  have range : j.val<rows.before raw rows.cells := by
    simpa only [visitedReportRows,List.length_ofFn] using j.isLt
  let i : Fin (rows.before raw rows.cells) := ⟨j.val,range⟩
  have keep : (cs).get j=atCell (globalCell rows.toLayout raw i.val) := by
    change (List.ofFn _).get j=_
    exact List.get_ofFn _ j
  rw [keep,numbers]
  exact (global_spec rows.toLayout raw range).2.2

/-- The canonical supplemental array emitted by the signed task patch contains
the records of this same local selected report and its true preceding cursor. -/
theorem visited_seedExtras (numbers : ∀ c, (atCell c).number=c)
    (c : ℕ) (bound : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    seedExtras cs q c = bindingRows (atCell c).bundles (visitedLocalCursor rows raw atCell q c) := by
  classical
  obtain ⟨i,rank,selected⟩ := visitedReportRows_owned rows raw atCell c bound owned
  have hit : ∃ j : Fin (cs).length, (cs)[j].number=c :=
    ⟨i, (congrArg ReportCell.number selected).trans (numbers c)⟩
  let j := Classical.choose hit
  have name : ((cs).get j).number=c := Classical.choose_spec hit
  have before := visitedReportRows_rank rows raw atCell numbers j
  rw [name] at before
  have same : j=i := Fin.ext (before.symm.trans rank.symm)
  rw [seedExtras,dite_eq_left hit]
  change bindingRows ((cs).get j).bundles (((cs).get j).localStart (previousReportCursor cs q j.val))=_
  rw [same,selected,rank]
  rfl

/-- Overwriting count and use bits keeps every preceding native cursor. The
offset of each row may be taken from the actual local chronological stream. -/
theorem previousReportCursor_sampled (tape : ℕ → Bool) (position : ℕ → ℕ) (i : ℕ) :
    previousReportCursor (visitedReportRows rows raw (fun c => (atCell c).withTape tape (position c))) q i =
      previousReportCursor cs q i := by
  have fold (ids : List ℕ) (initial : ReportCursor) :
      (ids.map (fun c => (atCell c).withTape tape (position c))).foldl (fun a r => r.after a) initial =
        (ids.map atCell).foldl (fun a r => r.after a) initial := by
    induction ids generalizing initial with
    | nil => rfl
    | cons c ids ih =>
      have after : ((atCell c).withTape tape (position c)).after initial=(atCell c).after initial := bundleCursor_tape ..
      simp only [List.map_cons,List.foldl_cons,after,ih]
  simp only [previousReportCursor,visitedReportRows_scan,←List.map_take]
  exact fold _ _

/-- The selected task patch can use the author's original unfilled report rows.
Each proposed native assignment gives the same exact typed record stream and
local supplemental addresses on its owned cells. -/
theorem visited_seedExtras_sampled (numbers : ∀ c, (atCell c).number=c)
    (tape : ℕ → Bool) (position : ℕ → ℕ) (c : ℕ) (bound : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    let sampled := fun k => (atCell k).withTape tape (position k)
    seedExtras cs q c = bindingRows (sampled c).bundles (visitedLocalCursor rows raw sampled q c) := by
  intro sampled
  rw [visited_seedExtras rows raw atCell q numbers c bound owned]
  unfold visitedLocalCursor
  rw [previousReportCursor_sampled rows raw atCell q tape position]
  exact (bindingRows_tapeBundles ..).symm

/-- Replacing only the report digits transfers the real native scanner input to
the original ownership order of this compact call. -/
theorem PreparedReportInput.visitedSource {w description : ℕ} {pub : Arg → Word w} {buf : Memory w}
    (source : ℕ → ReportCell l)
    (seed : PreparedReportInput pub buf
      (((List.range rows.cells).filter (fun c => decide (rows.owner raw c=rows.team))).map source) q description)
    (tape : ℕ → Bool) (position : ℕ → ℕ) :
    PreparedReportInput pub buf
      (visitedReportRows rows raw (fun c => (source c).withTape tape (position c))) q description := by
  apply seed.of_same
  rw [visitedReportRows_scan]
  exact (eraseReportBits_localTapes _ source (fun _ => tape) position).symm

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalIssuedExtras.lean
section

/-! # The issued supplemental array is unchanged by the native report assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports DiagonalTallyAllocation
open scoped Classical

/-- A physical source and its selected report assignment have the same
supplemental bindings at every global address, including unowned cells.
Each owned key uses the unique compact index given by the true allocation. -/
theorem SameReportCells.seedExtras_eq {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (allocated : ReportAllocation pre post banks l cs q) :
    seedExtras cs q=seedExtras ds q := by
  classical
  have saved := same.source_allocation allocated
  obtain ⟨layout,clear⟩ := same
  subst k
  let proposed : ReportAssignments cs := ⟨ds,clear.symm⟩
  let ix (i : Fin cs.length) : Fin ds.length := Fin.cast proposed.length.symm i
  have num (i : Fin cs.length) : ds[ix i].number=cs[i].number := by
    have raw := congrArg ReportCell.number (proposed.row_eq i)
    exact raw
  funext c
  by_cases h : ∃ i : Fin cs.length, cs[i].number=c
  · obtain ⟨i,hi⟩ := h
    rw [←hi,allocated.seedExtras_owned i,←num i,saved.seedExtras_owned (ix i)]
    change _ = bindingRows ds[ix i].bundles (ds[ix i].localStart ((proposed.val.take i.val).foldl (fun cur r => r.after cur) q))
    rw [proposed.take_cursor i.val q]
    exact (assigned_bindingRows proposed i _).symm
  · have missing : ¬∃ j : Fin ds.length, ds[j].number=c := by
      rintro ⟨j,hit⟩
      let i := Fin.cast proposed.length j
      exact h ⟨i,(num i).symm.trans hit⟩
    simp only [seedExtras,dite_eq_right h,dite_eq_right missing]

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPrefixSparseReportClock.lean
section

/-! # The sparse argument and funded report source on the very same native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local_atom "pub" => (U agent).pub
local_atom "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local_atom "visit" => PinStart.visits id U p
local_atom "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments
local_atom "bank" => (stages).2.1.val.2.1
local_atom "buf" => (visit).controls.val.2.2

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    (dir : Packing.Directory.Layout)

set_option quotPrecheck false
local_atom "R" => a.controlRows agent.val frame offsets ctl live ports
local_atom "raw" => readings e.output
local_atom "num" => (R).before raw (R).cells
local_atom "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local_atom "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local_atom "field" => SparseEmission.globalCells (team:=agent.val) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local_atom "os" => fun i => field (idx i)
local_atom "sl" => batchLayout a frame ctl num
local_atom "task" => fun i => ((os) i).typed sl (src i).typed
local_atom "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

variable {E I P A : Type} [Fintype P] {wp wd copies H B : ℕ}
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
    {J : ℕ} (L : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    {q : ReportCursor} (tape : ℕ → Bool) (position : ℕ → ℕ)
local_atom "owner" => scheduledCellOwner a.cube D label assigned
local_atom "baseRow" => sourceCell L home payload eb supply privateWidth digits
local_atom "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
variable (seed : PreparedReportInput (U agent).pub (PinStart.visits id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val frame offsets ctl live ports).owner (readings e.output))
      eb supply privateWidth digits) q dir.description)
local_atom "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local_atom "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local_atom "sampledReports" => ((List.range a.cube.cells).filter (fun c => decide ((R).owner raw c=agent.val))).map (atReported)

variable (fp : ((U agent).pub 0).val=frame) (facts : ReachedReportCells (n:=n) e patch row dir.description)
    (address : patch.built=((argumentVisitsEquiv (U agent).pub (CompactMachine.install SparseExterior.driver n (U agent).routines)
      (PinStart.visits id U p).reports.val.2.1 (PinStart.visits id U p).reports.val.2.2).symm
      (PinStart.visits id U p).arguments).2.1.val.2.2)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin a.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port f.host (readings orig))
    (pp lp : ℕ → ℕ × ℕ)
    (physicalRows : (List.range f.count).map (f.row (readings orig))=dir.directory pp lp)
    (located : RowLocations (dir.directory pp lp) (Fin.val : Fin a.cube.cells → ℕ) recv incoming)
    (boxRows : dir.OriginalBoxRows pp (fun c : Fin a.cube.cells => patch.placed c.val))
    (bundleEntry : Fin J ↪ Fin dir.entries) (sentTo : ∀ j, (pp (bundleEntry j).val).1=(home j).val)
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ a.cube.header.blocks*(a.cube.h*a.cube.b))
    (template : LiveWords.Template E I (Fin dir.entries) ns (a.cube.cells+1))
    (site : Fin ns → Fin (a.cube.cells+1)) (arg : E → ℕ) (emit : Fin ns → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => patch.placed c.val) (template.directory site arg emit))
    (pubRoom : (a.cube.cells+1)+template.atoms.length+(a.cube.cells+1) ≤ 2^wp)
    (descRoom : (a.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(a.cube.cells+1) ≤ 2^wd)
    (counts : ∀ c : Fin a.cube.cells, (patch.placed c.val).reports.length=L.gadgets)
    (fieldDigits : ∀ c : Fin a.cube.cells, ∀ g ∈ (patch.placed c.val).reports, g.length=L.countWidth)
    (body : ∀ c < (a.controlRows agent.val frame offsets ctl live ports).cells,
      (a.controlRows agent.val frame offsets ctl live ports).owner (readings e.output) c=
        (a.controlRows agent.val frame offsets ctl live ports).team → ∀ j,
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length ≤ dir.description)
    (owners : ∀ c : Fin a.cube.cells, (a.controlRows agent.val frame offsets ctl live ports).owner (readings e.output) c.val=
      scheduledCellOwner a.cube D label assigned c)
    {banks : CellBanks.Layout}
    (reportOutput : orig=(PinStart.visits id U p).reports.val.2.2)
    (tailTable : a.before.tailWidths=L.tailWidths)
    (alloc : ReportAllocation a.before a.after banks L
      (sourceCells L home payload agent.val ((a.controlRows agent.val frame offsets ctl live ports).owner (readings e.output)) eb supply privateWidth digits) q)
    (emitExtras : patch.extra=seedExtras (visitedReportRows (a.controlRows agent.val frame offsets ctl live ports)
      (readings e.output) (sourceCell L home payload eb supply privateWidth digits)) q)
    (marked : ((c : {c : Fin a.cube.cells // scheduledCellOwner a.cube D label assigned c=agent.val}) ×
      UsePositions (((sourceCell L home payload eb supply privateWidth digits c.val.val).withTape tape
        (position c.val.val)).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B)

local notation3 (prettyPrint := false) "paidReports" native =>
  ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming assigned agent.val dir.description
    wp wd copies H B (PinStart.SparseSource.source native) f (readings orig) R raw,
    S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports sampledReports ∧
    PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description

include seed fp facts address cables physicalRows located boxRows sentTo literal descriptionFits pairBound shape pubRoom
  descRoom counts fieldDigits body owners reportOutput tailTable alloc emitExtras marked

set_option maxHeartbeats 2200000 in
/-- Recover the sparse and report charges from a previously saved native
submission on the same pre-call prefix. This preserves the particular chosen
argument, including other physical readbacks retained by the caller. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.ScheduleClock.SparseReportSources.reachedFromRoster (native : PinStart.SparseSource id U p)
    (roster : ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source)
    (owned : native.source.owned=os) (tasks : native.source.tasks=task) : paidReports native := by
  have finalImage : readings (stages).2.1.val.2.2=(R).toLayout.published raw := address ▸ patch.image
  have submitted : native.source.tasks=fun j =>
      (SparseExterior.supplementalRow R raw native.source.layout field patch.placed patch.geometry patch.extra j).typed := by
    rw [roster.layout]
    exact tasks
  have orderedRows : sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits =
      visitedReportRows R raw baseRow := (visitedReportRows_scan R raw baseRow).symm
  have rowTail (j : Fin num) : (row j).tail.length=(baseRow (row j).number.val).tailWidth := by
    have selected := global_spec (R).toLayout raw j.isLt
    have owned : (R).owner raw (row j).number.val=(R).team := (facts.ownerOrder j) ▸ selected.2.1
    have width := returned_owned_width R raw baseRow (fun _ => rfl) orderedRows alloc seed
      (visit).reports (row j).number.val (row j).number.isLt owned
    have stored := (row j).tailLength
    have memory := congrArg (fun m : Memory w => readings m (a.before.tailWidths+(row j).number.val)) reportOutput
    have address := congrArg (fun base => readings (visit).reports.val.2.2 (base+(row j).number.val)) tailTable
    exact stored.symm.trans (memory.trans (address.trans width))
  let cursor (c : Fin a.cube.cells) := visitedLocalCursor R raw (atReported) q c.val
  let base (c : Fin a.cube.cells) := L.bundleTable+6*((sample) c).first
  let source (c : Fin a.cube.cells) := visitedBundleMemory R raw (atReported) q buf c.val
  have scanned := PreparedReportInput.visitedSource R raw q baseRow seed tape position
  have bind (c : Fin a.cube.cells) (owned : owner c=agent.val) :
      patch.extra c.val=bindingRows ((sample) c).bundles (cursor c) := by
    rw [emitExtras]
    exact visited_seedExtras_sampled R raw baseRow q (fun _ => rfl) tape position c.val c.isLt ((owners c).trans owned)
  have bundles (c : Fin a.cube.cells) (owned : owner c=agent.val) :
      bundleInputs w L dir.description ((sample) c).bundles (cursor c) (base c) (source c) :=
    PreparedReportInput.ownedBundleAt R raw (atReported) scanned c.val c.isLt ((owners c).trans owned)
  exact SparseReportSources.localLaunch e agent row facts.ownerOrder pub (stages).2.1.val.2.2 dir
    patch.placed patch.geometry patch.extra D label recv incoming assigned L home payload eb supply privateWidth digits
    tape position native.source roster fp finalImage owned submitted N host edge port ord cables pp lp physicalRows located
    boxRows bundleEntry sentTo literal descriptionFits pairBound template site arg emit shape pubRoom descRoom cursor base
    source rowTail counts fieldDigits body owners bind bundles marked seed

set_option maxHeartbeats 2200000 in
/-- One physical pre-call computation supplies its original native packet, its
owner roster, the proposed report rows, their funded scanner input and the
generated calls on the returned prefix memory. -/
theorem SparseEmission.launched_report_clock_on_prefix {u v k : ℕ}
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (taskFields : (R).toLayout.Fields raw)
    (last : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac bank patch.built)
    (returned : last.val.2=(visit).arguments.val.2) :
    (∃ native : PinStart.SparseSource id U p,
      native.logicalAt=logical ∧
      native.bytesAt=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) ∧
      ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source ∧
      native.source.count=num ∧ native.source.owned=os ∧ native.source.tasks=task ∧
      (∀ i : Fin num, native.source.owned i.val=(row i).owned (fit:=fit) (cells:=cells)) ∧
      paidReports native) ∧
    ∃ out : GeneratedCells SparseExterior.driver n pub p.2.val.2.2, out.cell=logical ∧
      out.payload=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) := by
  obtain ⟨⟨native,logicalCells,bytes,roster,len,owned,tasks,rowAt⟩,calls⟩ :=
    SparseEmission.launched_on_prefix id U p e patch row place geo limit fp word controls taskFields facts.ownerOrder facts.rank facts.publicEnd
      facts.geometry dir.description facts.originals facts.sup facts.stored facts.sizes facts.paid address last returned
  refine ⟨⟨native,logicalCells,bytes,roster,len,owned,tasks,rowAt,?_⟩,calls⟩
  exact SparseReportSources.reachedFromRoster id U p e dir patch row D label recv incoming assigned L home payload eb supply
    privateWidth digits tape position seed fp facts address N host edge port ord cables pp lp physicalRows located boxRows bundleEntry sentTo
    literal descriptionFits pairBound template site arg emit shape pubRoom descRoom counts fieldDigits body owners reportOutput
    tailTable alloc emitExtras marked native roster owned tasks

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPinnedSparseReportSource.lean
section

/-! # A saved physical argument source on the particular attained public owner schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)

local_atom "pub" => (U agent).pub
local_atom "frame" => ((U agent).pub 0).val
local_atom "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local_atom "v" => PinStart.visits id U p
local_atom "orig" => (v).reports.val.2.2
local_atom "buf" => (v).controls.val.2.2
local_atom "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local_atom "f" => FragmentRows.Layout.fromFrame frame (readings orig)

variable {fit : (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).Fits w
      (readings (PinStart.visits id U p).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
      (PinStart.visits id U p).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local_atom "R" => a.controlRows agent.val frame offsets ctl live ports
local_atom "raw" => readings e.output
local_atom "num" => (R).before raw (R).cells
local_atom "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
        (PinStart.visits id U p).reports.val.2.2 data i.val)
local_atom "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local_atom "field" => SparseEmission.globalCells (team:=agent.val) («frame»:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local_atom "os" => fun i => field (idx i)
local_atom "sl" => batchLayout a frame ctl num
local_atom "task" => fun i => ((os) i).typed sl (src i).typed
local_atom "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

variable {E I P A : Type} [Fintype P] [Fintype A] {wp wd copies H B : ℕ}
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
    {J : ℕ} (L : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    {q : ReportCursor}
local_atom "baseRow" => sourceCell L home payload eb supply privateWidth digits
local_atom "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
variable (seed : PreparedReportInput ((U agent).pub) (PinStart.visits id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).owner
      (readings e.output)) eb supply privateWidth digits) q dir.description)
local_atom "tape" => seed.returnedTape (v).reports
local_atom "position" => returnedTapePosition R raw baseReports
local_atom "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local_atom "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local_atom "actualReports" => ((assignedReportReturnEquiv seed mac (v).controls.val.2.1).symm (v).reports).val
local_atom "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5200 in
/-- Bind the native sparse input to the owner array selected by this actual
public weight run. The pre-scan records and original marks use only the genuine
physical grouping. The report and argument share a source with the caller's
previously recovered private-cell roster. -/
theorem SparseEmission.sourcesOnScheduledPrefix
    (native : PinStart.SparseSource id U p)
    (roster : ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source)
    (owned : native.source.owned=os) (tasks : native.source.tasks=task)
    (facts : ReachedReportCells (n:=n) e patch row dir.description) (address : patch.built=(stages).2.1.val.2.2)
    {profile : ℕ → ℕ} {group : Fin a.cube.header.d → Fin (teams+1)}
    {family : TeamRows.Returns (Fin (teams+1)) a.cube w} {rowBits : Symbols a.cube.header.d → List Bool}
    {assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) physOwner}
    (observed : ObservedOwned a.cube D group family physOwner rowBits assignment)
    (schedule : GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube frame D.1.val) (LocalRow.teamLayout a.cube teams) profile assigned)
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube frame D.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h D label recv incoming)
    {headerBits : ℕ} (header : Fin J → Packing.BottomReports.BundleHeader)
    (room : a.OpenRoom frame offsets ctl live ports J (2^headerBits) w)
    (place : OpenSuffix.Placement (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
      a.cube a.before frame (readings (v).owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
      frame (readings (v).owned.val.2.2) w)
    (ptr : readings orig (frame+92)=ctl)
    (ownerWord : ∀ c : Fin a.cube.cells, readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      ((physOwner) assignment.1 (label c (chosen a.cube.b a.cube.s assignment.1))).val)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin a.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port (f).host (readings orig))
    (pp lp : ℕ → ℕ × ℕ)
    (physicalRows : (List.range (f).count).map ((f).row (readings orig))=dir.directory pp lp)
    (located : RowLocations (dir.directory pp lp) (Fin.val : Fin a.cube.cells → ℕ) recv incoming)
    (boxRows : dir.OriginalBoxRows pp (fun c : Fin a.cube.cells => patch.placed c.val))
    (bundleEntry : Fin J ↪ Fin dir.entries) (sentTo : ∀ j, (pp (bundleEntry j).val).1=(home j).val)
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ a.cube.header.blocks*(a.cube.h*a.cube.b))
    (template : LiveWords.Template E I (Fin dir.entries) ns (a.cube.cells+1))
    (site : Fin ns → Fin (a.cube.cells+1)) (arg : E → ℕ) (emit : Fin ns → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => patch.placed c.val) (template.directory site arg emit))
    (pubRoom : (a.cube.cells+1)+template.atoms.length+(a.cube.cells+1) ≤ 2^wp)
    (descRoom : (a.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(a.cube.cells+1) ≤ 2^wd)
    (counts : ∀ c : Fin a.cube.cells, (patch.placed c.val).reports.length=L.gadgets)
    (fieldDigits : ∀ c : Fin a.cube.cells, ∀ g ∈ (patch.placed c.val).reports, g.length=L.countWidth)
    (body : ∀ c < (R).cells, (R).owner raw c=(R).team → ∀ j,
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length ≤ dir.description)
    (tailTable : a.before.tailWidths=L.tailWidths)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl D.1) L baseReports q)
    (emitExtras : patch.extra=seedExtras (visitedReportRows R raw baseRow) q)
    (sourceMarks : ((c : {c : Fin a.cube.cells // (group (label c D.1)).val=agent.val}) × UsePositions (((sample) c.val).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B) :
    ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming assigned agent.val dir.description
      wp wd copies H B native.source f (readings orig) R raw,
      ProducedRoster a R raw S.places S.geometry S.extra native.source ∧
      PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description ∧
      S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports actualReports := by
  have axis : chosen a.cube.b a.cube.s assignment.1=D.1 := congrArg Prod.fst observed.observed.1
  have source (c : Fin a.cube.cells) : readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(group (label c D.1)).val := by
    rw [ownerWord c,axis,observed.allocation]
  have real := (v).scheduledOwners_at_emission a home header label recv incoming observed schedule image
    room place ready seed alloc e ptr source
  have legal : passesLengths a.cube.b a.cube.s assignment.1 D := (passesLengths_iff ..).mpr observed.observed.1.symm
  have scheduleOwner : scheduledCellOwner a.cube D label assigned=(fun c => (group (label c D.1)).val) := by
    funext c
    exact (greedyOwner_stored schedule assignment.1 legal label recv incoming image (label c D.1)).trans
      (congrArg (fun h => (h (label c D.1)).val) observed.allocation)
  have marks : ((c : {c : Fin a.cube.cells // scheduledCellOwner a.cube D label assigned c=agent.val}) × UsePositions (((sample) c.val).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B := scheduleOwner ▸ sourceMarks
  obtain ⟨S,scanned,prepared⟩ := SparseReportSources.reachedFromRoster id U p e dir patch row D label recv incoming assigned
    L home payload eb supply privateWidth digits tape position seed rfl facts address N host edge port ord cables pp lp physicalRows
    located boxRows bundleEntry sentTo literal descriptionFits pairBound template site arg emit shape pubRoom descRoom counts fieldDigits
    body real rfl tailTable alloc emitExtras marks native roster owned tasks
  exact ⟨S,SparseReportSources.LocalReadback.returnedRoster S patch.placed patch.geometry patch.extra field baseRow seed (v).reports
    (visitedReportRows_scan R raw baseRow).symm roster prepared scanned⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedArgumentWindow.lean
section

/-! # The clock and the private report roster on the same attained schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)

local_atom "pub" => (U agent).pub
local_atom "frame" => ((U agent).pub 0).val
local_atom "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local_atom "v" => PinStart.visits id U p
local_atom "orig" => (v).reports.val.2.2
local_atom "buf" => (v).controls.val.2.2
local_atom "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local_atom "f" => FragmentRows.Layout.fromFrame frame (readings orig)

variable {fit : (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).Fits w
      (readings (PinStart.visits id U p).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
      (PinStart.visits id U p).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local_atom "R" => a.controlRows agent.val frame offsets ctl live ports
local_atom "raw" => readings e.output
local_atom "num" => (R).before raw (R).cells
local_atom "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
        (PinStart.visits id U p).reports.val.2.2 data i.val)
local_atom "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local_atom "field" => SparseEmission.globalCells (team:=agent.val) («frame»:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local_atom "os" => fun i => field (idx i)
local_atom "sl" => batchLayout a frame ctl num
local_atom "task" => fun i => ((os) i).typed sl (src i).typed
local_atom "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

variable {E I P A : Type} [Fintype P] [Fintype A] {wp wd copies H B : ℕ}
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
    {J : ℕ} (L : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    {q : ReportCursor}
local_atom "baseRow" => sourceCell L home payload eb supply privateWidth digits
local_atom "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
variable (seed : PreparedReportInput ((U agent).pub) (PinStart.visits id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).owner
      (readings e.output)) eb supply privateWidth digits) q dir.description)
local_atom "tape" => seed.returnedTape (v).reports
local_atom "position" => returnedTapePosition R raw baseReports
local_atom "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local_atom "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local_atom "actualReports" => ((assignedReportReturnEquiv seed mac (v).controls.val.2.1).symm (v).reports).val
local_atom "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5500 in
/-- Physical data saved when the signed arguments were produced on this very
prefix. Its packet, source rows and original marks are independent of the RAM
word array subsequently used to charge their public ownership schedule. -/
structure SparseEmission.IssuedReportData where
  /-- The sparse input retained from this actual argument prefix. -/
  native : PinStart.SparseSource id U p
  /-- The source compiler's original placed cells on this very input. -/
  roster : ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source
  /-- Exact compressed inputs of the compact producer. -/
  owned : native.source.owned=os
  /-- Exact tasks submitted to the native dispatcher. -/
  tasks : native.source.tasks=task
  /-- Order, range, layout and private bounds of the emitted cell packets. -/
  facts : ReachedReportCells (n:=n) e patch row dir.description
  /-- The patched word image at the true typed-arguments cut. -/
  address : patch.built=(stages).2.1.val.2.2
  /-- Original observed processor of each frozen group. -/
  group : Fin a.cube.header.d → Fin (teams+1)
  /-- Native family of all owned-group program returns. -/
  family : TeamRows.Returns (Fin (teams+1)) a.cube w
  /-- The symbols shared by the physical processor histories. -/
  rowBits : Symbols a.cube.header.d → List Bool
  /-- The actual selected route and its source-side observations. -/
  assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) physOwner
  /-- That route has the observed declaration, group owners and tape lengths. -/
  observed : ObservedOwned a.cube D group family physOwner rowBits assignment
  /-- Bit width of the report's physically opened source header. -/
  headerBits : ℕ
  /-- The header of each original bundled source. -/
  header : Fin J → Packing.BottomReports.BundleHeader
  /-- The opened controls and report array fit the selected native arena. -/
  room : a.OpenRoom frame offsets ctl live ports J (2^headerBits) w
  /-- Authentic control placement before the returned reports. -/
  place : OpenSuffix.Placement (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
    a.cube a.before frame (readings (v).owned.val.2.2)
  /-- Physical opened input at the owned program return. -/
  ready : OpenSuffix.Ready (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
    frame (readings (v).owned.val.2.2) w
  /-- Published control pointer read by the sparse emitter. -/
  pointer : readings orig (frame+92)=ctl
  /-- Owner numbers read from the pinned host, before the sparse compiler runs. -/
  ownerWord : ∀ c : Fin a.cube.cells, readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
    ((physOwner) assignment.1 (label c (chosen a.cube.b a.cube.s assignment.1))).val
  /-- Dimension of the actual sewn network. -/
  dim : ℕ
  /-- Number of static public geometry slots. -/
  sites : ℕ
  /-- Range of the supplied edge numbering. -/
  edges : ℕ
  /-- Range of the supplied port numbering. -/
  portCount : ℕ
  /-- Number of crossing cables in the allocated order. -/
  crossings : ℕ
  /-- Native bit width at each port. -/
  bits : P → ℕ
  /-- The network underlying the transmitted rows. -/
  network : Network dim P bits
  /-- Cell containing each site. -/
  host : network.Site → Fin a.cube.cells
  /-- The physical index of each edge. -/
  edge : network.Edge ↪ Fin edges
  /-- The physical index of each port. -/
  port : P ↪ Fin portCount
  /-- Stable enumeration of crossing cables. -/
  order : network.CrossingEdge host ≃ Fin crossings
  /-- The native cable rows represent the same numbered network. -/
  cables : CableRows network host edge port (f).host (readings orig)
  /-- Original private-entry placement read by the native directory. -/
  privatePlacement : ℕ → ℕ × ℕ
  /-- Live-entry placement read by the same directory. -/
  livePlacement : ℕ → ℕ × ℕ
  /-- The serialized physical raw rows of the fragment emitter. -/
  physicalRows : (List.range (f).count).map ((f).row (readings orig))=dir.directory privatePlacement livePlacement
  /-- Every transmitted bit has its real target and width in the directory. -/
  locations : RowLocations (dir.directory privatePlacement livePlacement) (Fin.val : Fin a.cube.cells → ℕ) recv incoming
  /-- Distinct hidden boxes occupy distinct original input entries. -/
  boxRows : dir.OriginalBoxRows privatePlacement (fun c : Fin a.cube.cells => patch.placed c.val)
  /-- The original source ordinal of each reported bundle. -/
  bundleEntry : Fin J ↪ Fin dir.entries
  /-- A source bundle is delivered to the cell housing its actual site. -/
  sentTo : ∀ j, (privatePlacement (bundleEntry j).val).1=(home j).val
  /-- Positive literal capacity in the transmitted private input. -/
  literal : 0<dir.literal/2
  /-- Original descriptions fit their literal slot. -/
  descriptionFits : dir.description≤dir.literal/2
  /-- Crossing bits fit each selected block of the true host group pair. -/
  pairBound : ∀ pair, load (cablePair order (crossSrc network host) (crossDst network host) label)
    (crossWidth network host ∘ order.symm) pair≤a.cube.header.blocks*(a.cube.h*a.cube.b)
  /-- The real public template, including its physically allocated spare row. -/
  template : LiveWords.Template E I (Fin dir.entries) sites (a.cube.cells+1)
  /-- Cell location of each native public template slot. -/
  site : Fin sites → Fin (a.cube.cells+1)
  /-- Actual values of ordinary geometry parameters. -/
  arg : E → ℕ
  /-- Values of the emitted static operands. -/
  emit : Fin sites → I → ℕ
  /-- Source packets agree with the complete published template. -/
  shape : TypedBatch.SourceFootprint (fun c => patch.placed c.val) (template.directory site arg emit)
  /-- Both sentinels and the full public word sort fit this depth. -/
  publicRoom : (a.cube.cells+1)+template.atoms.length+(a.cube.cells+1)≤2^wp
  /-- Both sentinels and all geometry descriptors fit their sort depth. -/
  descriptorRoom : (a.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(a.cube.cells+1)≤2^wd
  /-- Every cell has the declared gadget count vector. -/
  counts : ∀ c : Fin a.cube.cells, (patch.placed c.val).reports.length=L.gadgets
  /-- Its published count fields have the native width. -/
  digitsFit : ∀ c : Fin a.cube.cells, ∀ g ∈ (patch.placed c.val).reports, g.length=L.countWidth
  /-- Original box descriptions fit the submitted source rows. -/
  body : ∀ c < (R).cells, (R).owner raw c=(R).team → ∀ j,
    (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤dir.description
  /-- Sparse and report programs address the same tail-width table. -/
  tailTable : a.before.tailWidths=L.tailWidths
  /-- Native pre-scan allocation on the physical original rows. -/
  allocation : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl D.1) L baseReports q
  /-- Exact supplemental records emitted from these original report sources. -/
  extras : patch.extra=seedExtras (visitedReportRows R raw baseRow) q
  /-- Each use on an original selected cell belongs to its unique marked power slot. -/
  marks : ((c : {c : Fin a.cube.cells // (group (label c D.1)).val=agent.val}) × UsePositions
    (((baseRow c.val.val).withTape (seed.returnedTape (PinStart.visits id U p).reports) (position c.val.val)).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B

variable {X budget : ℕ}
    (issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd) (copies:=copies) (H:=H) (B:=B)
      a id U p e dir patch row D label recv incoming L home payload eb supply privateWidth digits seed)
    (published : PinStart.PublishedArgumentWindow a id U p D label recv incoming X dir.description wp wd copies H B
      (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
      (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output) budget)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5200 in
/-- The funded receipt on the fixed published grouping, fixed public owner RAM,
and fixed saved sparse source. Their other readbacks remain available directly. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.PinStart.issued_argument_at_publication :
    ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming published.assigned agent.val dir.description
        wp wd copies H B issued.native.source f (readings orig) R raw,
      ProducedRoster a R raw S.places S.geometry S.extra issued.native.source ∧
      PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description ∧
      S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports actualReports ∧
      traceCost (PinStart.afterRoute id U p).val.1+
        privateDirectoryTicks pub (PinStart.afterRoute id U p).val.2.2≤budget := by
  obtain ⟨S,roster,prepared,source⟩ := SparseEmission.sourcesOnScheduledPrefix a id U p e dir patch row D label recv incoming
    published.assigned L home payload eb supply privateWidth digits seed issued.native issued.roster issued.owned issued.tasks
    issued.facts issued.address issued.observed published.scheduled published.image issued.header issued.room issued.place
    issued.ready issued.pointer issued.ownerWord issued.network issued.host issued.edge issued.port issued.order issued.cables
    issued.privatePlacement issued.livePlacement issued.physicalRows issued.locations issued.boxRows issued.bundleEntry
    issued.sentTo issued.literal issued.descriptionFits issued.pairBound issued.template issued.site issued.arg issued.emit
    issued.shape issued.publicRoom issued.descriptorRoom issued.counts issued.digitsFit issued.body issued.tailTable
    issued.allocation issued.extras issued.marks
  exact ⟨S,roster,prepared,source,published.charge (Fin dir.entries) E I P issued.native S roster q prepared⟩

include issued published in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5200 in
/-- The schedule, sparse packet, report assignment and argument cost belong to
one reached branch of the pinned native computation. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.PinStart.issued_argument_on_pinned_prefix :
    ∃ prof assigned : ℕ → ℕ, ∃ native : PinStart.SparseSource id U p,
      ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming assigned agent.val dir.description
        wp wd copies H B native.source f (readings orig) R raw,
        GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube frame D.1.val) (LocalRow.teamLayout a.cube teams) prof assigned ∧
        GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube frame D.1.val) prof a.cube.header.blocks
          a.cube.b a.cube.K a.cube.h D label recv incoming ∧
        (TeamBudget.Layout.mk (teams+1) X a.cube.teamTotals).Passes assigned ∧
        ProducedRoster a R raw S.places S.geometry S.extra native.source ∧
        PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description ∧
        S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports actualReports ∧
        traceCost (PinStart.afterRoute id U p).val.1+
          privateDirectoryTicks pub (PinStart.afterRoute id U p).val.2.2≤budget := by
  obtain ⟨S,roster,prepared,source,cost⟩ := PinStart.issued_argument_at_publication a id U p e dir patch row D label recv
    incoming L home payload eb supply privateWidth digits seed issued published
  exact ⟨published.profile,published.assigned,issued.native,S,published.scheduled,published.image,published.pass,roster,
    prepared,source,cost⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSeedExtrasSparseSeen.lean
section

/-! # The sparse argument with the actual selected report's supplemental rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Packing Packing.Inherited Packing.BottomReports Packing.CellAddresses
open RoutingISA RoutingISA.CompactMachine CellMacro.Generator CellSparse DiagonalTallyCellReports DiagonalTallyAllocation

variable {T C D ns ne np : ℕ} {P J Origin : Type} [Fintype P] {bits : P → ℕ} {layouts : Fin T → ReportLayout}
    (R : ReceivedRows layouts C) (N : Network D P bits) (cell : N.Site → Fin C)
    (sites : N.Site ↪ Fin ns) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (owners : Fin ns → ℕ) (state : Site.Programs N) (bundle : J → Bundle) (body : J → List Factor)
    (bank : J → ℕ → Bool) (origins : Fin C → List J)
    (u : Fin T) (i : Fin (R.cells u).length)
local_atom "num" => R.order ⟨u,i⟩
local_atom "cellKey" => fun v => (cell v).val
local_atom "program" => fun v => (state v).program
local_atom "base" => FinalCell.countBase N cellKey program (num).val
local_atom "counts" => (layouts u).gadgets*(layouts u).countWidth

/-- At the sparse task's true global cell number, append the actual source's
binding rows to the genuine sorted original directory. Every private-use ties
to the appropriate lane after the supplied inputs and count digits. -/
theorem sparse_seen {a : SignedTaskArena.Layout} {banks : CellBanks.Layout} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after banks (layouts u) (R.cells u) q)
    (template : ((R.cells u).get i).bundles=(origins num).map fun j =>
      physicalBundle (bundle j).header (body j) (bundle j).factors (bank j))
    (stride : ∀ j∈origins num, (bundle j).header.stride=bottomStride (bundle j).header.orig (bundle j).header.cap)
    (extent : ((R.cells u).get i).privateWires+((R.cells u).get i).supplied=base)
    (placed : CellPacket.Placed Origin) (field : SparseExterior.Field)
    (shape : placed.directory=FinalCell.directory owners N cellKey sites edges ports program (num).val
      (countFields base (layouts u).gadgets (layouts u).countWidth) ∧
      placed.privateWires=FinalCell.privateBits N cellKey program (num).val) :
    SparseExterior.logicalCell placed (seedExtras (R.cells u) q (num).val) field =
      FinalCell.withWiring (FinalCell.cellInput N cellKey sites edges ports owners program (num).val
        (layouts u).gadgets (layouts u).countWidth field.values) (supplements (base+counts) ((origins num).map bundle)) := by
  let row := (R.cells u).get i
  let cursor := ((R.cells u).take i.val).foldl (fun z x => x.after z) q
  have extra : seedExtras (R.cells u) q (num).val=supplements (base+counts) ((origins num).map bundle) := by
    have address : seedExtras (R.cells u) q (num).val=seedExtras (R.cells u) q row.number :=
      congrArg (seedExtras (R.cells u) q) (R.number u i).symm
    have actual := alloc.seedExtras_owned i
    change seedExtras (R.cells u) q row.number=bindingRows row.bundles (row.localStart cursor) at actual
    have calculate := bindingRows_physical (origins num) bundle body bank (row.localStart cursor) stride
    have start : (row.localStart cursor).privateUse=base+counts := congrArg (·+counts) extent
    exact (address.trans actual).trans ((congrArg (fun bs => bindingRows bs (row.localStart cursor)) template).trans
      (calculate.trans (congrArg (fun z => supplements z ((origins num).map bundle)) start)))
  change CellInput.mk (appendRows placed.directory _) placed.privateWires _=_
  rw [shape.1,shape.2,extra]
  rfl

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPreparedPlacements.lean
section

/-! # The signed placement table before the actual typed-task builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description frame ctl offsets : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {O E : Type} (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E)
    (base : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
set_option quotPrecheck false
local_atom "top" => descriptorBank (ctl+37) p
local_atom "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local_atom "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d

/-- Use the runtime receiving-bank words and exactly the same scratch and burst
pointers as the native task builder. Every geometric source address comes from
the literal start marker returned by the public emitter. -/
noncomputable def signedPlaces (hf : pubRoom) (hs : descRoom) : Fin (a.cube.cells+1) → Placed O :=
  atRanges (dest:=ctl+37) (H:=H) G ptr hf hs base slot fs
    (fun c => raw (l.banks+2*c.val+1)) (fun c => l.scratch+l.scratchStride*c.val)
    (fun c => l.bursts+l.burstStride*c.val) (fun c => denseReportBits l.toLayout raw c.val)

variable {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}

/-- A single returning public packet fixes the task metadata for every real
cell and its spare. The rank, original dense extent, descriptor address,
public count words, and literal post-report RAM are all for the same cell. -/
theorem Published.signed_prepared_placements {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f r.val.2.2 fit cells)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (sorted : l.sorted=top) (padded : l.padded=2^d)
    (stops : l.stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ i : Fin (2^d), base (top+(2^d+i.val))<2^d) :
    ∃ hf : pubRoom, ∃ hs : descRoom,
    let src := readings e.output
    let places := signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs l src hf hs
    TypedBatch.SourceShape places G ∧
    ∀ c : Fin a.cube.cells, let row := places c.castSucc
      let geom := row.publicBase+((prefixParts row).flatMap Part.publicBuffer).length
      let stop := top+base (top+(2^d+(Markers.stop hs c.castSucc).val))
      src (l.sorted+l.padded+(l.stops+c.val))-src (l.sorted+l.padded+c.val)-1=3*(row.parts.length+3) ∧
        src (l.offsets+2*l.cables+c.val)+src (l.tails+c.val)=row.external.length ∧
        l.sorted+src (l.sorted+l.padded+c.val)+1=row.descriptorBase ∧
        CellMemory row geom stop (readings r.val.2.2) ∧
        (ctl+37≤row.descriptorBase ∧ stop≤a.cube.header.header) ∧
        (ctl+37≤row.publicBase ∧ geom≤a.cube.header.header) ∧
        (ctl+37≤geom ∧ geom+(fieldList record row.rows++fieldList vector row.reports).length≤a.cube.header.header) := by
  let src := readings e.output
  let ext := fun c : Fin (a.cube.cells+1) => src (l.banks+2*c.val+1)
  let scratch := fun c : Fin (a.cube.cells+1) => l.scratch+l.scratchStride*c.val
  let burst := fun c : Fin (a.cube.cells+1) => l.bursts+l.burstStride*c.val
  let bytes := fun c : Fin (a.cube.cells+1) => denseReportBits l.toLayout src c.val
  obtain ⟨hf,hs,shape,original⟩ := out.places G ptr base slot fs ext scratch burst bytes addresses
  refine ⟨hf,hs,shape,?_⟩
  intro c row geom stop
  have loBank : ctl+37≤top := Nat.le_add_right ..
  have rankKept (i : Fin (2^d)) : src (top+(2^d+i.val))=base (top+(2^d+i.val)) :=
    signed_geometry_on_fragment alloc seed r e place gp base fromControls physical frameEq _ (by omega) (by have := i.isLt; omega)
  have spans := (atRanges_produced_memory (dest:=ctl+37) (hdr:=H) G ptr hf hs base slot fs ext scratch burst bytes
    l src sorted padded stops rankKept original).1 c.castSucc
  have marker : l.sorted+src (l.sorted+l.padded+c.val)+1=row.descriptorBase := by
    have load := rankKept (Markers.start hs c.castSucc)
    change l.sorted+src (l.sorted+l.padded+c.val)+1=top+base (top+(2^d+c.val))+1
    rw [sorted,padded,Nat.add_assoc top (2^d) c.val]
    exact congrArg (fun v => top+v+1) load
  have lower₁ : ctl+37≤row.descriptorBase := by
    change ctl+37≤top+base (top+(2^d+c.val))+1
    omega
  have upper₁ : stop≤a.cube.header.header := by
    have hi := ranks (Markers.stop hs c.castSucc)
    dsimp only [stop]
    omega
  have lower₂ : ctl+37≤row.publicBase := by
    change ctl+37≤(ctl+37)+base ((ctl+37)+(2^p+c.val))+1
    omega
  obtain ⟨_,_,_,ending,_⟩ := out.ordinary_region place.beforeControl c
  have total : row.publicBase+(row.parts.flatMap Part.publicBuffer).length≤top := ending
  have countWord : geom+(fieldList record row.rows++fieldList vector row.reports).length≤top := by
    change row.publicBase+((prefixParts row).flatMap Part.publicBuffer).length+_ ≤ _
    have parts : row.parts = prefixParts row ++ [.publicWords (fieldList record row.rows++fieldList vector row.reports)] := by
      simp [Placed.parts,plan,prefixParts]
    simpa only [parts,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,Part.publicBuffer,
      List.length_append,Nat.add_assoc] using total
  have lower₃ : ctl+37≤geom := lower₂.trans (Nat.le_add_right ..)
  have upper₃ : geom+(fieldList record row.rows++fieldList vector row.reports).length≤a.cube.header.header := by omega
  have wordHi : geom≤a.cube.header.header := by omega
  have startImage := (original c.castSucc).at_checkpoint (lo:=ctl+37) (hi:=a.cube.header.header)
    ⟨lower₁,upper₁⟩ ⟨lower₂,wordHi⟩ ⟨lower₃,upper₃⟩ fromControls
  have safe : rl.frame+35<ctl+37 := by rw [frameEq]; have := place.beforeControl; omega
  have keep := startImage.report_return alloc seed r (lo:=ctl+37) (hi:=a.cube.header.header)
    ⟨safe,physical ▸ a.open_table_order.1⟩ ⟨lower₁,upper₁⟩ ⟨lower₂,wordHi⟩ ⟨lower₃,upper₃⟩
  exact ⟨spans,(denseReportBits_length l.toLayout _ _).symm,marker,keep,⟨lower₁,upper₁⟩,⟨lower₂,wordHi⟩,lower₃,upper₃⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPhysicalMergeTable.lean
section

/-! # The physical row fields on the published signed task table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open CellPacket.Supplement.Batch TypedTaskBuilder FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description frame ctl offsets : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {O E : Type} (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E)
    (base : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor)
set_option quotPrecheck false
local_atom "top" => descriptorBank (ctl+37) p
local_atom "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local_atom "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d

variable {team live ports : ℕ} {source : ℕ → ℕ}
local_atom "R" => a.controlRows team frame offsets ctl live ports

variable {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}

open private prefix_original from OAI.Computability.BorderVNP.PackedReportPrivateWords

/-- On the single published geometry, choose every before-patch placement
and actual supplemental row. Any native task return for this table obtains
the actual row fields, original private bytes, report counters, and installed
metadata required by the sparse call launcher. -/
theorem Published.signed_merge_table {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f r.val.2.2 fit cells)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (sorted : (R).sorted=top) (padded : (R).padded=2^d)
    (stops : (R).stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ i : Fin (2^d), base (top+(2^d+i.val))<2^d)
    (controls : (R).Room w) (image : readings m=(R).published source) (fitBefore : a.before.limit<2^w)
    (order : (R).before (readings e.output) (R).cells=reports.length)
    (ordinal : ∀ j : Fin reports.length, reports[j].number=globalCell (R).toLayout (readings e.output) j.val)
    (numeric : ∀ u, a.cube.cellBank≤ slot u ∧ slot u+description≤a.cube.stop)
    (body : ∀ u, H+(boxBody (fs u)).length≤description) (widths : ∀ u, (boxBody (fs u)).length<2^H)
    (reportsAt : ∀ c : Fin a.cube.cells, ∃ b, G.reports c.castSucc=countFields b a.before.bound.gadgets a.before.bound.countWidth)
    (bodiesAt : ∀ c : Fin a.cube.cells, (R).owner (readings e.output) c.val=(R).team →
      ∀ u, Sum.inr u∈G.cellBoxes c.castSucc →
      Delivered (description:=description) (readings r.val.2.2) (slot u) H (fs u)) :
    ∃ hf : pubRoom, ∃ hs : descRoom,
    let raw := readings e.output
    let pl := signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) raw hf hs
    let p := Terminal.placeAt pl
    let geometry := fun c => (p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length
    let extra := seedExtras reports q
    TypedBatch.SourceShape pl G ∧
    (∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1=3*((p c).parts.length+3)) ∧
    (∀ c < (R).cells, (p c).publicBase+((p c).parts.flatMap Part.publicBuffer).length≤(R).sorted) ∧
    (∀ c < (R).cells, ∀ u, Sum.inr u∈(p c).boxes → (R).sorted+(R).padded≤(p c).slot u ∧
      (p c).slot u+description≤a.fragments.external ∧ (p c).headerWidth+(boxBody ((p c).factors u)).length≤description) ∧
    (∀ c < (R).cells, ((extra c).flatMap record).length≤(R).stride) ∧
    ∀ patch : SparsePatch (w:=w) O (R) raw, patch.placed=p → patch.geometry=geometry → patch.extra=extra →
      ∀ i < (R).before raw (R).cells,
        MergeFields (produced (R) raw patch.placed patch.geometry patch.extra i) (R).tasks (R).four i patch.built := by
  obtain ⟨hf,hs,shape,all⟩ := out.signed_prepared_placements G ptr base slot fs (R) addresses alloc seed r e place gp
    fromControls physical frameEq sorted padded stops tableRoom ranks
  refine ⟨hf,hs,?_⟩
  intro raw pl p geometry extra
  have same (c : Fin a.cube.cells) : p c.val=pl c.castSucc :=
    congrArg pl (Fin.ext (Nat.min_eq_left c.isLt.le))
  have bound := a.sparse_order place.cells
  have fragmentEnd : a.fragments.start≤a.fragments.external := by
    unfold FragmentArena.Layout.external FragmentArena.Layout.cursors
      FragmentArena.Layout.triples FragmentArena.Layout.pairs FragmentArena.Layout.quads
    omega
  refine ⟨shape,?_,?_,?_,?_,?_⟩
  · intro c hc
    let pos : Fin a.cube.cells := ⟨c,hc⟩
    rw [show p c=pl pos.castSucc from same pos]
    exact (all pos).1
  · intro c hc
    let pos : Fin a.cube.cells := ⟨c,hc⟩
    obtain ⟨_,_,_,hi,_⟩ := out.ordinary_region place.beforeControl pos
    rw [show p c=pl pos.castSucc from same pos,sorted]
    exact hi
  · intro c hc u _
    let pos : Fin a.cube.cells := ⟨c,hc⟩
    rw [show p c=pl pos.castSucc from same pos]
    change _≤ slot u ∧ slot u+description≤a.fragments.external ∧ H+(boxBody (fs u)).length≤description
    exact ⟨place.sortedBank.trans (numeric u).1,(numeric u).2.trans (bound.2.1.trans fragmentEnd),body u⟩
  · intro c _
    change ((seedExtras reports q c).flatMap record).length≤a.before.bound.supplementStride
    by_cases h : ∃ j : Fin reports.length, reports[j].number=c
    · obtain ⟨j,atCell⟩ := h
      rw [←atCell,alloc.seedExtras_owned,binding_words]
      exact alloc.supplements reports[j] (List.getElem_mem j.isLt)
    · rw [seedExtras,dite_eq_right h]
      simp
  · intro patch placed geom extras i hi
    let j : Fin reports.length := ⟨i,hi.trans_eq order⟩
    let c := globalCell (R).toLayout raw i
    let pos : Fin a.cube.cells := ⟨c,(global_spec (R).toLayout raw hi).1⟩
    have eqj : reports[j].number=c := ordinal j
    obtain ⟨_,extent,marker,cell,descriptorBounds,wordBounds,geometryBounds⟩ := all pos
    have chosen : patch.placed c=pl pos.castSucc := (congrFun placed c).trans (same pos)
    have rowG : patch.geometry c=(pl pos.castSucc).publicBase+((prefixParts (pl pos.castSucc)).flatMap Part.publicBuffer).length := by
      rw [geom]
      change (p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length=_
      rw [same pos]
    have launch := signed_participant_merge alloc seed r e patch controls image physical frameEq place gp fitBefore j hi
      (top+base (top+(2^d+(Markers.stop hs pos.castSucc).val))) eqj
    change _ = (patch.placed c).external.length → _ at launch
    apply launch
    · rw [chosen]; exact extent
    · rw [chosen]; exact marker
    · change CellMemory (patch.placed c) (patch.geometry c) _ _
      rw [chosen,rowG]; exact cell
    · rw [chosen]; exact descriptorBounds
    · rw [chosen]; exact wordBounds
    · change ctl+37≤patch.geometry c ∧ patch.geometry c+(fieldList record (patch.placed c).rows++fieldList vector (patch.placed c).reports).length≤_
      rw [chosen,rowG]; exact geometryBounds
    · intro u present
      change Part.original u∈prefixParts (patch.placed c) at present
      rw [chosen] at present
      obtain ⟨box,inBox,pick⟩ := List.mem_filterMap.mp ((prefix_original _ _).mp present)
      have rightBox : Sum.inr u∈(pl pos.castSucc).boxes := by
        cases box with
        | inl v => contradiction
        | inr v => exact (Option.some.inj pick) ▸ inBox
      change Delivered (description:=description) _ ((patch.placed c).slot u) (patch.placed c).headerWidth ((patch.placed c).factors u)
      rw [chosen]
      exact bodiesAt pos (global_spec (R).toLayout raw hi).2.1 u rightBox
    · intro u _
      change a.cube.cellBank≤(patch.placed c).slot u ∧ (patch.placed c).slot u+description≤_
      rw [chosen]
      exact ⟨(numeric u).1,(numeric u).2.trans bound.2.1⟩
    · intro u
      change (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors u)).length≤description
      rw [chosen]
      exact body u
    · intro u
      change (boxBody ((patch.placed c).factors u)).length<2^(patch.placed c).headerWidth
      rw [chosen]
      exact widths u
    · change patch.extra c=_
      rw [extras,←eqj]
      exact alloc.seedExtras_owned j
    · change ∃ b, (patch.placed c).reports=_
      rw [chosen]
      exact reportsAt pos

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedIssuedReportBodies.lean
section

/-! # The receiving team's genuine original boxes on its signed sparse report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyCellReports CellSparse.Packet.Source
open RoutingISA.TypedTaskBuilder RoutingISA.SignedTaskArena FiniteEvaluator CellPacketGeometry.SiteWords

/-- Convert the signed report's actual received bundle array and the original
geometry's owner map to the opaque-byte premise at all reached global cell
addresses. The sample value of the report does not affect this implication. -/
theorem ReceivedRows.reported_originals {w description T J ctl : ℕ} (a : SignedTaskArena.Layout)
    {layouts : Fin T → ReportLayout} (R : ReceivedRows layouts a.cube.cells) (u : Fin T)
    (scan : CellControlRows.Layout) (raw : ℕ → ℕ) (count : scan.cells=a.cube.cells)
    (size : scan.before raw scan.cells=(R.cells u).length)
    (ordinal : ∀ i : Fin (R.cells u).length, ((R.cells u).get i).number=globalCell scan.toLayout raw i.val)
    (home : Fin J → Fin a.cube.cells) (source : Fin J → ReportBundle)
    (roster : ∀ i : Fin (R.cells u).length,
      ((R.cells u).get i).bundles=(Packing.BundleDirectory.sourceRows home (R.order ⟨u,i⟩).val).map source)
    {Tag : Type} (G : Directory Tag (Fin J) (a.cube.cells+1))
    (originals : ∀ c : Fin a.cube.cells, ∀ j, Sum.inr j∈G.cellBoxes c.castSucc → home j=c)
    {pub : Arg → Word w} {entry : Memory w} {mac : TeamOpcode.Macros w 8} {regs : RoutingISA.Bank w}
    (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings entry) w)
    (placed : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings entry))
    (first : (pub 0).val+112≤a.cube.header.header) (opened : Returns OpenSuffix.code pub mac regs entry)
    {axis : Fin (a.cube.n+1)} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter (pub 0).val ctl axis) (layouts u) (R.cells u) q)
    (seed : PreparedReportInput pub opened.val.2.2 (R.cells u) q description)
    (run : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (intervals : SiteIntervals (R.cells u) description a.cube.cellStride)
    (hostImage : ∀ j, (∃ c∈R.cells u,c.number=(home j).val) →
      (source j).delivered (layouts u) description (OpenSuffix.hostImage (pub 0).val (readings entry)) ∧
        (source j).SiteRoom (layouts u) w description) :
    ∀ c : Fin a.cube.cells, scan.owner raw c.val=scan.team → ∀ j, Sum.inr j∈G.cellBoxes c.castSucc →
      Delivered (description:=description) (readings run.val.2.2) (source j).header.siteSlot (layouts u).fieldWidth (source j).factors := by
  intro c mine j selected
  have below : c.val<scan.cells := by rw [count]; exact c.isLt
  let i : Fin (R.cells u).length := ⟨scan.before raw c.val,(scan.toLayout.before_strict raw below mine).trans_eq size⟩
  have localCell : R.order ⟨u,i⟩=c := by
    apply Fin.ext
    exact (R.number u i).symm.trans ((ordinal i).trans (global_at scan.toLayout raw below mine))
  have owner := originals c j selected
  have present : source j∈((R.cells u).get i).bundles := by
    rw [roster i,localCell]
    exact List.mem_map.mpr ⟨j,Packing.BundleDirectory.mem_sourceRows.mpr (congrArg Fin.val owner),rfl⟩
  obtain ⟨word,room⟩ := hostImage j ⟨(R.cells u).get i,List.get_mem ..,
    (R.number u i).trans ((congrArg Fin.val localCell).trans (congrArg Fin.val owner).symm)⟩
  exact a.host_to_report_body H ready placed first opened alloc seed run intervals i (source j) present word room

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

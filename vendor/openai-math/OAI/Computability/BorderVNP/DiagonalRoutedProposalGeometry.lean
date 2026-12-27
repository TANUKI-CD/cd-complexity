-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.PackedGridSelectedNames
import OAI.Computability.BorderVNP.PackedBottomRetainedBudget
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.RoutingISATypedBudget
import OAI.Computability.BorderVNP.CellPacketSourceSize
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.DiagonalNativeTerminalCell
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.DiagonalOwnedReportReconstruction
import OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber
import OAI.Computability.BorderVNP.DiagonalRegisteredHostScan
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalNativeReportBindings.lean
section

/-! # The native binding scan on arbitrary reports for the original retained sites

The scalar writer walks the immutable marked positions in stable source order. Its
private-use cursor starts after the supplied bank and the count digits and advances
by the actual expanded multiplicity of each source. Thus the native record stream
is the same ordered supplemental directory even on unsuccessful report guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports

/-- The native writer at a single immutable source emits its original stage ties and
zero padding, using the public stride and the current private-use cursor. -/
theorem physicalBundle_rows (b : Bundle) (body : List Factor) (bank : ℕ → Bool) (q : LocalReportCursor)
    (stride : b.header.stride = bottomStride b.header.orig b.header.cap) :
    (physicalBundle b.header body b.factors bank).rows q =
      reportRows b.header.boxBase b.header.orig b.header.cap b.header.copies q.privateUse b.factors := by
  let f := b.header.writer q.packed q.privateUse q.supplement q.previousRows
  let native := physicalBundle b.header body b.factors bank
  change f.rows native.relative (positions b.header.orig b.factors).length ++
    [f.zeroRow (positions b.header.orig b.factors).length] = _
  rw [positions_length]
  apply writer_reportRows f b.factors native.relative stride
  intro i
  have hi : i.val < (positions b.header.orig b.factors).length := i.isLt
  simp only [ReportBundle.relative,native,physicalBundle,List.getElem?_eq_getElem hi,
    Option.map_some,Option.getD_some]
  rfl


/-- The native cell traversal uses exactly the cumulative marked-copy offsets of
the mathematical supplement for the listed sources, in their given order. -/
theorem bindingRows_physical {J : Type*} (origins : List J) (b : J → Bundle)
    (body : J → List Factor) (bank : J → ℕ → Bool) (q : LocalReportCursor)
    (stride : ∀ j ∈ origins, (b j).header.stride = bottomStride (b j).header.orig (b j).header.cap) :
    bindingRows (origins.map fun j => physicalBundle (b j).header (body j) (b j).factors (bank j)) q =
      supplements q.privateUse (origins.map b) := by
  induction origins generalizing q with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,bindingRows,supplements]
    rw [physicalBundle_rows _ _ _ q (stride j List.mem_cons_self),
      ih _ (fun u hu => stride u (.tail _ hu))]
    simp only [LocalReportCursor.advance,ReportBundle.useCount,physicalBundle,positions_length,Bundle.useBits]

/-- Count and use choices do not occur in the native strided binding records or
in the updates of the binding cursor. -/
theorem bindingRows_tapeBundles (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) (q : LocalReportCursor) :
    bindingRows (tapeBundles a p bs) q = bindingRows bs q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,bindingRows,ih]
    rfl

/-- The individual assigned cell is the original owned cell with a slice of the
single finite native tape. Its slice starts after precisely the preceding cells. -/
private theorem tapeCells_get {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l))
    (i : Fin cs.length) :
    (tapeCells a p cs)[i.val]'(by simp) =
      cs[i.val].withTape a (p+((cs.take i.val).map ReportCell.tailWidth).sum) := by
  induction cs generalizing p with
  | nil => exact i.elim0
  | cons c cs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [tapeCells]
    · simpa only [Fin.val_succ,tapeCells,List.getElem_cons_succ,List.take_succ_cons,
        List.map_cons,List.sum_cons,Nat.add_assoc] using ih (p+c.tailWidth) j

theorem ReportAssignments.length {l : ReportLayout} {cs : List (ReportCell l)} (rows : ReportAssignments cs) :
    rows.val.length = cs.length := by
  simpa only [eraseReportBits,tapeCells_length] using congrArg List.length rows.property

/-- The assigned row keeps every geometric field of the original. The reconstructed
tape contains its actual guessed bits, regardless of whether any checker accepts. -/
theorem ReportAssignments.row_eq {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (i : Fin cs.length) :
    let tape := (reportAssignmentEquiv cs).symm rows
    let a (k : ℕ) := if h : k < (reportBits cs).length then tape ⟨k,h⟩ else false
    rows.val[i.val]'(i.isLt.trans_eq rows.length.symm) =
      cs[i.val].withTape a ((cs.take i.val).map ReportCell.tailWidth).sum := by
  intro tape a
  have eq : cellsOfTape cs tape = rows.val :=
    congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have spec := tapeCells_get a 0 cs i
  simp only [Nat.zero_add] at spec
  change (cellsOfTape cs tape)[i.val]'_ = _ at spec
  simpa only [eq] using spec

/-- Arbitrary sampled counts and use bits on a genuine ordered input leave its
native binding stream at this row unchanged. -/
theorem assigned_bindingRows {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (i : Fin cs.length) (q : ReportCursor) :
    let r := rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)
    bindingRows r.bundles (r.localStart q) = bindingRows cs[i.val].bundles (cs[i.val].localStart q) := by
  dsimp only
  rw [rows.row_eq i]
  apply bindingRows_tapeBundles

/-- The actual rows of any assigned cell are the original mathematical
supplement starting after its complete private bank, supply and gadget counts. -/
theorem assigned_physical_supplements {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (i : Fin cs.length) (q : ReportCursor)
    {J : Type*} (origins : List J) (b : J → Bundle) (body : J → List Factor) (bank : J → ℕ → Bool)
    (ordered : cs[i.val].bundles = origins.map fun j => physicalBundle (b j).header (body j) (b j).factors (bank j))
    (stride : ∀ j ∈ origins, (b j).header.stride = bottomStride (b j).header.orig (b j).header.cap) :
    let r := rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)
    bindingRows r.bundles (r.localStart q) =
      supplements (cs[i.val].privateWires + cs[i.val].supplied + l.gadgets*l.countWidth) (origins.map b) := by
  intro r
  rw [assigned_bindingRows,ordered]
  exact bindingRows_physical origins b body bank _ stride

end DiagonalTallyCellReports

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports RoutingISA
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (layout : BundleDirectory.Layout) (control : CellControlRows.Layout) (l : ReportLayout)
    {leaves copies : ℕ} (wits : Fin leaves → WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (origin : Fin layout.bundles ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : ∀ i, ((wits i).routedFine position).Site ↪ Fin s)
    (edges : ∀ i, ((wits i).routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p)
    (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (slot base : Fin layout.bundles → ℕ)
    (bank : Fin layout.bundles → ℕ → Bool) (owner : Fin layout.bundles → Fin layout.cells)
    (mem : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)

local_atom "source" => physicalReportRow (copies := copies) wits position origin code sites edges
  ports channels groups slot base bank
local_atom "cs" => ReportDirectory.directoryCells layout control l owner source mem counts
local notation3 "original" => fun (j : Fin layout.bundles) => seedCoreBundle (wits (origin j).1) position code (sites _) (edges _)
  ports (origin j).2 (slot j) (base j) copies

/-- At an owned directory ordinal the native scan produces exactly the supplemental
records of the routed seed factors in that cell's stable source order. The private
and supplied widths come from the same live geometry columns as the received row.
This statement applies to the complete report-assignment fiber. -/
theorem assigned_seed_supplements (rows : ReportAssignments cs) (i : Fin (cs).length) (q₀ : ReportCursor) :
    let c := TypedTaskBuilder.globalCell control.toLayout mem i.val
    let r₀ := rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)
    bindingRows r₀.bundles (r₀.localStart q₀) =
      supplements (mem (control.live+2*control.ports+c) + mem (control.offsets+2*control.cables+c) +
        l.gadgets*l.countWidth) ((BundleDirectory.sourceRows owner c).map original) := by
  intro c r₀
  let body (j : Fin layout.bundles) := (wits (origin j).1).seedStored position code (sites _) (edges _)
    ports channels groups (origin j).2
  have atCell : cs[i.val] = ReportDirectory.directoryCell layout control l owner source mem counts c := by
    simp only [ReportDirectory.directoryCells,List.getElem_ofFn,c]
  have native := assigned_physical_supplements rows i q₀ (BundleDirectory.sourceRows owner c) original body bank
    (by rw [atCell]; rfl) (fun _ _ => rfl)
  simpa only [atCell,ReportDirectory.directoryCell] using native

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLocalTapeDirectory.lean
section

/-! # The native private tape in a single returned directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA TypedTaskBuilder


variable (dir : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (host : Fin dir.bundles → Fin dir.cells) (sources : Fin dir.bundles → ReportBundle)
    (loaded : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)

local_atom "cs" => directoryCells dir rows l host sources loaded digits

/-- Position of this global cell in the team's chronological choice tape. -/
noncomputable def localTapePosition (first c : ℕ) : ℕ :=
  first+(((cs).take (rows.before loaded c)).map ReportCell.tailWidth).sum

/-- The local scanner's actual grouped cell with its private selected bits. -/
noncomputable def localTapedCell (tape : ℕ → Bool) (first c : ℕ) : ReportCell l :=
  (directoryCell dir rows l host sources loaded digits c).withTape tape
    (localTapePosition dir rows l host sources loaded digits first c)

/-- The private row at the returned global ordinal uses exactly the bits
following all preceding local rows. No other team's ownership enters. -/
theorem localTapedCell_at (tape : ℕ → Bool) (first : ℕ) (i : Fin (rows.before loaded rows.cells)) :
    localTapedCell dir rows l host sources loaded digits tape first (globalCell rows.toLayout loaded i.val) =
      (tapeCells tape first cs)[i.val]'(by simpa only [tapeCells_length,directoryCells,List.length_ofFn] using i.isLt) := by
  let j : Fin (cs).length := ⟨i.val,by simpa only [directoryCells,List.length_ofFn] using i.isLt⟩
  have which := (global_spec rows.toLayout loaded i.isLt).2.2
  change rows.before loaded (globalCell rows.toLayout loaded i.val)=i.val at which
  rw [localTapedCell,localTapePosition,which,tapeCells_get tape first cs j]
  simp only [directoryCells,List.getElem_ofFn,j]

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeReportBindingReadback.lean
section

/-! # Returned report words for the native supplemental cell splice

Each original bundle writes its binding record words at the advancing
supplement cursor. The complete traversal keeps them available, together
with their two counters and the same assignment's count and use bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation CellSparse CellSparse.Packet Packing.BottomReports
open private append_words from OAI.Computability.BorderVNP.RoutingISATypedBudget
open private row_length from OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources

private theorem writer_length (f : Writer.Frame) (rel : ℕ → ℕ) (n : ℕ) : (f.rows rel n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Writer.Frame.rows,ih]

private theorem final_rows (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).previousRows = q.previousRows+(bindingRows bs q).length := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons,ih,bindingRows,List.length_append]
    simp only [LocalReportCursor.advance,ReportBundle.rows,List.length_append,List.length_singleton,writer_length]
    omega

/-- Contiguous readback across the separate native writes of the listed bundles. -/
private theorem bundle_words {l : ReportLayout} (bs : List ReportBundle) (q : LocalReportCursor)
    (mem : ℕ → ℕ) (resident : ∀ s ∈ bundleWrites l bs q, CellPacket.WordsAt mem s.address s.data) :
    CellPacket.WordsAt mem q.supplement ((bindingRows bs q).flatMap record) := by
  induction bs generalizing q with
  | nil => exact fun i => i.elim0
  | cons b bs ih =>
    rw [bindingRows,List.flatMap_append]
    have head := resident ⟨q.supplement,(b.rows q).flatMap record⟩ (by simp [bundleWrites,ReportBundle.writes])
    have rest := ih (q.advance b) (fun s hs => resident s (List.mem_append_right _ hs))
    apply append_words head
    simpa only [row_length,LocalReportCursor.advance,Nat.add_assoc] using rest

/-- At a given chronological ordinal the global cursors have traversed exactly the
preceding cells of this same assignment. -/
private theorem cell_writes_at {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (i : Fin cs.length) :
    let previous := (cs.take i.val).foldl (fun a c => c.after a) q
    ∀ s ∈ cs[i.val].writes previous, s ∈ cellWrites cs q := by
  induction cs generalizing q with
  | nil => exact i.elim0
  | cons c cs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fun s hs => List.mem_append_left _ hs
    · intro previous s hs
      apply List.mem_append_right
      exact ih (c.after q) j s hs

/-- Values in the returned physical cell, with its actual record-list and word
counts, the complete list of encoded binding records, and the compact tail. -/
structure ReportCell.BindingReadback {l : ReportLayout} (r : ReportCell l) (q : ReportCursor)
    (mem : ℕ → ℕ) : Prop where
  recordCount : mem (l.counters+2*r.number) = (bindingRows r.bundles (r.localStart q)).length
  wordCount : mem (l.counters+2*r.number+1) = ((bindingRows r.bundles (r.localStart q)).flatMap record).length
  records : CellPacket.WordsAt mem (l.supplement+r.number*l.supplementStride)
    ((bindingRows r.bundles (r.localStart q)).flatMap record)
  width : mem (l.tailWidths+r.number) = r.tailWidth
  bits : CellPacket.WordsAt mem (r.external+r.supplied) (r.bits.map Bool.toNat)

private theorem ReportCell.bindingReadback {l : ReportLayout} (r : ReportCell l) (q : ReportCursor)
    (mem : ℕ → ℕ) (resident : ∀ s ∈ r.writes q, CellPacket.WordsAt mem s.address s.data) :
    r.BindingReadback q mem := by
  let start := r.localStart q
  let finish := r.localEnd q
  let addr := l.supplement+r.number*l.supplementStride
  have count : finish.previousRows = (bindingRows r.bundles start).length := by
    simpa only [finish,ReportCell.localEnd,start,ReportCell.localStart,Nat.zero_add] using
      final_rows r.bundles start
  have words : finish.supplement - addr = ((bindingRows r.bundles start).flatMap record).length := by
    have h := (bundle_fold_fields r.bundles start).2.2.2
    change finish.supplement=addr+supplementWords r.bundles at h
    rw [h,Nat.add_sub_cancel_left,binding_words,supplementWords]
  have size : finish.external-(r.external+r.supplied)=r.tailWidth := by
    rw [show finish.external=r.external+r.supplied+r.tailWidth from r.external_end q,Nat.add_sub_cancel_left]
  have counters := resident ⟨l.counters+2*r.number,[finish.previousRows,finish.supplement-addr]⟩ (by
    simp only [ReportCell.writes,List.mem_append,ReportCell.finalWrites,List.mem_cons]
    exact .inr (.inl rfl))
  have width := resident ⟨l.tailWidths+r.number,[finish.external-(r.external+r.supplied)]⟩ (by
    simp only [ReportCell.writes,List.mem_append,ReportCell.finalWrites,List.mem_cons]
    exact .inr (.inr (.inl rfl)))
  have bits := resident ⟨r.external+r.supplied,r.bits.map Bool.toNat⟩ (by simp [ReportCell.writes,ReportCell.finalWrites])
  refine ⟨?_,?_,?_,?_,bits⟩
  · simpa only [Nat.add_zero,List.getElem_cons_zero,count] using counters ⟨0,(by decide : 0<2)⟩
  · simpa only [List.getElem_cons_succ,List.getElem_cons_zero,words] using counters ⟨1,(by decide : 1<2)⟩
  · exact bundle_words r.bundles start mem (fun s hs => resident s
      (List.mem_append_left _ (List.mem_append_right _ hs)))
  · simpa only [Nat.add_zero,List.getElem_cons_zero,size] using width ⟨0,(by decide : 0<1)⟩

/-- The selected native report return provides all supplemental fields at the
physical global cell number, for every assignment on the actual received cells. -/
theorem assignedReportReturn_bindingReadback {w description : ℕ} {l : ReportLayout}
    {cs : List (ReportCell l)} {q : ReportCursor} {pub : Arg → Word w} {m : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (rows : ReportAssignments cs) (i : Fin rows.val.length) :
    let mem := (assignedReportReturnEquiv seed mac s rows).val.2.2
    let previous := (rows.val.take i.val).foldl (fun a c => c.after a) q
    rows.val[i.val].BindingReadback previous (readings mem) := by
  intro mem previous
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape = rows.val :=
    congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have assigned : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  rw [same] at assigned
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [prepareWrites_image] at image
  apply ReportCell.bindingReadback
  intro z hz
  change CellPacket.WordsAt (readings (assignedReportReturnEquiv seed mac s rows).val.2.2) _ _
  rw [image]
  exact writes_readback _ _ assigned.prepareWrites_pairwise _
    (List.mem_append_left _ (cell_writes_at rows.val q i z hz))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedOpaqueReportRetention.lean
section

/-! # Received original descriptions survive arbitrary signed report choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation CellPacket CellSparse CellSparse.Packet.Source

variable {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- Every report store is disjoint from an original descriptor byte following
the sampled tail in the receiving cell. The allocation places every other
cell's stores in its own stride; a cell without a report also satisfies this. -/
theorem ReportAllocation.opaque_word (alloc : ReportAllocation pre post banks l cs q)
    (c : Fin banks.cells) (start : ℕ) (j : ℕ) (room : start+j<banks.stride)
    (reserved : ∀ row∈cs, row.number=c.val → row.supplied+row.tailWidth ≤ start) :
    ∀ z∈prepareWrites cs q, banks.bank c.val+start+j<z.address ∨ z.address+z.data.length≤banks.bank c.val+start+j := by
  have lim := Nat.mul_le_mul_right banks.stride c.isLt
  rw [Nat.succ_mul] at lim
  have before := alloc.bankBefore
  have loc : banks.bank c.val+start+j<pre.start := by dsimp only [CellBanks.Layout.bank]; omega
  have frame := alloc.frameBefore
  have mid : pre.start≤pre.limit := by rw [pre.footprint]; omega
  have packed : post.start≤post.packed ∧ post.packed≤post.refs ∧ post.refs≤post.descriptors := by
    simp only [AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  intro z hz
  rw [prepareWrites,List.mem_append] at hz
  rcases hz with body|last
  · rcases cellWrites_range cs q z body with stream|⟨other,ho,hc⟩
    · simp only [cursorRange,ReportWrite.within,alloc.initial] at stream
      left
      have := alloc.preBefore
      omega
    · rcases hc with supp|counters|width|tail
      · left
        have bound := supp.1
        rw [alloc.supplement] at bound
        simp only [BeforeTasks.supplement,BeforeTasks.tailWidths] at bound
        omega
      · left
        have bound := counters.1
        rw [alloc.counters] at bound
        simp only [BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths] at bound
        omega
      · left
        have bound := width.1
        rw [alloc.widths] at bound
        change pre.start+other.number≤z.address at bound
        omega
      · obtain ⟨left,right⟩ := tail
        obtain ⟨addr,size⟩ := alloc.receiving other ho
        rcases lt_trichotomy other.number c.val with early|same|later
        · have ord := Nat.mul_le_mul_right banks.stride early
          rw [Nat.succ_mul] at ord
          simp only [CellBanks.Layout.bank] at addr ⊢
          right; omega
        · have tailLength := reserved other ho same
          rw [same] at addr
          right; omega
        · have ord := Nat.mul_le_mul_right banks.stride later
          rw [Nat.succ_mul] at ord
          simp only [CellBanks.Layout.bank] at addr ⊢
          left; omega
  · obtain rfl := List.mem_singleton.mp last
    right
    change l.frame+35+1≤banks.bank c.val+start+j
    simp only [CellBanks.Layout.bank]
    omega

/-- Every actual returning count/use history retains the opaque verifier
header and body already delivered into this receiver's bank. -/
theorem returned_opaque {w description packet : ℕ} {pub : Arg → Word w} {m : Memory w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m)
    (c : Fin banks.cells) (start head : ℕ) (fs : List Factor)
    (room : start+packet≤banks.stride)
    (tail : ∀ row∈cs, row.number=c.val → row.supplied+row.tailWidth ≤ start)
    (delivered : Delivered (description:=packet) (readings m) (banks.bank c.val+start) head fs) :
    Delivered (description:=packet) (readings r.val.2.2) (banks.bank c.val+start) head fs := by
  let equiv := assignedReportReturnEquiv seed mac s
  let rows := equiv.symm r
  let bits := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs bits=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have actual : ReportAllocation pre post banks l rows.val q := same ▸ alloc.tape _ _
  have tailsFit (row : ReportCell l) (member : row ∈ rows.val) (number : row.number=c.val) : row.supplied+row.tailWidth ≤ start := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp member
    let i : Fin cs.length := Fin.cast rows.length j
    have eqn := rows.row_eq i
    have hn := congrArg ReportCell.number eqn
    have hw := congrArg ReportCell.supplied eqn
    have ht := congrArg ReportCell.tailWidth eqn
    simp only [ReportCell.withTape_tailWidth] at ht
    exact (congrArg₂ Nat.add hw ht).le.trans (tail cs[i.val] (List.getElem_mem _) (hn.symm.trans number))
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [show assignedReportReturnEquiv seed mac s rows=r from equiv.apply_symm_apply r,prepareWrites_image] at image
  intro j used
  rw [image]
  exact (writes_outside _ _ _ (actual.opaque_word c start j.val (by have := j.isLt; omega) tailsFit)).trans (delivered j used)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedReportPacketMemory.lean
section

/-! # The published original cell packet at each actual signed report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : RoutingISA.Bank w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- A public packet occupies the same addresses in any later RAM that
preserves its ordinary and reserved descriptor interval. -/
theorem CellMemory.at_checkpoint {O : Type} {cell : Placed O} {geometry last lo hi : ℕ}
    {old newMem : ℕ → ℕ} (memory : CellMemory cell geometry last old)
    (descriptors : lo≤cell.descriptorBase ∧ last≤hi)
    (words : lo≤cell.publicBase ∧ cell.publicBase+((Supplement.prefixParts cell).flatMap Part.publicBuffer).length≤hi)
    (geom : lo≤geometry ∧ geometry+(fieldList record cell.rows++fieldList vector cell.reports).length≤hi)
    (keep : ∀ addr, lo≤addr → addr<hi → newMem addr=old addr) :
    CellMemory cell geometry last newMem := by
  have retain (a : ℕ) (xs : List ℕ) (h₁ : lo≤a) (h₂ : a+xs.length≤hi) (stored : WordsAt old a xs) :
      WordsAt newMem a xs := by
    intro i
    exact (keep (a+i.val) (h₁.trans (Nat.le_add_right ..)) ((Nat.add_lt_add_left i.isLt a).trans_le h₂)).trans (stored i)
  have limits := memory.endAddress
  refine ⟨retain _ _ descriptors.1 (by have := descriptors.2; omega) memory.prefixDescriptors,
    retain _ _ words.1 words.2 memory.prefixWords,retain _ _ geom.1 geom.2 memory.geometry,?_,?_,limits⟩
  · apply (keep _ geom.1 ?_).trans memory.count
    have endAt := geom.2
    simp only [List.length_append,fieldList,List.length_cons] at endAt
    omega
  · apply retain _ _ (descriptors.1.trans (Nat.le_add_right ..)) _ memory.tail
    change cell.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks cell)).length+12≤hi
    exact limits ▸ descriptors.2


/-- Reading the original published packet through the count/use guesser gives
the same descriptor, public payload, geometry count and four reserved triples.
The proof applies to every native report return, including arbitrary count guesses. -/
theorem CellMemory.report_return {O : Type} {cell : Placed O} {geometry last lo hi : ℕ}
    (memory : CellMemory cell geometry last (readings m))
    (allocation : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (r : Returns prepareCellReports pub mac s m)
    (envelope : l.frame+35<lo ∧ hi≤banks.bankStart)
    (descriptors : lo≤cell.descriptorBase ∧ last≤hi)
    (words : lo≤cell.publicBase ∧ cell.publicBase+((Supplement.prefixParts cell).flatMap Part.publicBuffer).length≤hi)
    (geom : lo≤geometry ∧ geometry+(fieldList record cell.rows++fieldList vector cell.reports).length≤hi) :
    CellMemory cell geometry last (readings r.val.2.2) := by
  let equiv := reportReturnEquiv seed mac s
  let tape := equiv.symm r
  have image := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=r from equiv.apply_symm_apply r,prepareWrites_image] at image
  have keep (addr : ℕ) (lower : lo≤addr) (upper : addr<hi) : readings r.val.2.2 addr=readings m addr := by
    rw [image]
    exact (allocation.tape _ _).prepare_geometry_word _ addr (upper.trans_le envelope.2) (by have := envelope.1; omega)
  exact memory.at_checkpoint descriptors words geom keep

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedGlobalSparseLaunch.lean
section

/-! # Physical signed report rows in the global call directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA FragmentRows SparseExterior DiagonalTallyAllocation Diagonal.ExternalSew.Fragments

/-- The signed scanner has already written the exact bit tail and tail width.
Appending these returned words to the routed physical spans constructs the
live row consumed by the sparse exterior encoder. -/
noncomputable def ReportCell.BindingReadback.sparseRow {w i : ℕ} {orig : Memory w} {l : ReportLayout}
    {report : ReportCell l} {cursor : ReportCursor} (readback : report.BindingReadback cursor (readings orig))
    (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (data : ℕ → ℕ → Bool)
    (cell : report.number < a.fragments.cells) (sameWidth : a.before.tailWidths=l.tailWidths)
    (bank : readings orig (f.host.cells+2*report.number+1)=report.external)
    (placed : report.external=a.cube.cellBank+report.number*a.cube.cellStride)
    (width : readings orig (f.supplied+report.number)=report.supplied)
    (full : report.supplied+report.tailWidth≤a.cube.cellStride)
    (six : readings orig (a.before.six+6*i)=report.number ∧ readings orig (a.before.six+6*i+2)=report.supplied)
    (ordered : Ordered report.supplied 0 (spans (f.stream (readings orig)) data report.number))
    (sources : ∀ z ∈ spans (f.stream (readings orig)) data report.number, z.Reads orig)
    (extent : (encode report.supplied report.bits 0 (spans (f.stream (readings orig)) data report.number)).length≤a.fragments.stride) :
    SparseCell a f orig data i := by
  refine ⟨⟨report.number,cell⟩,report.bits,bank.trans placed,?_,six.1,six.2.trans width.symm,?_,?_,sources,?_,?_⟩
  · simpa only [width,ReportCell.bits_length] using full
  · simpa only [sameWidth,ReportCell.bits_length] using readback.width
  · simpa only [width] using ordered
  · intro j hj
    change readings orig (readings orig (f.host.cells+2*report.number+1)+readings orig (f.supplied+report.number)+j) = _
    rw [bank,width]
    have read := readback.bits (⟨j,by simpa using hj⟩ : Fin (report.bits.map Bool.toNat).length)
    simpa only [List.getElem_map] using read
  · simpa only [width] using extent

end DiagonalTallyCellReports

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SignedTaskArena SparseExterior TypedTaskBuilder
open Diagonal.ExternalSew.Fragments

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}

set_option quotPrecheck false
local_atom "R" => a.controlRows team frame offsets ctl live ports
local_atom "num" => (R).before (readings e.output) (R).cells
local_atom "idx" => globalCell (R).toLayout (readings e.output)

variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
    SparseCell a f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (a.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)

/-- Label the actual compact received rows by their global cells. Values
outside this team's owner scan never enter a call on that processor. -/
noncomputable def SparseEmission.globalCells : ℕ → SparseExterior.Owned :=
  Function.extend (fun i : Fin num => idx i.val) (fun i => (rows i).owned (fit:=fit) (cells:=cells))
    (fun c => ⟨c,0,0,⟨0,[],[]⟩⟩)

/-- Looking up a compact task by its genuine global cell recovers its physical sparse row. -/
theorem SparseEmission.globalCells_at (i : Fin num) :
    e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports)
      rows (idx i.val) = (rows i).owned (fit:=fit) (cells:=cells) := by
  apply Function.Injective.extend_apply
  apply StrictMono.injective
  intro j k lt
  exact global_strict (R).toLayout (readings e.output) lt k.isLt

local_atom "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e rows

include ownerOrder in
/-- The actual bucket bounds, dense bank and received report imply all five
per-cell word/area obligations of the signed argument producer at each
global cell assigned to this team, including on nonpassing reports. -/
theorem SparseEmission.globalCells_bounds (c : ℕ) (hc : c < (R).cells) (belongs : (R).owner (readings e.output) c=(R).team) :
    let z := field c
    z.global=c ∧ z.field.bytes.length≤a.fragments.stride ∧ z.first+z.field.spans.length≤a.fragments.capacity ∧
      z.dense+z.field.width+z.field.tail.length≤a.fragments.start ∧
      ∀ r ∈ z.field.spans, r.source+r.bits.length≤a.fragments.start := by
  let i := (R).before (readings e.output) c
  have hi : i<num := (R).toLayout.before_strict (readings e.output) hc belongs
  let j : Fin num := ⟨i,hi⟩
  have atCell : idx j.val=c := global_at (R).toLayout (readings e.output) hc belongs
  have atRow := e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows j
  rw [atCell] at atRow
  simp only [atRow]
  let row := rows j
  have src := owned_bank_bounds a f (readings orig) row.number data row.tail row.bank row.full row.ordered
  exact ⟨(ownerOrder j).trans atCell,row.extent,e.triples_bound data row.number,src.2,src.1⟩

include ownerOrder in
/-- At every compact task the sparse writer starts on the real post-patch
memory with precisely the record indexed by the global call directory. -/
theorem SparseEmission.globalCells_initial {Site : Type} {u v k : ℕ}
    (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (placement : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (high : a.endAddress w u v k<2^w) :
    ∀ i < num, (field (idx i)).Initial (batchLayout a frame ctl num) i patch.memory := by
  intro i hi
  let j : Fin num := ⟨i,hi⟩
  change (field (idx j.val)).Initial _ _ _
  rw [e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows j]
  exact e.initial_in_patch patch placement geo high hi (rows j) (ownerOrder j)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPointerReportRead.lean
section

/-! # The signed source operand after a real native report on the selected packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {σ Orig Port : Type} [Fintype σ] [Fintype Port]
    {s m n d k w entries D : ℕ} {bits : Port → ℕ} (a : SignedTaskArena.Layout)
    (F : Fields s m n a.cube.cells d k w σ) (boxes : Fin s → List (Source.Box Orig)) (entry : Fin entries → Fin s)
    (N : Network D Port bits) (cell : N.Site → Fin a.cube.cells) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : Port ↪ Fin n)
    (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sites edge port F x)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sites (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val)

open VPVNP.BurstRAM RoutingISA.Evaluator DiagonalTallyCellReports CellSparse.Packet.Source

include physical sizeFit hosts owners in
/-- The emitted original-site operand still points to the verifier body after
a complete native signed report. The selected quadratic gap absorbs every
charged report in this cell and every other cell uses its own stride. -/
theorem returned_pointer_body {order desc gadgets digits : ℕ} (hn : 1≤order)
    (wordFit : a.cube.stop < 2^w)
    (capacity : ∀ c, suppliedSize N cell c+order^2+
      (∑ j : Fin entries, if cell (host j)=c then desc else 0) ≤ a.cube.cellStride)
    (i : Fin entries) {frameBase ctl : ℕ} {axis : Fin (a.cube.n+1)}
    {l : ReportLayout} {reports : List (ReportCell l)} {q : ReportCursor} {mount : ℕ}
    {mem : Memory w} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : RoutingISA.Bank w}
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter frameBase ctl axis) l reports q)
    (seed : PreparedReportInput pub mem reports q mount) (r : Returns prepareCellReports pub mac reg mem)
    (tails : ∀ row∈reports, row.number=(cell (host i)).val → row.supplied=suppliedSize N cell (cell (host i)) ∧
      row.supplied+row.tailWidth≤TeamScales.width order (1/4))
    (hdr : ℕ) (fs : List Factor) :
    let slot := value (fun j => (frame F boxes entry a.cube.cellBank a.cube.cellStride (order^2) desc gadgets digits).eval x (.inr i,j))
    Delivered (description:=desc) (readings mem) slot hdr fs →
      Delivered (description:=desc) (readings r.val.2.2) slot hdr fs := by
  intro slot arrived
  let c := cell (host i)
  let bank := (a.cube.cellWriter frameBase ctl axis).bank c.val
  let start := slot-bank
  have limits := pointer_report_gap a F boxes entry N cell state sites edge port x physical sizeFit host hosts old owners
    (order^2) desc gadgets digits wordFit capacity i
  have low (t : ℕ) (ht : t≤order^2) : bank+suppliedSize N cell c+t ≤ slot := by
    simpa only [bank,CellBanks.Layout.bank,CubeArena.Layout.cellWriter,Nat.mul_comm c.val a.cube.cellStride] using limits.1 t ht
  have top : slot+desc≤bank+a.cube.cellStride := by
    simpa only [bank,CellBanks.Layout.bank,CubeArena.Layout.cellWriter,Nat.mul_comm c.val a.cube.cellStride] using limits.2.1
  have baseWord := low 0 (Nat.zero_le _)
  have address : bank+start=slot := by dsimp only [start]; omega
  have quart : TeamScales.width order (1/4) ≤ order := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ (order:ℝ)) (by norm_num : (1/4:ℝ)≤1))
  have budget : order≤order^2 := by nlinarith
  have reserved (row : ReportCell l) (member : row∈reports) (same : row.number=c.val) :
      row.supplied+row.tailWidth ≤ start := by
    obtain ⟨width,charge⟩ := tails row member same
    change row.supplied=suppliedSize N cell c at width
    have enough := low row.tailWidth (by omega)
    omega
  have read : Delivered (description:=desc) (readings mem) (bank+start) hdr fs := address ▸ arrived
  have save := returned_opaque alloc seed r c start hdr fs (by change start+desc≤a.cube.cellStride; omega) reserved read
  change Delivered (description:=desc) (readings r.val.2.2) (bank+start) hdr fs at save
  rwa [address] at save

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSameReportVisits.lean
section

/-! # Actual signed report visits on the source's immutable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalResidueRAM DiagonalTallyAllocation DiagonalTallyCellReports
open private redecode from OAI.Computability.BorderVNP.PackedGridPaddingBudget
open private from_cells tape_Received from OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

variable {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {q : ReportCursor} {w description : ℕ} {pub : Arg → Word w} {m : Memory w}

include same

/-- Resetting or guessing different counts and uses on an otherwise
identical directory leaves the genuine allocation valid. -/
theorem SameReportCells.source_allocation (alloc : ReportAllocation pre post banks l cs q) :
    ReportAllocation pre post banks k ds q := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let z : ReportAssignments cs := ⟨ds,clear.symm⟩
  let tape := (reportAssignmentEquiv cs).symm z
  have equal : cellsOfTape cs tape=ds := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply z)
  rw [←equal]
  exact alloc.tape _ _

/-- Every tape maps to identical chronological scanner inputs on the same
physical control RAM. The prepared source is valid before a report is chosen. -/
theorem SameReportCells.source_seed (seed : PreparedReportInput pub m cs q description) :
    PreparedReportInput pub m ds q description := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let z : ReportAssignments cs := ⟨ds,clear.symm⟩
  have length : ds.length=cs.length := z.length
  refine ⟨seed.framePointer,seed.first,by simpa only [length] using seed.seeded,seed.frameRoom,seed.controlRoom,
    by simpa only [length] using seed.headerRoom,seed.rawRoom,?_⟩
  intro a
  have equal : tapeCells a 0 cs=tapeCells a 0 ds :=
    (redecode a (fun _ => false) cs 0 0).symm.trans
      ((congrArg (tapeCells a 0) clear).trans (redecode a (fun _ => false) ds 0 0))
  exact equal ▸ seed.inputs a

/-- The sampled tail changes neither the immutable headers nor the occupied
site's delivered operand words and bounds. This also holds on failed proposals. -/
theorem SameReportCells.source_received (m₀ : ℕ → ℕ)
    (held : ∀ c∈cs, c.Received w description m₀) (source : ReportAssignments ds) :
    ∀ c∈source.val, c.Received w description m₀ := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let z : ReportAssignments cs := ⟨source.val,source.property.trans clear.symm⟩
  let tape := (reportAssignmentEquiv cs).symm z
  have eqn : cellsOfTape cs tape=source.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply z)
  intro c h
  rw [←eqn] at h
  obtain ⟨d,hd,offset,rfl⟩ := from_cells _ cs 0 h
  exact tape_Received (held d hd) _ offset

variable (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (src : ReportAssignments ds)

/-- The inverse report assignment on the physical rows returns exactly the
same trace and memory as running the source row assignment on that control
state. The bit equality is obtained from the program's choice stream. -/
theorem SameReportCells.source_return :
    assignedReportReturnEquiv seed mac s (same.equiv.symm src) =
      assignedReportReturnEquiv (same.source_seed seed) mac s src := by
  apply (reportReturnEquiv (same.source_seed seed) mac s).symm.injective
  apply List.ofFn_injective
  rw [←reportReturnEquiv_recover,←reportReturnEquiv_recover]
  have bits := same.equiv_bits (same.equiv.symm src)
  rw [Equiv.apply_symm_apply] at bits
  exact ((assignedReportReturnEquiv_spec seed mac s (same.equiv.symm src)).1.2.1.trans bits.symm).trans
    (assignedReportReturnEquiv_spec (same.source_seed seed) mac s src).1.2.1.symm

/-- On this actual report return the ledger's source tape is the exact
private report tape read by the machine, including unused or false bits. -/
theorem SameReportCells.returned_source_tape {z : Returns prepareCellReports pub mac s m}
    (ret : z=assignedReportReturnEquiv seed mac s (same.equiv.symm src)) :
    (reportReturnEquiv (same.source_seed seed) mac s).symm z=(reportAssignmentEquiv ds).symm src := by
  rw [ret,same.source_return seed mac s src]
  exact Equiv.symm_apply_apply _ _

/-- The ledger's cell list on that real native visit is exactly the source
proposal. This identifies the addresses, count bits, selections and order
together. -/
theorem SameReportCells.returned_source_rows {z : Returns prepareCellReports pub mac s m}
    (ret : z=assignedReportReturnEquiv seed mac s (same.equiv.symm src)) :
    cellsOfTape ds ((reportReturnEquiv (same.source_seed seed) mac s).symm z)=src.val := by
  rw [same.returned_source_tape seed mac s src ret]
  exact congrArg Subtype.val ((reportAssignmentEquiv ds).apply_symm_apply src)

/-- The binding records, supplemental counters and physical tail bits read
from the report output have the source candidate's exact contents. -/
theorem SameReportCells.returned_source_bindings (alloc : ReportAllocation pre post banks l cs q)
    {z : Returns prepareCellReports pub mac s m} (ret : z=assignedReportReturnEquiv seed mac s (same.equiv.symm src))
    (i : Fin src.val.length) :
    let previous := (src.val.take i.val).foldl (fun a c => c.after a) q
    src.val[i.val].BindingReadback previous (readings z.val.2.2) := by
  rw [ret,same.source_return seed mac s src]
  exact assignedReportReturn_bindingReadback (same.source_allocation alloc) (same.source_seed seed) mac s src i

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourceReturnedInputs.lean
section

/-! # Fitted inputs on the observed control and report returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports ScheduleClock

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t : Bank w} {m v : Memory w} {l : ReportLayout} {ds : List (ReportCell l)}

/-- The fitted report scanner and argument writer on the same reached states,
together with the actual values of all the report choices. -/
structure ReportArgumentCut (actual : Returns prepareCellReports pub mac t v)
    (src : ReportAssignments ds) (q : ReportCursor) (description : ℕ) where
  /-- The scanner starts at the actual control memory. -/
  seed : PreparedReportInput pub v ds q description
  /-- Its chronological private tape agrees with the original assignment. -/
  chosen : (reportAssignmentEquiv ds).symm src = (reportReturnEquiv seed mac t).symm actual
  /-- The sparse argument program reads the observed report bank and memory. -/
  argument : ArgumentInput pub mac actual.val.2.1 actual.val.2.2

/-- Use equality of the native return values to put both fitted programs
on the observed execution. The source and physical report directories
may differ in all their sampled fields. -/
noncomputable def LocalReportData.observedCut (data : LocalReportData pub mac s m)
    (ctl : Returns controls pub mac s m) (same : SameReportCells data.cells ds)
    (src : ReportAssignments ds) (actual : Returns prepareCellReports pub mac t v)
    (start : (t,v)=ctl.val.2)
    (returned : actual.val=(assignedReportReturnEquiv (data.seed ctl) mac ctl.val.2.1 (same.equiv.symm src)).val) :
    ReportArgumentCut actual src data.cursor data.description := by
  have eqReg : t=ctl.val.2.1 := congrArg Prod.fst start
  have eqMem : v=ctl.val.2.2 := congrArg Prod.snd start
  subst t v
  have run := Subtype.ext returned
  let fit := data.argumentsFit ctl (same.equiv.symm src)
  exact ⟨same.source_seed (data.seed ctl), (same.returned_source_tape (data.seed ctl) mac ctl.val.2.1 src run).symm,
    (congrArg (fun z => ArgumentInput pub mac z.2.1 z.2.2) returned).mpr fit⟩

/-- The typed-task memory seen on the true sparse suffix is the builder's
published image. In particular the writer's fitted sparse source can be
evaluated on this very memory. -/
theorem ArgumentInput.visited_publication (fit : ArgumentInput pub mac s m) (args : Returns arguments pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm args
    readings parts.2.1.val.2.2=fit.tasks.published (readings parts.1.val.2.2) := by
  intro parts
  obtain ⟨_,_,_,run,_,image⟩ := TypedTaskBuilder.program_run pub mac parts.1.val.2.1 parts.1.val.2.2
    fit.tasks fit.frame (fit.fields parts.1) (fit.room parts.1)
  exact (congrArg readings (parts.2.1.property.unique_of_deterministic (by decide) run).2.2).trans image

/-- The sparse launcher selected by the checked local builder on the
attained argument history. -/
noncomputable def ArgumentInput.visitedSource (fit : ArgumentInput pub mac s m) (args : Returns arguments pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm args
    SparseCallInput pub parts.2.1.val.2.2 :=
  fit.sparse _ _ (fit.visited_publication args)

/-- The fragment emitter's fitted layout is exactly the one loaded from
the observed post-report memory. -/
theorem ReportArgumentCut.fragment_fit {actual : Returns prepareCellReports pub mac t v} {src : ReportAssignments ds}
    {q : ReportCursor} {description : ℕ} (cut : ReportArgumentCut actual src q description) :
    (FragmentRows.Layout.fromFrame (pub 0).val (readings actual.val.2.2)).Fits w (readings actual.val.2.2) :=
  cut.argument.fragments.loaded ▸ cut.argument.fragments.fit

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourceReportInputs.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The fitted source tape and sparse inputs on a decoded preparation -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 170000
set_option maxRecDepth 6500

/-- At the inverse of the actual source equivalence the scanner on the
source rows chooses exactly the supplied tape. The fitted argument launcher
starts at this same native report return. -/
theorem PreparationFrame.sourceEquiv_report_cut (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let data := (B raw).localRows checked u
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    Nonempty (ReportArgumentCut v.reports (reports u) data.cursor data.description) := by
  intro full raw a checked data v
  let ctl := (((B raw).paths a).returns.mpr checked.property).some u
  have h := F.sourceEquiv_report_visits fixed S B agree q reports u
  exact ⟨data.observedCut ctl (agree.cells raw checked u) (reports u) v.reports
    (congrArg (fun z => z.1.2) h) (congrArg (fun z => z.2.1) h)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedReportCutBroadcast.lean
section

/-! # The observed report tape after restoring the physical broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge) (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (S : SourceReports ar owners)
    (L : RawBroadcast ar → WireLayout (R+1) r link) (fixed : Block (R+1)) (header : RawBroadcast ar → List Bool)
    (pin : Fin d → Bool)

variable (pub : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Arg → Word w)
    (mac : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Bank w) (mem : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Memory w)

/-- The report scanner and argument launcher of one specified joint return.
All native registers and RAM addresses are obtained by splitting that return. -/
def broadcastReportCutAt (u : Fin (R+1)) {l : ReportLayout} {cells : List (ReportCell l)}
    (rows : ReportAssignments cells) (cursor : ReportCursor) (description : ℕ)
    (full : Σ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c) : Prop :=
  let v := (visitsEquiv id (pub full.1 full.2.1 u) (mac full.1 full.2.1 u) (reg full.1 full.2.1 u)
    (mem full.1 full.2.1 u)).symm (full.2.2 u)
  Nonempty (ReportArgumentCut v.reports rows cursor description)

variable (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (L c.val) ar (decodedBroadcast ar c.val)
      (header c.val) pin (pub c.val) (mac c.val) (reg c.val) (mem c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))

local_atom "joint" => allBroadcastPreparedEquiv G ar owners id S L fixed header pin
  pub mac reg mem allowed checked honest frames builders source


local notation3 (prettyPrint := false) "broadcast(" x ")" => routeBroadcast ar owners (Subtype.val x)

set_option maxHeartbeats 350000
set_option maxRecDepth 7500

/-- Decoding the full broadcast preserves the chronological report return.
The sparse launcher on its output and the chosen source tape are fitted to
that same preparation memory. -/
theorem allBroadcastPreparedEquiv_reportCut
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val)
    (u : Fin (R+1)) :
    let c := routeBroadcast ar owners q.val
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let B := builders c (honest q.val) raw
    let a : Matching ar owners (decodedBroadcast ar c.val) raw.val := ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    let checkedRows : Subtype B.pins := ⟨a,((source c (honest q.val)).pins raw a).mpr q.property⟩
    let data := B.localRows checkedRows u
    broadcastReportCutAt ar id L header pub mac reg mem u (reports u) data.cursor data.description
      ((joint).symm ⟨q,reports⟩) := by
  intro c raw B a checkedRows data
  let observed := broadcastReportCutAt ar id L header pub mac reg mem u (reports u) data.cursor data.description
  change observed ((joint).symm ⟨q,reports⟩)
  apply (congrArg observed (allBroadcastPreparedEquiv_restored G ar owners id S L fixed header pin pub mac reg mem
    allowed checked honest frames builders source q reports)).mpr
  have sourceCut := PreparationFrame.sourceEquiv_report_cut (G:=G) (L:=L (broadcast(q)).val) (ar:=ar) (decl:=decodedBroadcast ar (broadcast(q)).val)
    (header:=header (broadcast(q)).val) (pin:=pin) (pub:=pub (broadcast(q)).val) (mac:=mac (broadcast(q)).val) (reg:=reg (broadcast(q)).val) (mem:=mem (broadcast(q)).val)
    (id:=id) (owners:=owners) fixed S (frames (broadcast(q)) (honest q.val)) (builders (broadcast(q)) (honest q.val)) (source (broadcast(q)) (honest q.val))
    ⟨⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩,q.property⟩ reports u
  dsimp only at sourceCut
  dsimp only [observed,broadcastReportCutAt]
  dsimp only [data,checkedRows,a,B,raw,c] at sourceCut ⊢
  exact sourceCut

/-- Both the initial cursor and the source-description width can be retained
with the fitted inputs when the control frame will subsequently supply their
physical addresses. -/
theorem allBroadcastPreparedEquiv_exists_reportCut
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v})
    (reports : S.actual q.val) (u : Fin (R+1)) :
    ∃ cur desc, broadcastReportCutAt ar id L header pub mac reg mem u (reports u) cur desc
      ((joint).symm ⟨q,reports⟩) :=
  ⟨_,_,allBroadcastPreparedEquiv_reportCut G ar owners id S L fixed header pin pub mac reg mem
    allowed checked honest frames builders source q reports u⟩


end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReceivedReportUseReadback.lean
section

/-! # The checked source bundles on the actual all-team report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports Packing.BottomReports Packing.BundleDirectory CellSparse
open OAI.Computability.BorderVNP.DiagonalTallyCellReports (tapeCells_get)

variable {T C n w : ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)

/-- The count and use stream at a published global ordinal begins after every
earlier cell of its team. The same formula applies to each proposed report tape. -/
theorem reportedWithTape_at (t : Fin T) (i : Fin (R.cells t).length) :
    R.reportedWithTape tape start (R.order ⟨t,i⟩) =
      ((R.cells t).get i).withTape (tape t) (start t+(((R.cells t).take i.val).map ReportCell.tailWidth).sum) := by
  let get (j : (t : Fin T) × Fin (R.cells t).length) := (tapeCells (tape j.1) (start j.1) (R.cells j.1)).get
    (Fin.cast (tapeCells_length ..).symm j.2)
  exact (congrArg get (R.order.symm_apply_apply ⟨t,i⟩)).trans (tapeCells_get (tape t) (start t) (R.cells t) i)

variable (assigned : ((t : Fin T) × Fin (R.cells t).length) → AssignedCell l)
    (same : ∀ j,(assigned j).report=(R.cells j.1).get j.2)
    (passes : ∀ j,(assigned j).Passing w n)
    (returns : ∀ j, ∃ ret, (assigned j).Returns w n (R.reportedWithTape tape start (R.order j)) ret)
    {J : ℕ} (host : Fin J → Fin C) (bundles : Fin J → Bundle) (body : Fin J → List Factor)
    (before : Fin J → ℕ → Bool)
    (placed : ∀ j, (assigned j).bundles=(sourceRows host (R.order j).val).map bundles)
    (published : ∀ j,(assigned j).report.bundles=(sourceRows host (R.order j).val).map fun t =>
        physicalBundle (bundles t).header (body t) (bundles t).factors (before t))

/-- The source's chosen private bank is the one of its actual final host. -/
def reportSourceBank (j : Fin J) : ℕ → Bool :=
  lookup (assigned (R.order.symm (host j))).pre

include same passes returns placed published in
/-- Every returned native report lists exactly the source bundles of its
global cell, in their stable order and with flags read from the actual private
assignments. In particular the result is independent of the initial placeholder
values in the immutable source directory. -/
theorem reportedWithTape_bundles (c : Fin C) :
    (R.reportedWithTape tape start c).bundles = (sourceRows host c.val).map fun t =>
      physicalBundle (bundles t).header (body t) (bundles t).factors (R.reportSourceBank assigned host t) := by
  obtain ⟨j,rfl⟩ := R.order.surjective c
  let offset := start j.1+(((R.cells j.1).take j.2.val).map ReportCell.tailWidth).sum
  have row : R.reportedWithTape tape start (R.order j)=(assigned j).report.withTape (tape j.1) offset := by
    rw [same]
    exact R.reportedWithTape_at tape start j.1 j.2
  obtain ⟨ret,run⟩ := returns j
  rw [row] at run ⊢
  have phys := (assigned j).returned_bundles (passes j) (sourceRows host (R.order j).val)
    bundles body before (placed j) (published j) (tape j.1) offset ret run
  refine phys.trans (List.map_congr_left fun t ht => ?_)
  have owner : host t=R.order j := Fin.ext (mem_sourceRows.mp ht)
  simp only [reportSourceBank,owner,Equiv.symm_apply_apply]

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalWiredReturnedReportRows.lean
section

/-! # The checked retained source bundles of the prewired named verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports Inherited
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies : ℕ} (slot base : Fin N → ℕ)

attribute [local instance] reportDeckEq
variable {l : ReportLayout} {C T w n₀ : ℕ} (rows : ReceivedRows (fun _ : Fin T => l) C)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
    (assigned : ((t : Fin T) × Fin (rows.cells t).length) → AssignedCell l)
    (same : ∀ j,(assigned j).report=(rows.cells j.1).get j.2) (passes : ∀ j,(assigned j).Passing w n₀)
    (returns : ∀ j, ∃ ret,(assigned j).Returns w n₀ (rows.reportedWithTape tape start (rows.order j)) ret)
    (home : Fin N → Fin C) (prior : Fin N → ℕ → Bool)
local_atom "cores" => fun i => W.seedCoreBundle position code sites edges ports
  (origin i).2 (slot i) (base i) copies
local_atom "payloads" => fun i => W.seedStored position code sites edges ports channels groups (origin i).2

include same passes returns in
/-- For any returned report tape, the complete chronological source list
used by the numbered operand theorem is the actual retained bundle array
read on those same private bits. It carries the original stable source ordinals. -/
theorem returned_seed_rows
    (inventory : ∀ j,(assigned j).bundles=(BundleDirectory.sourceRows home (rows.order j).val).map cores)
    (stored : ∀ j,(assigned j).report.bundles=(BundleDirectory.sourceRows home (rows.order j).val).map
      (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base prior))
    (c : Fin C) :
    (rows.reportedWithTape tape start c).bundles=(BundleDirectory.sourceRows home c.val).map
      (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base
        (rows.reportSourceBank assigned home)) :=
  rows.reportedWithTape_bundles tape start assigned same passes returns home cores payloads prior inventory stored c

end Packing.DeckGrid.WiredWitness

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellSparse DiagonalTallyCellReports
open scoped Classical
variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local_atom "key" => (fun v => (cell v).val)
local_atom "progs" => (fun v => (state v).program)
local_atom "size" => placedSize N state
local notation3 (prettyPrint := false) "guessed" c => privateWires N cell size c (raw c)
local notation3 (prettyPrint := false) "staged" c => privateStaging N cell size c (raw c)
local notation3 (prettyPrint := false) "supplied" c => pathSupply N cell edgeID portID owners slot ports q c
local notation3 (prettyPrint := false) "originalBank" c => bank N cell c size (guessed c) (staged c) (supplied c)


/-- The bank in which the reported seed uses are looked up is exactly the
received private staging, wire, and supplied endpoint vector of the seed's
current host cell on this same complete routed assignment. -/
theorem sourceBank_assignedAt {J : ℕ} (home : Fin J → Fin C) (j : Fin J) :
    R.reportSourceBank (fun i => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2) home j =
      lookup (originalBank (home j)) := by
  let i := R.order.symm (home j)
  have read := R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2
  have hc : R.order i=home j := R.order.apply_symm_apply _
  refine congrArg lookup (read.trans ?_)
  exact congrArg (fun c => originalBank c) hc

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReceivedReportGuard.lean
section

/-! # The initial source guard and bit extent of an actual received cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellSparse DiagonalTallyCellReports
open scoped Classical

variable {D n d blocks b h K R symbols w order : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
  {N : Network D P bits} (B : CoreDirectory N n d blocks b h K R) {chart : Fin (R+1) → ReportLayout}
  (rc : ReceivedRows chart B.cells) {l : ReportLayout} (rows : ReceivedRows (fun _ : Fin (R+1) => l) B.cells)
  (pin : Ports bits) (bundles : Fin B.cells → List Bundle)
  (v : B.Route symbols × B.Bank)

local_atom "assigned" => rc.assignedAt N B.cell B.siteID B.edgeID B.portID B.programs
  B.owners B.slot pin B.owner bundles v.1.val v.2

/-- Every passing received cell satisfies its original guard on the actual private
bank. Together with both routed endpoint checks this gives the source guard. -/
theorem CoreDirectory.guard_of_received_passing
    (pass : ∀ j : (t : Fin (R+1)) × Fin (rc.cells t).length, (assigned j.1 j.2).Passing w order) :
    B.Guard pin v := by
  apply (B.guard_iff_received pin B.owner B.owner_site v (rc.countReports N B.cell B.programs)).mpr
  refine ⟨(routedPins_iff N B.cell B.edgeID B.programs B.owners B.slot v.1.val v.2).mp v.1.property,?_⟩
  intro c
  obtain ⟨j,rfl⟩ := rc.order.surjective c
  obtain ⟨t,i⟩ := j
  refine ⟨(assigned t i).observations,?_⟩
  have observed := (pass ⟨t,i⟩).seen []
  simp only [List.append_nil] at observed
  rw [rc.assignedAt_directory,rc.assignedAt_pre] at observed
  exact observed

/-- The private and supplied widths stored in the published row account for the
entire pre-report bit vector, including the immutable staging words. -/
theorem CoreDirectory.received_extent (t : Fin (R+1)) (i : Fin (rc.cells t).length)
    (widths : let c := (rc.order ⟨t,i⟩).val
      let row := (rc.cells t).get i
      row.supplied = suppliedSize N (fun x => (B.cell x).val) c ∧
        row.privateWires = guessedSize N (fun x => (B.cell x).val) c +
          siteSize N (fun x => (B.cell x).val) c (placedSize N B.programs)) :
    ((rc.cells t).get i).privateWires+((rc.cells t).get i).supplied =
      (assigned t i).privateWires+(assigned t i).boundary.length := by
  rw [widths.1,widths.2]
  simp only [ReceivedRows.assignedAt, FinalCell.assignedReport, FinalCell.privateBits, List.length_ofFn]

open Site.Programs Diagonal.CellEntries

/-- On the passing received rows, the native staged bank itself supplies
the complete path guards for the given model of its site programs. -/
theorem CoreDirectory.corePassed_of_received {J Param Gadget : Type} (host : J ↪ N.Site) (slabs : J → Slab)
    (mult : J → ℕ) (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N B.edgeID B.portID B.programs (tags z) number
      (carryPred host (birthPredicate slabs mult z)))
    (birthLocal : ∀ x, (B.programs x).birth.Local) (schema : ∀ x, (B.programs x).program.Schema)
    (relative : ∀ x, (B.programs x).program.RelativeBoxes)
    (pass : ∀ j : (t : Fin (R+1)) × Fin (rc.cells t).length, (assigned j.1 j.2).Passing w order) :
    CorePassed N B.cell B.siteID B.edgeID B.portID B.programs host slabs mult widths
      B.owners B.slot pin number tags model v.1.val v.2 := by
  exact (guardedCores_iff N B.cell B.siteID B.edgeID B.portID B.programs host slabs mult widths B.owners
    B.slot pin number tags model B.owner (fun _ => []) B.owner_site birthLocal schema relative v.1.val v.2).mp
    (B.guard_of_received_passing rc pin bundles v pass)

section CommonChart

local_atom "sourceAt" => rows.assignedAt N B.cell B.siteID B.edgeID B.portID B.programs
  B.owners B.slot pin B.owner bundles v.1.val v.2
local_atom "originalSize" => placedSize N B.programs
local notation3 (prettyPrint := false) "originalBank" c => bank N B.cell c originalSize
  (privateWires N B.cell originalSize c (v.2 c)) (privateStaging N B.cell originalSize c (v.2 c))
  (pathSupply N B.cell B.edgeID B.portID B.owners B.slot pin v.1.val c)

/-- Loading the report tape preserves every private and supplied bit extent
at the exact global numeral of its published team-local row. -/
theorem CoreDirectory.returnedBank_extent
    (tape : Fin (R+1) → ℕ → Bool) (start : Fin (R+1) → ℕ)
    (extent : ∀ j : (t : Fin (R+1)) × Fin (rows.cells t).length,
      ((rows.cells j.1).get j.2).privateWires+((rows.cells j.1).get j.2).supplied =
        (sourceAt j.1 j.2).privateWires+(sourceAt j.1 j.2).boundary.length) (c : Fin B.cells) :
    (originalBank c).length = (rows.reportedWithTape tape start c).privateWires +
      (rows.reportedWithTape tape start c).supplied := by
  obtain ⟨⟨t,i⟩,rfl⟩ := rows.order.surjective c
  have pre := rows.assignedAt_pre N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot
    pin B.owner bundles v.1.val v.2 t i
  rw [←pre, rows.reportedWithTape_at]
  have len : (sourceAt t i).pre.length=(sourceAt t i).privateWires+(sourceAt t i).boundary.length := by
    simp only [AssignedCell.pre,List.length_append,List.length_ofFn]
  exact len.trans (extent ⟨t,i⟩).symm

end CommonChart

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedBankReportInputs.lean
section

/-! # Native report preparation on the returned bundle bank and digit function -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator.SignedPrep TypedTaskBuilder DiagonalTallyAllocation
open Packing.BundleDirectory Packing.BottomReports

variable (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (layout : ReportLayout)
    (host : Fin d.bundles → Fin d.cells) (initial : ℕ → ℕ)

local notation3 (prettyPrint := false) "cells(" bundle "," digit ")" =>
  directoryCells d rows layout host bundle (grouped d host bundle initial) digit

/-- Stable grouping and the six native row fields are independent of the
sampled use bits and gadget digits, even on the original grouping memory. -/
theorem returnedBank_same_reports (before after : Fin d.bundles → ReportBundle)
    (first next : ℕ → Fin layout.gadgets → Fin layout.countWidth → Bool)
    (saved : ∀ j, SameBundleSource (before j) (after j)) :
    SameReportCells (cells(before,first)) (cells(after,next)) := by
  have headers : (fun j => (before j).header)=(fun j => (after j).header) := funext fun j => (saved j).header
  have held : grouped d host before initial=grouped d host after initial := by
    unfold grouped
    rw [headers]
  have columns : SameCellColumns rows rows (grouped d host before initial) (grouped d host after initial) := by
    rw [held]
    exact ⟨rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  exact directoryCells_same_reports d d rows rows host host before after _ _ first next rfl columns rfl
    (fun _ => rfl) saved

/-- The original seed and report allocation also prepare the actual returned
bundle bank and proposed gadget values in the very same control memory. -/
theorem prepared_on_returned_bank {w : ℕ} {pub : Arg → Word w} {mem : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {cursor : ReportCursor}
    {description : ℕ} (before after : Fin d.bundles → ReportBundle)
    (first next : ℕ → Fin layout.gadgets → Fin layout.countWidth → Bool)
    (saved : ∀ j, SameBundleSource (before j) (after j))
    (prepared : PreparedReportInput pub mem (cells(before,first)) cursor description ∧
      ReportAllocation pre post banks layout (cells(before,first)) cursor) :
    PreparedReportInput pub mem (cells(after,next)) cursor description ∧
      ReportAllocation pre post banks layout (cells(after,next)) cursor := by
  have same := returnedBank_same_reports d rows layout host initial before after first next saved
  exact ⟨same.source_seed prepared.1,same.source_allocation prepared.2⟩

/-- Restoring another source bank in a physical bottom bundle preserves its
actual original header, opaque body and marked source positions. -/
theorem physicalBundle_same_source (hdr : BundleHeader) (body original : List CellSparse.Factor) (a b : ℕ → Bool) :
    SameBundleSource (physicalBundle hdr body original a) (physicalBundle hdr body original b) :=
  ⟨rfl,rfl,rfl⟩

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedProposalGeometry.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Original cell coordinates of every proposed signed report on the routed word packet -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM Crossing CellDispatch CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory
open scoped Classical

variable {R J : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin ar.cells) (bodies : Fin J → ReportBundle)
    (supplied wires : ℕ → ℕ) (q : Routed (b:=ar.b) (s:=ar.s) owners)
local_atom "routed" => routedReceivedRows ar owners label charts home bodies supplied wires q
local_atom "own" => fun c => owners q.1 (label c (chosen ar.b ar.s q.1))
local_atom "bank" => fun c => ar.cellBank+c*ar.cellStride

/-- Choosing any report count or use-bit tape retains its original global
number, external address and width of the supplied part of that cell. -/
theorem routedProposedCoordinates (u : Fin (R+1)) (rows : ReportAssignments ((routed).cells u))
    (i : Fin ((routed).cells u).length) :
    let r := rows.val.get (Fin.cast rows.length.symm i)
    let c := (routed).order ⟨u,i⟩
    r.number=c.val ∧ r.external=ar.cellBank+c.val*ar.cellStride ∧ r.supplied=supplied c.val := by
  intro r c
  let fields (row : ReportCell (charts u)) := (row.number,row.external,row.supplied)
  have captured := congrArg fields (rows.row_eq i)
  have fixed := congrArg fields (routedReceivedRow ar owners label charts home bodies supplied wires q u i)
  have eq : fields r=(c.val,ar.cellBank+c.val*ar.cellStride,supplied c.val) := captured.trans fixed
  exact ⟨congrArg Prod.fst eq,congrArg (fun x => x.2.1) eq,congrArg (fun x => x.2.2) eq⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.RoutingISAScheduleClockMergeRanges
import OAI.Computability.BorderVNP.CellPacketGeometryBoundaries
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.PackedReportPrivateWords
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport
import OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
import OAI.Computability.BorderVNP.DiagonalFrozenSignedTask
import OAI.Computability.BorderVNP.DiagonalDemandFreeOwner
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockMergeRangesGeometry.lean
section

/-! # Public and original chunk intervals in the supplemental allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacket.Supplement
open DiagonalTallyCellReports CellPacketGeometry

private theorem chunk_intervals {Site : Type} (slot : Site → ℕ) (width : ℕ) (fs : Site → List Factor)
    (parts : List (Source.Part Site)) (base lo hi stop : ℕ)
    (publicEnd : base+(parts.flatMap Part.publicBuffer).length ≤ lo)
    (original : ∀ j, Part.original j ∈ parts → hi ≤ slot j ∧ slot j+width+(boxBody (fs j)).length ≤ stop) :
    ∀ c ∈ chunks slot width fs base parts, c.endSource ≤ lo ∨ hi ≤ c.base ∧ c.endSource ≤ stop := by
  induction parts generalizing base with
  | nil => simp [chunks]
  | cons h ps ih =>
    cases h with
    | publicWords xs =>
      simp only [List.flatMap_cons,Part.publicBuffer,List.length_append] at publicEnd
      intro c member
      obtain rfl | rest := List.mem_cons.mp member
      · exact .inl (by change base+xs.length ≤ lo; omega)
      · exact ih (base+xs.length) (by omega) (fun j h => original j (List.mem_cons_of_mem _ h)) c rest
    | original j =>
      simp only [List.flatMap_cons,Part.publicBuffer,List.nil_append] at publicEnd
      intro c member
      obtain rfl | rest := List.mem_cons.mp member
      · exact .inr (original j List.mem_cons_self)
      · exact ih base publicEnd (fun j h => original j (List.mem_cons_of_mem _ h)) c rest

/-- The actual fixed-width public section, private site slots, and reserved
supplemental stride determine every chunk interval needed by the merge. -/
theorem MergeSections.of_public_private {Site : Type} (l : CellControlRows.Layout) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (description : ℕ)
    (publicEnd : ∀ c < l.cells, (p c).publicBase+((p c).parts.flatMap Part.publicBuffer).length ≤ l.sorted)
    (geometryBase : ∀ c < l.cells, geom c=(p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length)
    (slots : ∀ c < l.cells, ∀ j, Sum.inr j ∈ (p c).boxes → l.sorted+l.padded ≤ (p c).slot j ∧
      (p c).slot j+description ≤ l.supplemental ∧ (p c).headerWidth+(boxBody ((p c).factors j)).length ≤ description)
    (supplement : ∀ c < l.cells, ((extra c).flatMap record).length ≤ l.stride) :
    MergeSections l p geom extra := by
  have whole (c : ℕ) : (p c).parts=prefixParts (p c)++[.publicWords (fieldList record (p c).rows++fieldList vector (p c).reports)] := rfl
  have endAt (c : ℕ) (hc : c<l.cells) := publicEnd c hc
  simp only [whole,List.flatMap_append,List.flatMap_singleton,Part.publicBuffer,List.length_append,fieldList,List.length_cons] at endAt
  constructor
  · intro c hc
    apply chunk_intervals _ _ _ _ _ _ _ _ (by have h := endAt c hc; omega)
    intro j member
    have site : Sum.inr j ∈ (p c).boxes := by
      obtain h | h := List.mem_cons.mp member
      · contradiction
      · obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
        cases b with
        | inl fs => contradiction
        | inr k => cases eq; exact hb
    obtain ⟨lo,hi,fit⟩ := slots c hc j site
    exact ⟨lo,by omega⟩
  · intro c hc
    rw [geometryBase c hc]
    simp only [fieldList,List.length_cons]
    have h := endAt c hc
    omega
  · exact supplement

/-- The actual public inverse ranks put the complete ordinary words of
every cell before the descriptor bank, including its report-address suffix. -/
theorem publicSection_end {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
    {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ} {fit : C+D.words.length+C ≤ 2^p}
    {space : C+(Schema.coords (D.referenceRows pin).length).length+C ≤ 2^d} {π : Equiv.Perm (Fin (2^p))}
    (buf : Schema.Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π) (c : Fin C) :
    let r := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    r.1+((plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap Part.publicBuffer).length ≤
      descriptorBank dest p := by
  intro r
  rw [←(buf.publicWords c).1]
  change dest+mem (dest+(2^p+(Markers.start fit c).val))+1+
    (mem (dest+(2^p+(Markers.stop fit c).val))-mem (dest+(2^p+(Markers.start fit c).val))-1) ≤ dest+(2^p+2^p)
  rw [buf.positions,buf.positions]
  have a := (π.symm (Markers.start fit c)).isLt
  have b := (π.symm (Markers.stop fit c)).isLt
  omega

/-- Obtain the public and opaque source intervals directly from the reconstructed
cell buffers, the actual received site slots, and the report stride. -/
theorem MergeSections.of_buffers {C bits d H dest description : ℕ} {S Orig E : Type}
    {D : SiteWords.Directory S Orig C} {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
    {fit : C+D.words.length+C ≤ 2^bits} {space : C+(Schema.coords (D.referenceRows pin).length).length+C ≤ 2^d}
    {π : Equiv.Perm (Fin (2^bits))}
    (buf : Schema.Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π)
    (l : CellControlRows.Layout) (p : ℕ → Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (cells : l.cells=C) (sorted : l.sorted=descriptorBank dest bits)
    (bases : ∀ c : Fin C, (p c.val).publicBase=(sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)).1)
    (parts : ∀ c : Fin C, (p c.val).parts=plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c))
    (geometry : ∀ c < l.cells, geom c=(p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length)
    (slots : ∀ c < l.cells, ∀ j, Sum.inr j ∈ (p c).boxes → l.sorted+l.padded ≤ (p c).slot j ∧
      (p c).slot j+description ≤ l.supplemental ∧ (p c).headerWidth+(boxBody ((p c).factors j)).length ≤ description)
    (supplement : ∀ c < l.cells, ((extra c).flatMap record).length ≤ l.stride) : MergeSections l p geom extra := by
  apply MergeSections.of_public_private l p geom extra description _ geometry slots supplement
  intro c hc
  let i : Fin C := ⟨c,hc.trans_eq cells⟩
  rw [bases i,parts i,sorted]
  exact publicSection_end buf i

/-- The signed arena locates the typed task table above the report partition,
and the actual descriptor bank ends before the receiving cube cells. -/
theorem MergeArena.of_signed_layout (l : CellControlRows.Layout) (a : SignedTaskArena.Layout) (team frame offsets ctl : ℕ)
    (tasks : l.toLayout=a.tasks team frame offsets ctl) (cells : l.cells≤a.before.bound.cells)
    (sort : l.sorted+l.padded ≤ a.cube.cellBank) (supplement : l.supplemental=a.before.supplement)
    (stride : l.stride=a.before.bound.supplementStride) (counters : l.counters=a.before.counters)
    (merged : l.merged=a.before.merged) (four : l.four=a.before.four) : MergeArena l := by
  apply MergeArena.of_before l a.before cells supplement stride counters merged four
  · apply sort.trans
    apply (show a.cube.cellBank ≤ a.cube.stop from Nat.le_add_right ..).trans
    apply le_trans _ a.constants_le_before
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
    omega
  · rw [tasks]
    exact Nat.le_add_right ..

/-- The allocation for this emitted report bounds the actual supplemental
records in its cell's reservation for every choice of the local cursor. -/
theorem allocated_binding_stride {pre : DiagonalTallyAllocation.BeforeTasks} {post : DiagonalTallyAllocation.AfterTasks}
    {banks : CellBanks.Layout} {rl : ReportLayout} {cs : List (ReportCell rl)} {q : ReportCursor}
    (allocation : ReportAllocation pre post banks rl cs q) (c : ReportCell rl) (hc : c∈cs) (cursor : LocalReportCursor) :
    ((bindingRows c.bundles cursor).flatMap record).length ≤ pre.bound.supplementStride := by
  rw [binding_words]
  exact allocation.supplements c hc

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPublishedSections.lean
section

/-! # Sizes and absolute source intervals for the emitted history packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing.Inherited.FrozenTape CellSparse.Packet CellPacketGeometry.SiteWords
open scoped BigOperators Classical

/-- The source charge includes the padded roster (with its unused marker),
the complete lengths of both row banks, and both words of every typed
report length. The actual segmented count scan consequently fits its native
word for every receiver and for the spare. -/
theorem terminal_source_counts {R B U V E Orig : Type} [Fintype E] {a C w : ℕ}
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (rep : Fin (C+1) → List (List E))
    (room : sourceVolume S L boxes rep < 2^w) :
    (roster a S L).length < 2^w ∧ S.rows.length+L.rows.length < 2^w ∧
      (∑ i, (boxes i).length) < 2^w ∧
      (∀ c, (rep c).length < 2^w) ∧ (∀ c v, v ∈ rep c → v.length < 2^w) := by
  have rowLength (rs : List (List E)) : rs.length ≤ (rs.map (fun r => 1+r.length)).sum := by
    induction rs with
    | nil => rfl
    | cons s ss ih => simp only [List.map_cons,List.length_cons,List.sum_cons]; omega
  have vectorLength (rs : List (List E)) (r : List E) (mem : r ∈ rs) : r.length ≤ (rs.map (fun v => 1+v.length)).sum := by
    induction rs with
    | nil => cases mem
    | cons s ss ih =>
      rcases List.mem_cons.mp mem with rfl | h
      · simp only [List.map_cons,List.sum_cons]; omega
      · exact (ih h).trans (Nat.le_add_left _ _)
  have forCell (c : Fin (C+1)) : (1+((rep c).map (fun r => 1+r.length)).sum) ≤
      ∑ j, (1+((rep j).map (fun r => 1+r.length)).sum) :=
    Finset.single_le_sum (f:=fun j => 1+((rep j).map (fun r => 1+r.length)).sum)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  unfold sourceVolume at room
  simp only [roster,List.length_append,List.length_map,List.length_finRange,List.length_cons,List.length_nil]
  exact ⟨by omega,by omega,by omega,fun c => by have := forCell c; have := rowLength (rep c); omega,
    fun c v hv => by have := forCell c; have := vectorLength (rep c) v hv; omega⟩

end CellPacketGeometry.History

namespace CellPacketGeometry.History.Native

open CellSparse Packet Packet.Source RoutingISA RoutingISA.Evaluator RoutingISA.CellPacket GeometryFrameEncoding
open scoped Classical

/-- On the actual public permutation the source words of the real cell have
the advertised contiguous RAM interval. Every location the compactor reads
is above both changed frame/control words and below the descriptor sort. -/
theorem Published.ordinary_region {S Orig E : Type} {C p d ctl H frame : ℕ}
    {G : SiteWords.Directory S Orig (C+1)} {ptr : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
    (out : Published G p d (ctl+37) H ptr arg mem) (order : frame+112 ≤ ctl) (c : Fin C) :
    let words := (plan (G.privateWires c.castSucc) (G.cellBoxes c.castSucc) (G.cellRecords c.castSucc)
      (G.reports c.castSucc)).flatMap Part.publicBuffer
    ∃ hf : C+1+G.words.length+(C+1) ≤ 2^p,
      let reg := sectionRange mem (ctl+37) (Markers.start hf c.castSucc) (Markers.stop hf c.castSucc)
      reg.2=words.length ∧ WordsAt mem reg.1 words ∧ reg.1+words.length ≤ descriptorBank (ctl+37) p ∧
        ∀ addr ≥ reg.1, addr ≠ frame+90 ∧ addr ≠ ctl+29 := by
  intro words
  obtain ⟨hf,hs,π,buf⟩ := out
  refine ⟨hf,?_⟩
  intro reg
  have raw := buf.publicWords c.castSucc
  exact ⟨raw.1,raw.2,ScheduleClock.publicSection_end buf c.castSucc,fun addr bound => by
    change ctl+37+_+1 ≤ addr at bound
    omega⟩

end CellPacketGeometry.History.Native

namespace PackedHistoryCircuit.Retained

open CellPacketGeometry Packing.RoutingOutputs GeometryAdvice

/-- Word representability of the actual two packet sorts from the charged
native allocation. The extent used here includes the routing rows, private
views, and every real scalar control before the packet. -/
theorem packet_allocation_room (fresh reserve gates edges cells original live controls p d field w : ℕ) :
    let outputs := edges*3+(count edges cells original live+((cells+(original+cells))+(controls+Total p d)))
    let dest := Allocation.dest fresh reserve gates outputs field
    let start := packetBase dest edges cells original live controls
    Allocation.stop fresh reserve gates outputs field w < 2^w →
      start+2^p < 2^w ∧ 2^d ≤ 2^w ∧ start+Total p d < 2^w := by
  intro outputs dest start stop
  have limit : dest+outputs < 2^w := by
    change dest+outputs+_+_ < _ at stop
    omega
  have span : start + Total p d = dest+outputs := by
    dsimp only [start,outputs,packetBase,controlsBase,bases,count]
    omega
  change start+2^p < _ ∧ 2^d ≤ _ ∧ start+((2^p+2^p)+(2^d+2^d)) < _
  change start+((2^p+2^p)+(2^d+2^d))=dest+outputs at span
  have publicPositive : 0 < (2:ℕ)^p := by positivity
  have descriptorPositive : 0 < (2:ℕ)^d := by positivity
  omega

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedBundleBankRoom.lean
section

/-! # The two original-bundle banks following the selected signed cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open CellPacketGeometry Packing.RoutingOutputs GeometryAdvice TerminalCells

/-- The original-bundle payloads and their inverse ranks begin after every
word of the signed cell packet. The next arena can start at the real geometry
allocation's stop. This bounds all three sort regions at the same word
width used by the actual output instruction. -/
theorem signed_bundle_bank_room (fresh reserve gates cables cells originals live p d depth field w : ℕ) :
    let ordinary := signedGridOutputCount cables cells originals live 37 (Total p d)
    let outputs := ordinary+(2^depth+2^depth)
    let dest := Allocation.dest fresh reserve gates outputs field
    let ctrl := controlsBase dest cables cells originals live
    let start := packetBase dest cables cells originals live 37
    let payload := start+Total p d
    let inverse := payload+2^depth
    let next := Allocation.stop fresh reserve gates outputs field w
    next < 2^w →
      start=ctrl+37 ∧ payload=dest+ordinary ∧ inverse+2^depth=dest+outputs ∧
      ctrl+37 ≤ next ∧ payload+2^depth ≤ next ∧ inverse+2^depth ≤ next ∧
      start+2^p < 2^w ∧ 2^d ≤ 2^w ∧ start+Total p d < 2^w ∧ 2^depth ≤ 2^w := by
  intro ordinary outputs dest ctrl start payload inverse next fit
  have last : dest+outputs ≤ next := by
    change dest+outputs ≤ dest+outputs+_+_
    omega
  have packet : payload=dest+ordinary := by
    dsimp only [payload,start,ordinary,signedGridOutputCount,packetBase,controlsBase,bases,count]
    omega
  have endBanks : inverse+2^depth=dest+outputs := by dsimp only [inverse,outputs]; omega
  have positive : 0<(2:ℕ)^depth := by positivity
  have pubPositive : 0<(2:ℕ)^p := by positivity
  have descPositive : 0<(2:ℕ)^d := by positivity
  have ranks : inverse=payload+2^depth := rfl
  have total : start+((2^p+2^p)+(2^d+2^d))=payload := rfl
  have history : start=ctrl+37 := rfl
  omega

open RoutingISA.SignedTaskArena

/-- The real output offsets fill the open cell scanner's entire address
rectangle, including both original-bundle banks. Its only later allocation
bound is the task's own end, supplied by the selected signed task range. -/
theorem openRoom_of_appended_banks (t : Layout)
    (frame fresh reserve gates originals live p d depth field w chunks : ℕ) :
    let ordinary := signedGridOutputCount t.cube.cables t.cube.cells originals live 37 (Total p d)
    let outputs := ordinary+(2^depth+2^depth)
    let dest := Allocation.dest fresh reserve gates outputs field
    let ptr := bases dest t.cube.cables t.cube.cells originals
    let ctrl := controlsBase dest t.cube.cables t.cube.cells originals live
    let start := packetBase dest t.cube.cables t.cube.cells originals live 37
    let dirs := GeometryDirectories.published start p d (t.cube.cells+1) chunks ctrl (Total p d) depth
    let next := Allocation.stop fresh reserve gates outputs field w
    frame+112 ≤ fresh → t.cube.header.header = next → next<2^w →
      t.p.bundlePayload = dirs.bundlePayload → t.p.bundleInverse = dirs.bundleInverse →
      t.cube.cells+6*originals+t.cube.cells ≤ 2^depth → t.cube.cells ≤ t.p.report.cells →
      originals ≤ t.p.report.bundles → t.before.limit < 2^w →
      t.OpenRoom frame ptr.ends ctrl ptr.livePairs live originals (2^depth) w := by
  intro ordinary outputs dest ptr ctrl start dirs next low head stop first second markers cells bundles top
  have room := signed_bundle_bank_room fresh reserve gates t.cube.cables t.cube.cells originals live p d depth field w stop
  have after : fresh ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have address : ctrl+37 ≤ t.cube.header.header := head.symm ▸ room.2.2.2.1
  have host : t.cube.header.header ≤ t.cube.hostDirectory := by
    obtain ⟨_,_,_,_,_,_,_,_⟩ := t.cube.writer_order
    omega
  have crop : dest ≤ ptr.ends ∧ ptr.ends+2*t.cube.cables+t.cube.cells ≤ ctrl ∧
      dest ≤ ptr.livePairs ∧ ptr.livePairs+2*live+t.cube.cells ≤ ctrl := by
    dsimp only [ctrl,ptr,controlsBase,bases]
    omega
  have bank := t.open_table_order.1
  have lower := low.trans after
  have roomP : t.p.bundlePayload+2^depth ≤ t.cube.header.header := by
    rw [first,head]
    exact room.2.2.2.2.1
  have roomI : t.p.bundleInverse+2^depth ≤ t.cube.header.header := by
    rw [second,head]
    exact room.2.2.2.2.2.1
  exact ⟨by omega,by omega,by omega,by omega,by omega,address,roomP,roomI,markers,cells,bundles,top⟩

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenPacketDirectories.lean
section

/-! # Fixed descriptor and original-bundle addresses of the signed geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}
variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))

/-- The native descriptor range uses the static number of chunk labels.
Every possible geometry, field assignment and anchored row order has exactly
this many reference rows, including the real spare-cell reservations. -/
theorem directory_reference_count (args : E → ℕ) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (off box : Fin a → ℕ)
    (ptr : Orig → (template S L boxes sh lh priv rep).Fields) :
    ((directory S L boxes sh lh priv rep args x y cells off box).referenceRows ptr).length =
      (template S L boxes sh lh priv rep).chunkLabels.length := by
  let T := template S L boxes sh lh priv rep
  let labels := cellOf S L x y cells
  let words := fun i => scalarArgs (cap := cap) S L x y off box ((roster a S L).get i)
  let G := T.directory labels args words
  have h := (T.chunkLabels_eval labels args words ptr).trans ((G.regroup_owners (anchor S L x y) ptr).symm)
  simpa only [directory,G,T,labels,words,List.length_map] using (congrArg List.length h).symm

end CellPacketGeometry.History

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open CellPacketGeometry LiveWords RoutingISA.SignedTaskArena Packing.RoutingOutputs GeometryAdvice
open Retained

variable {E I Orig : Type} {slots cells : ℕ} (tpl : Template E I Orig slots (cells+1))
    (origin cables originals live bundleBits : ℕ)

/-- The fixed native directory of the two signed geometry sorts and both
appended bundle banks. The descriptor stream includes its spare receiver.
The 37 controls and the six-word bundle reader count the real receivers. -/
def frozenPacketDirectories : GeometryDirectories :=
  GeometryDirectories.published (packetBase origin cables cells originals live 37)
    tpl.publicDepth tpl.chunkDepth (cells+1) tpl.chunkLabels.length
    (controlsBase origin cables cells originals live) (Total tpl.publicDepth tpl.chunkDepth) bundleBits

local notation3 (prettyPrint := false) "dirs" => frozenPacketDirectories tpl origin cables originals live bundleBits
local notation "start" => packetBase origin cables cells originals live 37
local notation3 (prettyPrint := false) "ordinary" =>
  TerminalCells.signedGridOutputCount cables cells originals live 37 (Total tpl.publicDepth tpl.chunkDepth)

/-- All five bases are positions in the one fixed output of the signed
terminal. The two bundle arrays follow the ordinary emitter consecutively. -/
theorem frozenPacketDirectories_locations :
    (dirs).sorted=descriptorBank start tpl.publicDepth ∧ (dirs).padded=2^tpl.chunkDepth ∧
    (dirs).stops=cells+1+3*tpl.chunkLabels.length ∧ (dirs).bundlePayload=origin+ordinary ∧
    (dirs).bundleInverse=origin+ordinary+2^bundleBits := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩ <;>
    dsimp only [frozenPacketDirectories,GeometryDirectories.published,TerminalCells.signedGridOutputCount,
      controlsBase,bases,count] <;> omega

/-- The raw ordinal of each of the two sort markers has the exact rank-bank
address consumed by the native task. The rank of a spare-cell marker is not
used by any of the real receivers. -/
theorem frozenPacketDirectories_markers (c : Fin cells) :
    let room := tpl.sort_rooms.2.1
    (dirs).sorted+(dirs).padded+c.val = descriptorBank start tpl.publicDepth+2^tpl.chunkDepth+
      (Markers.start room c.castSucc).val ∧
    (dirs).sorted+(dirs).padded+((dirs).stops+c.val)=descriptorBank start tpl.publicDepth+2^tpl.chunkDepth+
      (Markers.stop room c.castSucc).val ∧ (dirs).stops+cells≤(dirs).padded := by
  intro room
  obtain ⟨first,last,fit⟩ := GeometryDirectories.published_markers start tpl.publicDepth
    (controlsBase origin cables cells originals live) (Total tpl.publicDepth tpl.chunkDepth) bundleBits c.castSucc room
  exact ⟨first,last,(Nat.add_le_add_left (Nat.le_succ _) _).trans fit⟩

/-- A readback of the physical inverse permutation gives the two bounds used
by the task builder for every real cell. The start and exclusive stop in each
read use the spare-inclusive order of the actual descriptor sort. -/
theorem frozenPacketDirectories_of_inverse (mem : ℕ → ℕ)
    (rank : ∀ i : Fin (2^tpl.chunkDepth),
      mem (descriptorBank start tpl.publicDepth+(2^tpl.chunkDepth+i.val)) < 2^tpl.chunkDepth) :
    (dirs).MarkerBounds cells mem := by
  have h := tpl.sort_rooms.2.1
  rw [CellPacketGeometry.Schema.coords_length] at h
  have span : cells ≤ (dirs).stops ∧ (dirs).stops+cells ≤ (dirs).padded := by
    change cells ≤ cells+1+3*tpl.chunkLabels.length ∧ cells+1+3*tpl.chunkLabels.length+cells ≤ 2^tpl.chunkDepth
    omega
  refine ⟨span,fun c hc => ?_⟩
  let cell : Fin cells := ⟨c,hc⟩
  obtain ⟨a,b,_⟩ := frozenPacketDirectories_markers tpl origin cables originals live bundleBits cell
  change mem ((dirs).sorted+(dirs).padded+cell.val) < (dirs).padded ∧ mem ((dirs).sorted+(dirs).padded+((dirs).stops+cell.val)) < (dirs).padded
  have read (i : Fin (2^tpl.chunkDepth)) :
      mem (descriptorBank start tpl.publicDepth+2^tpl.chunkDepth+i.val) < 2^tpl.chunkDepth :=
    (congrArg mem (Nat.add_assoc (descriptorBank start tpl.publicDepth) (2^tpl.chunkDepth) i.val)).le.trans_lt (rank i)
  rw [a,b]
  exact ⟨read _,read _⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenPacketNumerals.lean
section

/-! # Numerical operands of the selected signed cell-packet emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch TeamScales Packing DeckGrid Packing.Inherited FrozenTape
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open EnrichedOuter ExternalSew CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords
open CellPacketGeometry.SiteWords CellSparse.Packet GeometryAdvice TerminalCells
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}

/-- The printed scalar widths of the signed packet on a chosen length. Here
`header` is the bit width used by the original opaque factor descriptors. -/
structure FrozenPacketNumerals (e : PaidIdentity K D m) (number : e.Entry → ℕ)
    (gadgets header word scalar mass : ℕ) : Prop where
  operands : scalar < 2^word
  counts : 15*mass+gadgets*word ≤ 2^word
  tags : ProgramSchemas.signedTagCapacity (e:=e) < 2^word
  paid : BoxRoster.paidWordLimit e < 2^word
  three : 3 < 2^word
  scalarIDs : ∀ t, number t < 2^word
  gadgetCount : gadgets < 2^word
  headerWidth : header < 2^word

variable {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- All scalar, record-operand and report-count budgets hold simultaneously
for the actual schedule, before choosing a candidate, frozen history or team.
The same assertion applies at every extension of the short history width. -/
theorem JointSchedule.eventually_frozen_packet_numerals (b : JointSchedule s E deg Q A B j)
    (headerFactor gadgets : ℕ) (number : e.Entry → ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let length := S.publicProgramFactor^(epochs s.τ n)*initialMass (D:=D) n r d (TeamScales.width n s.α) headerFactor
      let birth := max 2 (max (TeamScales.width n s.α) (seedBoxCapacity n r (Fintype.card (Cube D)) d
        (Fintype.card (Direction (Fintype.card (Cube D))))))
      let coefficient := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
      let scalar := max (15*length) (boundary S (d+1) (epochs s.τ n)).sites +
        max (max birth (coefficient*(length+1))) (max 1 (15*length))+1
      ∀ w ≥ 60*logWidth r n, FrozenPacketNumerals e number gadgets (headerFactor*logWidth r n) w scalar length := by
  filter_upwards [b.eventually_frozen_operand_room headerFactor number,
    b.eventually_signed_count_room headerFactor gadgets,
    eventually_ge_atTop (1+headerFactor+gadgets+ProgramSchemas.signedTagCapacity (e:=e))] with n fields counts hn
  intro r d length birth coefficient scalar w ext
  have hr : 1 ≤ r := stretch_one ..
  have nbits : n < 2^(logWidth r n) := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  have hc : 2^(logWidth r n) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have kfit : headerFactor < 2^(logWidth r n) := by omega
  have header : headerFactor*logWidth r n < 2^w := by
    have hh : headerFactor*logWidth r n < 2^(logWidth r n)*2^(logWidth r n) :=
      Nat.mul_lt_mul_of_lt_of_le kfit Nat.lt_two_pow_self.le (Nat.two_pow_pos _)
    exact hh.trans_le (by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨operand,paid,three,ids⟩ := fields w ext
  exact ⟨operand,counts w ext,by omega,paid,three,ids,by omega,header⟩

variable {start T cells live short native H E₁ A₁ hooks : ℕ}
    {seed : Format} {dir : Directory.Layout} {count : dir.entries=(fan S)^T*dir.sites}
    {number : e.Entry → ℕ} {scalar mass head : ℕ}

set_option maxRecDepth 5000 in
/-- The operands of the public ordered source, including the spare cell and
all printed paid lookup tables. The two address bounds use the actual
allocation of the complete frame containing the final bundle sort banks. -/
theorem SignedPacketInputBounds.emitter_words
    (input : SignedPacketInputBounds S start T cells live short native H E₁ A₁ hooks seed dir count number)
    (numbers : FrozenPacketNumerals e number hooks head native scalar mass)
    (pos : 0 < (boundaryShape S start T).sites) (fragments cables : ℕ)
    (fragmentCount : fragments=2*(boundaryShape S start T).edges+6*live)
    (cableCount : cables=(boundaryShape S start T).edges+4*live) :
    let boxes := scheduledBoxes dir count number pos
    let source := (ProgramSchemas.epoch S start short seed T).schema.append (Sewn.schema fragments short)
    let lastTape := FinalTies.tieSchema cables live native
    let cap := ProgramSchemas.signedTagCapacity (e:=e)
    let report := FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let priv := FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    ∀ (sh : ∀ j, (source.tags j).length≤cap) (th : ∀ j, (lastTape.tags j).length≤cap),
      let tpl := template source lastTape boxes sh th priv report
      tpl.recordDepth ≤ native ∧ (∑ i, (boxes i).length)<2^native ∧
        source.rows.length+lastTape.rows.length<2^native ∧ cap<2^native ∧ 3<2^native ∧
        (∀ i v, v∈boxWords (boxes i) → v<2^native) ∧
        (∀ c, (report c).length < 2^native) ∧ (∀ c r, r ∈ report c → r.length<2^native) ∧
        ∀ fresh reserve gates depth,
          let ordinary := signedGridOutputCount cables cells dir.entries live 37
            (Total tpl.publicDepth tpl.chunkDepth)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest fresh reserve gates outputs native
          let start := Retained.packetBase dest cables cells dir.entries live 37
          Allocation.stop fresh reserve gates outputs native native < 2^native →
            start+2^tpl.publicDepth < 2^native ∧ 2^tpl.chunkDepth ≤ 2^native ∧ head < 2^native := by
  subst fragments cables
  let shape := boundaryShape S start T
  intro boxes source lastTape cap report priv sh th tpl
  obtain ⟨_,_,_,_,sh₀,th₀,small,_,length,_,_,records,_,_⟩ := input pos
  have rows : source.rows.length+lastTape.rows.length<2^native := by
    simp only [roster,List.length_append,List.length_map,List.length_finRange,List.length_cons,List.length_nil] at length
    change shape.sites+1+source.rows.length+lastTape.rows.length < 2^native at length
    omega
  have tags : tpl.recordDepth ≤ native := records
  have reportFit := FinalReports.Spare.packet_lengths (C:=cells) (E:=Fin dir.entries) numbers.gadgetCount
    (Nat.lt_two_pow_self (n:=native))
  refine ⟨tags, (scheduledBoxes_count dir count number pos).trans_lt small,
    rows,numbers.tags,numbers.three,scheduledBoxes_literal_words dir count number pos numbers.paid numbers.three numbers.scalarIDs,
    reportFit.1,reportFit.2,?_⟩
  intro fresh reserve gates depth ordinary outputs dest start stopped
  have address := Retained.signed_bundle_bank_room fresh reserve gates (shape.edges+4*live) cells dir.entries live
    tpl.publicDepth tpl.chunkDepth depth native native stopped
  exact ⟨address.2.2.2.2.2.2.1,address.2.2.2.2.2.2.2.1,numbers.headerWidth⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenDirectoryExtent.lean
section

/-! # Extent of the five directory fields in the signed geometry output -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open CellPacketGeometry LiveWords Packing.RoutingOutputs Retained

/-- The descriptor-bank base, its two size fields, and both appended bundle
bank bases fit within the output extent of the frozen packet. -/
theorem frozenPacketDirectories_extent {E I Orig : Type} {slots cells : ℕ}
    (tpl : Template E I Orig slots (cells+1)) (origin cables originals live bundleBits : ℕ) :
    let dirs := frozenPacketDirectories tpl origin cables originals live bundleBits
    let outputs := TerminalCells.signedGridOutputCount cables cells originals live 37
      (Total tpl.publicDepth tpl.chunkDepth)+(2^bundleBits+2^bundleBits)
    dirs.sorted ≤ origin+outputs ∧ dirs.padded ≤ origin+outputs ∧
      dirs.stops ≤ origin+outputs ∧ dirs.bundlePayload ≤ origin+outputs ∧ dirs.bundleInverse ≤ origin+outputs := by
  dsimp only
  obtain ⟨sorted,padded,stops,payload,inverse⟩ := frozenPacketDirectories_locations tpl origin cables originals live bundleBits
  have packet : packetBase origin cables cells originals live 37+Total tpl.publicDepth tpl.chunkDepth =
      origin+TerminalCells.signedGridOutputCount cables cells originals live 37 (Total tpl.publicDepth tpl.chunkDepth) := payload
  have marker : cells+1+3*tpl.chunkLabels.length ≤ 2^tpl.chunkDepth :=
    (Nat.le_add_right _ (cells+1)).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  rw [sorted,padded,stops,payload,inverse]
  let ordinary := TerminalCells.signedGridOutputCount cables cells originals live 37 (Total tpl.publicDepth tpl.chunkDepth)
  have extend : origin+ordinary ≤ origin+(ordinary+(2^bundleBits+2^bundleBits)) :=
    Nat.add_le_add_left (Nat.le_add_right _ _) _
  have prim : descriptorBank (packetBase origin cables cells originals live 37) tpl.publicDepth ≤ origin+ordinary := by
    rw [←packet]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  have pad : 2^tpl.chunkDepth ≤ origin+ordinary := by
    rw [←packet]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  refine ⟨prim.trans extend,pad.trans extend,(marker.trans pad).trans extend,extend,?_⟩
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right _ _) _) _

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenBundleWordReadback.lean
section

/-! # Reading all original bundle words from the installed signed output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {X Y V Z : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z]
    {reserve active o w J s m n d k b : ℕ} (hist : Frame (X ⊕ Y) (V ⊕ Unit)) (ord : Y ≃ Fin active)
    (fit : active≤reserve) (x : X → Bool) (word : Fin reserve → Bool)
    (first : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w Z)
    (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → BundleSort.Shape) (valid : Frame Z Unit)

local notation3 (prettyPrint := false) "bankWords" => (BundleSort.headerBanks banks F b old desc gap shape valid).subst src
local notation3 (prettyPrint := false) "both" => Retained.appendWords first bankWords
local notation3 (prettyPrint := false) "input" => Retained.branch hist ord fit x word
local notation3 (prettyPrint := false) "prepared" => BundleSort.source banks.cells b
  (BundleSort.geometryHeaders F old desc (BundleSort.bankConfig banks gap valid) shape)

/-- The original-bundle payload and inverse ranks are read solely from
the actual words at the destination. Either sorted bank can be inspected
without any assumption on the execution that produced those words. -/
theorem headerBanks_of_returned_words (ram : ℕ → ℕ) (dest payload : ℕ) (start : payload=dest+o)
    (written : ∀ i, ram (dest+i.val)=emittedWords hist ord fit both x word i) :
    ∀ i : Fin (2^b+2^b), ram (payload+i.val)=value (fun t =>
      (CellPacketGeometry.geometry prepared).eval (src.eval input) (.inl (i,t))) := by
  intro i
  rw [start]
  simpa only [emittedWords,Fin.val_natAdd,Retained.appendWords_second,Frame.subst_eval,BundleSort.headerBanks,
    Frame.select_eval,Retained.branch,Nat.add_assoc] using written (Fin.natAdd o i)

end PackedHistoryCircuit.Retained

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies : ℕ}
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ] {reserve : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

local notation "w" => 60*logWidth r n
local notation "sh" => boundaryShape S (d+1) T
local notation "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) w fmt T
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "J" => (fan S)^T * tiles
local notation "g₁" => inputBlockWidth r n axes d
variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (extend : 60*logWidth r n ≤ packetWidth)
    (dir : Directory.Layout) (number : e.Entry → ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (ownerFits : k ≤ packetWidth)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J → Fin (sh).sites)
local notation3 (prettyPrint := false) "schema₁" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((sh).edges+4*(R+1)*tiles) ((R+1)*tiles) packetWidth

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ) (controls : Fin control → Fin (2^packetWidth))
    (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
    (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits) (dest hdr : ℕ)

local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "tpl₁" => template schema₁ final₁ boxes₁ hs hf priv₁ reports₁

local notation3 (prettyPrint := false) "first" => frozenPacketEmitter (reserve := reserve) S G order position σ actual count
  cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit
  sw pad dest hdr
local notation3 (prettyPrint := false) "o₁" => signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles)
  control (Total (tpl₁).publicDepth (tpl₁).chunkDepth)
local notation3 (prettyPrint := false) "pre" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "raw" => FieldExport.fields pre (fieldSewParams actual axes d) (attachedName offs copies)
local notation3 (prettyPrint := false) "route₀" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFmt
local notation3 (prettyPrint := false) "extent₀" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFmt true
local notation3 (prettyPrint := false) "primary" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₀ extent₀)
local notation3 (prettyPrint := false) "signedSource" => stagedSource raw primary
local notation3 (prettyPrint := false) "signedFields" => Fields.widenWidths (stagedFields raw) extend (Sum.inr false)

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({ bankLayout with cells := cells } : CellBanks.Layout)
local notation3 (prettyPrint := false) "valid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "headers" => BottomReports.BundleSort.headerBanks banks signedFields bundleBits old₁
  desc gap shapes valid

omit [Fintype Edge] in
/-- At the absolute published directory of the frozen chronological emitter,
the two original-bundle arrays equal the true sorted source at every index.
The assertion only asks for wordwise readback at that emitter's destination. -/
theorem frozen_bundle_words_at {Y : Type} [Fintype Y] {active : ℕ}
    (hist : Frame (σ ⊕ Y) ((epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w ⊕ Unit))
    (ord : Y ≃ Fin active) (fit : active≤reserve) (x : σ → Bool) (word : Fin reserve → Bool)
    (fixed : control=37) (ram : ℕ → ℕ)
    (written : ∀ i, ram (dest+i.val)=emittedWords hist ord fit
      (frozenPacketWithBundles (reserve:=reserve) S G order position σ actual count cellNumber vf cf hg short extend
        dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw pad dest hdr
        bankLayout bundleBits shapes) x word i) :
    let dirs := frozenPacketDirectories tpl₁ dest ((sh).edges+4*(R+1)*tiles) J ((R+1)*tiles) bundleBits
    let read := Retained.branch hist ord fit x word
    let source := BottomReports.BundleSort.source cells bundleBits (BottomReports.BundleSort.geometryHeaders
      signedFields old₁ desc (BottomReports.BundleSort.bankConfig banks gap valid) shapes)
    ∀ i : Fin (2^bundleBits+2^bundleBits), ram (dirs.bundlePayload+i.val) =
      value (fun z => (CellPacketGeometry.geometry source).eval ((signedSource).eval read) (.inl (i,z))) := by
  intro dirs read source
  have start : dirs.bundlePayload = dest+o₁ := by
    have h := (frozenPacketDirectories_locations tpl₁ dest ((sh).edges+4*(R+1)*tiles) J ((R+1)*tiles) bundleBits).2.2.2.1
    exact h.trans (congrArg (fun c : ℕ => dest+signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) c
      (Total (tpl₁).publicDepth (tpl₁).chunkDepth)) fixed.symm)
  exact Retained.headerBanks_of_returned_words hist ord fit x word first signedSource banks signedFields old₁ desc gap
    shapes valid ram dest dirs.bundlePayload start written

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedLocatedWriterRoom.lean
section

/-! # Writer address bounds for the selected seven-word directory and signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Packing Packing.RoutingOutputs PackedHistoryCircuit.TerminalCells RoutingISA GeometryAdvice

/-- The appended output word count covers every routing operand, including
the control prefix read on the local dictionary branch. The same frontier
bounds every candidate and its full native cell stride. -/
theorem SelectedRawWriterRoom.located_writer_fields {ar : CubeArena.Layout} {dir : Directory.Layout}
    {w X next profile gates outputs field : ℕ}
    (room : SelectedRawWriterRoom ar dir w X next profile gates outputs field)
    (pack depth : ℕ) (words : outputs=signedGridOutputCount ar.cables ar.cells dir.entries (dir.teams*dir.sites) 37 pack+
      (2^depth+2^depth)) (short : dir.description≤dir.literal) :
    let origin := Allocation.dest (next+7*dir.candidates) profile gates outputs field
    let control := controlsBase origin ar.cables ar.cells dir.entries (dir.teams*dir.sites)
    let table := bases origin ar.cables ar.cells dir.entries
    control+37≤ar.header.header ∧
      Directory.ISA.wordBound (Directory.ISA.placementBound dir table.privatePairs table.livePairs ar.cellStride)<2^w := by
  intro origin control table
  have prefixSize : ar.cables*3+count ar.cables ar.cells dir.entries (dir.teams*dir.sites)+
      (ar.cells+(dir.entries+ar.cells)+37)≤outputs := by
    rw [words]
    unfold signedGridOutputCount
    have positive : 0<(2:ℕ)^depth := by positivity
    omega
  have frontier : control+37≤origin+outputs := by
    dsimp only [control,controlsBase,bases,count] at *
    omega
  have top := congrArg CubeHeaderInstall.Inputs.header room.template
  change ar.header.header=Allocation.stop (next+7*dir.candidates) profile gates outputs field w at top
  refine ⟨frontier.trans ?_,room.placement short prefixSize _ le_rfl⟩
  rw [top]
  change origin+outputs ≤ origin+outputs+_+_
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenOpenRoom.lean
section

/-! # The whole receiving-cell scanner fits the selected signed task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

/-- Both the end of the public geometry and the quota for the receiving
calls precede the reader's measured end address in this layout. -/
theorem Layout.open_limits {t : Layout} {w u v k : ℕ} (high : t.endAddress w u v k < 2^w) :
    t.cube.header.header < 2^w ∧ t.before.limit < 2^w := by
  have after : t.before.limit ≤ t.after.start := by
    change t.before.limit ≤ t.before.limit+3*t.cube.cells+7*t.cube.cells+
      t.p.scratchStride*t.cube.cells+t.p.burstStride*t.cube.cells
    omega
  have before : t.before.start ≤ t.before.limit := by rw [t.before.footprint]; omega
  have fresh : t.after.start ≤ t.after.fresh := by rw [t.after.footprint]; omega
  have endFit : t.tallyBits < 2^w := by
    unfold Layout.endAddress Layout.entry Layout.valuation DiagonalResidueRAM.gateBase at high
    omega
  have localFit : t.after.fresh ≤ t.tallyBits := by
    unfold Layout.tallyBits DiagonalTallyAllocation.AfterTasks.localBase
    omega
  have bound := (after.trans (fresh.trans localFit)).trans_lt endFit
  exact ⟨(t.open_table_order.1.trans (t.open_table_order.2.2.trans before)).trans_lt bound,bound⟩

end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena TeamContraction TeamContraction.ProcessorSlots
open GeometryAdvice CellPacketGeometry CellPacketGeometry.LiveWords Packing.RoutingOutputs PackedHistoryCircuit.Retained
open scoped Classical BorderVNP.Epoch.Cube
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    {Entry I O : Type} {slots C : ℕ} (tpl : Template Entry I O slots (C+1))

/-- On the same frozen gate ceiling and static spare-inclusive descriptor
template, the scheduled signed task supplies the real receiving program's
frame, cable endpoints, live-pair and control blocks and both complete
marked original-bundle banks. The only numerical premise from the reader
is its already measured final end address. -/
theorem JointSchedule.frozenSignedTask_openRoom (n l size headerFactor profile ceiling field : ℕ)
    (initial : StartupArena) (dir : Directory.Layout) (u v gates : ℕ) :
    let r := stretch b.ρ n
    let R := b.physical.teamsPred n+1
    let W := b.physical.word n
    let start := CoverScale.initialDepth (Epoch.Cube D) r n
    let T := epochs s.τ n
    let V := CoverScale.sites (Epoch.Cube D) start
    let cables := (boundary S start T).edges+4*(R*V)
    let originals := (epochCopies S)^T*V
    let live := R*V
    let depth := BottomReports.BundleSort.markedDepth C originals
    let ordinary := PackedHistoryCircuit.TerminalCells.signedGridOutputCount cables C originals live 37 (Total tpl.publicDepth tpl.chunkDepth)
    let outputs := ordinary+(2^depth+2^depth)
    let fresh := initial.next+7*dir.candidates
    let dest := Allocation.dest fresh profile ceiling outputs field
    let dirs := SeedPlan.frozenPacketDirectories tpl dest cables originals live depth
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    let ptr := bases dest cables C originals
    let ctrl := controlsBase dest cables C originals live
    ( (Epoch.Cube D → Deck (EnrichedOuter.depth S start T+1)) ≃ Fin C ) →
    task.endAddress W u v gates < 2^W →
      task.OpenRoom initial.frame ptr.ends ctrl ptr.livePairs live originals (2^depth) W := by
  intro r R W start T V cables originals live depth ordinary outputs fresh dest dirs task ptr ctrl cellNumber high
  have census : CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)=C :=
    (Fintype.card_congr cellNumber).trans (Fintype.card_fin _)
  have cells : task.cube.cells=C := census
  have edges : task.cube.cables=cables := rfl
  have direct := openRoom_of_appended_banks task initial.frame fresh profile ceiling originals live
    tpl.publicDepth tpl.chunkDepth depth field W tpl.chunkLabels.length
  dsimp only at direct
  rw [cells,edges] at direct
  have low : initial.frame+112 ≤ fresh := by
    dsimp only [fresh,StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have room := Layout.open_limits high
  have head : task.cube.header.header=Allocation.stop fresh profile ceiling outputs field W := rfl
  have stop : Allocation.stop fresh profile ceiling outputs field W < 2^W := head ▸ room.1
  refine direct low head stop rfl rfl (Nat.le_pow_clog (by decide : 1<2) _) ?_ le_rfl room.2
  change C ≤ task.cube.cells
  exact cells.ge

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedLocatedFrozenTable.lean
section

/-! # The signed gate table at its own absolute task and directory addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

/-- A public table and its real startup receipt. The task can be recovered
from the directory and output arity before filling any original assignment. -/
structure LocatedFrozenTable (reserve word ceiling n r teams tiles origins : ℕ)
    (installation : ℕ → ℕ → Prop) where
  /-- Total native words in the 37-control packet and its two appended sort banks. -/
  outputs : ℕ
  /-- Absolute addresses of the descriptor rows and the two original-bundle banks. -/
  directories : SignedTaskArena.GeometryDirectories
  /-- Lowered gate table before padding to the selected gate ceiling. -/
  raw : Table (Fin reserve ⊕ Fin 0) outputs word
  /-- The reader can install precisely this gate count and emitted word count. -/
  startup : installation raw.size outputs
  /-- The measured lowering fits its reserved gate block. -/
  raw_bound : raw.size ≤ ceiling
  /-- Padding the original lowering consumes exactly the reserved block. -/
  reserved_size : (raw.reserve ceiling).size = ceiling
  /-- Geometry evaluation, packet movement and the directory scan fit their common clock. -/
  timed : (GeometryAdviceRate.ticks ceiling reserve outputs word word+
    packetWords ceiling reserve outputs word*word+reserve+deliveryScanTicks origins teams tiles : ℕ) <
    (r:ℝ)*(n:ℝ)^(93/100:ℝ)
  /-- Both geometry evaluation and the serialized packet fit the batch budget. -/
  packet_bound : GeometryAdviceRate.ticks ceiling reserve outputs word word+
    packetWords ceiling reserve outputs word*word ≤ r*TeamScales.width n (95/100:ℝ)

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "J" => (fan S)^T*tiles
local notation "live" => (R+1)*tiles
local notation "short" => 60*logWidth r n
local notation "w" => b.physical.word n
local notation "cells" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
local notation3 (prettyPrint := false) "sh" => boundaryShape S (d+1) T
local notation3 (prettyPrint := false) "cables" => (sh).edges+4*(R+1)*tiles
local notation "desc" => seedDescriptionWidth n r axes d (head*logWidth r n)
  (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+time) link tiles
  (GridHosts.inputBlockWidth r n axes d) J desc
local notation "profileCap" => profileReserve r n
local notation "ceiling" => geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) short fmt T
local notation3 (prettyPrint := false) "prep" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) short)
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema cables live w

/-- Lower the actual augmented public history and its full terminal emitter.
The output arity fixes the destination before the public gate instructions
are generated. Thus the task's control words and sorted-bank pointers can
be used as gate constants without referring to a later public history. -/
noncomputable def locatedFrozenTable
    (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m) (paid : plan.TapeWithin S wr hm)
    (count : (fan S)^T*copies=R+1) (qpos : 1 ≤ Q) (hpos : 1 ≤ logWidth r n)
    (wordEq : b.physical.word n = (logWidth r n)^(E+2))
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (sh).sites)
    (inputs : SignedPacketInputBounds S (d+1) T cells live short w (logWidth r n) E A hooks fmt
      {dir with sites := tiles,entries := J} rfl num)
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r w (R+1) tiles J
      (routingRows sh cells J live)) :
    let runSite := cube.signedSiteProgram e
    ∀ (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k factor : ℕ),
      r = stretch b.ρ n →
      SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b runSite adv c k factor
        (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n →
      LocatedFrozenTable profileCap w ceiling n r (R+1) tiles J (fun gates o =>
        SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b runSite adv c k factor n
          gates ceiling ceiling o w desc) := by
  intro runSite φ q adv c k factor batch install
  classical
  let shape := inputs sitePos
  dsimp only at shape
  rw [←Nat.mul_assoc 6 (R+1) tiles,←Nat.mul_assoc 4 (R+1) tiles] at shape
  let hs := shape.2.2.2.2.choose
  let hf := shape.2.2.2.2.choose_spec.choose
  let dims := shape.2.2.2.2.choose_spec.choose_spec
  let room := shape.2.1
  let boxes := scheduledBoxes (dir) rfl (num) sitePos
  let tpl := template (prep) (lastTape) boxes hs hf
    (FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
    (FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
  let marked := BottomReports.BundleSort.markedDepth cells J
  let o := signedGridOutputCount cables cells J live 37 (Total tpl.publicDepth tpl.chunkDepth)+(2^marked+2^marked)
  let origin := Allocation.dest (initial.next+7*(dir).candidates) profileCap ceiling o w
  let dirs := frozenPacketDirectories tpl origin cables J live marked
  let task := b.frozenSignedTask cube n l size head initial (dir) profileCap ceiling o w dirs
  let ctrl : Fin 37 → Fin (2^w) := fun i => Fin.ofNat _ (task.controls i.val)
  let banks := task.cube.cellWriter initial.frame (RoutingOutputs.controlsBase origin cables cells J live) 0
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1))
  let widths := fun i => Fintype.card (Machine.Guess S (d+1) (fun _ _ => short) i)
  let slots := fun i => Fintype.equivFin (Machine.Guess S (d+1) (fun _ _ => short) i)
  let x := fun _ : Unit => false
  let emit := frozenPacketWithBundles (reserve:=profileCap) S G order position Unit G count owners
    room.2.2.2.2.2 (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells) room.2.2.2.2.1)) hg shortLink room.2.2.2.1
    (dir) (num) sitePos room.2.2.2.1 task.cube.cellBank task.cube.cellStride task.p.privateGap desc hooks w
    ctrl hs hf room.2.2.2.1 dims.1 room.2.2.2.2.1 shape.2.2.1 dims.2.2.1 origin (head*logWidth r n)
    banks marked (W.frozenBundleShapes position ((fan S)^T) copies)
  let receipt := frozenPacketWithBundles_clock S G order position Unit G count owners
    room.2.2.2.2.2 (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells) room.2.2.2.2.1)) hg shortLink room.2.2.2.1
    (dir) (num) sitePos room.2.2.2.1 task.cube.cellBank task.cube.cellStride task.p.privateGap desc hooks w
    ctrl hs hf room.2.2.2.1 dims.1 room.2.2.2.2.1 shape.2.2.1 dims.2.2.1 origin (head*logWidth r n)
    banks (W.frozenBundleShapes position ((fan S)^T) copies) plan wr hm widths slots E A 37 hpos wordEq qpos paid
    room.2.1 room.2.2.1 le_rfl dims.2.2.2.1 dims.2.2.2.2.1 dims.2.2.2.2.2.1 dims.2.2.2.2.2.2.1
    dims.2.2.2.2.2.2.2 shape.1 le_rfl window x
  let header := grouped (CoverScale.sites (Cube D) (d+1)) (copies*GridHosts.inputBlockWidth r n axes d)
  let key := Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
  let hist := compile (plan.compiled.tapeSteps fmt header key wr hm) T le_rfl
    (repeatLeaf (fan S) (plan.frozenStart G order position Unit) T)
  let raw := geometryTable hist (broadcastOrder (fan S) widths slots T) (plan.profile_order_fits widths slots) emit x
  have positive : 1 ≤ w := wordEq.symm ▸ Nat.pow_pos hpos
  let readOrder := broadcastOrder (fan S) widths slots T
  let slotsFit := plan.profile_order_fits widths slots
  let sourceWidth := desc
  have startup : SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b runSite adv c k factor n
      raw.size ceiling ceiling o w desc := by
    have boot : SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b runSite adv c k factor n
        raw.size (raw.reserve ceiling).size ceiling o w desc := by
      subst r
      exact install hist readOrder slotsFit emit x positive receipt sourceWidth
    have eqn : (raw.reserve ceiling).size=ceiling := receipt.2.1
    rwa [eqn] at boot
  exact ⟨o,dirs,raw,startup,receipt.1,receipt.2.1,receipt.2.2.1,receipt.2.2.2⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedLocatedFrozenEmission.lean
section

/-! # The actual signed emitter and addresses of the located public gate table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

/-- The native source of the measured static table, including the two original
bundle banks and the physical task that supplies the 37 control words. -/
structure LocatedFrozenEmission (reserve word : ℕ) (state : Type) [Fintype state] where
  /-- Number of words in the emitted cell-packet payload. -/
  packetWords : ℕ
  /-- Number of index bits used by each stable sort bank. -/
  indexBits : ℕ
  /-- Total output arity of the augmented emitter. -/
  outputs : ℕ
  /-- First destination of the native result. -/
  destination : ℕ
  /-- Physical pointers to the marker and payload arrays. -/
  directories : SignedTaskArena.GeometryDirectories
  /-- The signed receiver and its controls for the specified output addresses. -/
  task : SignedTaskArena.Layout
  /-- The terminal Boolean program whose bits form the emitted words. -/
  emitter : Frame ((Unit ⊕ Fin reserve) ⊕ state) (Fin outputs × Fin word)

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "J" => (fan S)^T*tiles
local notation "live" => (R+1)*tiles
local notation "short" => 60*logWidth r n
local notation "w" => b.physical.word n
local notation "cells" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
local notation3 (prettyPrint := false) "sh" => boundaryShape S (d+1) T
local notation3 (prettyPrint := false) "cables" => (sh).edges+4*(R+1)*tiles
local notation "desc" => seedDescriptionWidth n r axes d (head*logWidth r n)
  (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+time) link tiles
  (GridHosts.inputBlockWidth r n axes d) J desc
local notation "profileCap" => profileReserve r n
local notation "ceiling" => geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) short fmt T
local notation3 (prettyPrint := false) "prep" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) short)
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema cables live w

variable (count : (fan S)^T*copies=R+1)
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (inputs : SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n) (b.physical.word n) (logWidth r n) E A
      (Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (Boundary.seedFormat G order position copies)
      {freeDirectory R r (G.program.length+time) link (GridHosts.tileCount (Fintype.card (Cube D)) d)
        (GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d) ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d)
        (seedDescriptionWidth n r (Fintype.card (Cube D)) d (head*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r (Fintype.card (Cube D)) d
          (Fintype.card (Direction (Fintype.card (Cube D))))))) with
        sites := GridHosts.tileCount (Fintype.card (Cube D)) d, entries := (fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d}
      rfl (fun z : e.Entry => cube.scalarNumber e (.inl z)))

/-- Form the complete packet source on the chosen static tape. The late literal is
an explicit argument so its program can be identified with the original tape. -/
noncomputable def locatedFrozenEmission {latePins lateInner : ℕ} {Late : Type}
    (late : Wiring R r time latePins link lateInner n Late) :
    LocatedFrozenEmission profileCap w (ProgramSchemas.outerPins S (d+1) short fmt T) := by
  classical
  let shape := inputs sitePos
  dsimp only at shape
  rw [←Nat.mul_assoc 6 (R+1) tiles,←Nat.mul_assoc 4 (R+1) tiles] at shape
  let hs := shape.2.2.2.2.choose
  let hf := shape.2.2.2.2.choose_spec.choose
  let dims := shape.2.2.2.2.choose_spec.choose_spec
  let room := shape.2.1
  let boxes := scheduledBoxes (dir) rfl (num) sitePos
  let tpl := template (prep) (lastTape) boxes hs hf
    (FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
    (FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
  let marked := BottomReports.BundleSort.markedDepth cells J
  let o := signedGridOutputCount cables cells J live 37 (Total tpl.publicDepth tpl.chunkDepth)+(2^marked+2^marked)
  let origin := Allocation.dest (initial.next+7*(dir).candidates) profileCap ceiling o w
  let dirs := frozenPacketDirectories tpl origin cables J live marked
  let task := b.frozenSignedTask cube n l size head initial (dir) profileCap ceiling o w dirs
  let ctrl : Fin 37 → Fin (2^w) := fun i => Fin.ofNat _ (task.controls i.val)
  let banks := task.cube.cellWriter initial.frame (RoutingOutputs.controlsBase origin cables cells J live) 0
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1))
  let emit := frozenPacketWithBundles (reserve:=profileCap) S G order position Unit late count owners
    room.2.2.2.2.2 (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells) room.2.2.2.2.1)) hg shortLink room.2.2.2.1
    (dir) (num) sitePos room.2.2.2.1 task.cube.cellBank task.cube.cellStride task.p.privateGap desc hooks w
    ctrl hs hf room.2.2.2.1 dims.1 room.2.2.2.2.1 shape.2.2.1 dims.2.2.1 origin (head*logWidth r n)
    banks marked (W.frozenBundleShapes position ((fan S)^T) copies)
  exact ⟨Total tpl.publicDepth tpl.chunkDepth,marked,o,origin,dirs,task,emit⟩

local notation3 (prettyPrint := false) "emission" late => locatedFrozenEmission G order position W cube b initial l size A
  count hg shortLink sitePos inputs late

/-- Late source and target gates coincide on arbitrary literal and interior data
for the same template program, including both sorted banks. -/
theorem locatedFrozenEmission_program {latePins lateInner : ℕ} {Late : Type}
    (late : Wiring R r time latePins link lateInner n Late) (same : late.program=G.program) :
    (emission late).emitter=(emission G).emitter := by
  unfold locatedFrozenEmission
  dsimp only
  apply frozenPacketWithBundles_congr_program
  exact same

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedLocatedFrozenRoutingShape.lean
section

/-! # The output shape of the located signed gate table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "J" => (fan S)^T*tiles
local notation "live" => (R+1)*tiles
local notation "short" => 60*logWidth r n
local notation "w" => b.physical.word n
local notation "cells" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
local notation3 (prettyPrint := false) "sh" => boundaryShape S (d+1) T
local notation3 (prettyPrint := false) "cables" => (sh).edges+4*(R+1)*tiles
local notation "desc" => seedDescriptionWidth n r axes d (head*logWidth r n)
  (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+time) link tiles
  (GridHosts.inputBlockWidth r n axes d) J desc
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
/-- The installed gate table publishes the full routing prefix, all 37 controls,
the term-dependent packet capacity and both padded original-bundle arrays. -/
theorem locatedFrozenTable_output_shape
    (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m) (paid : plan.TapeWithin S wr hm)
    (count : (fan S)^T*copies=R+1) (qpos : 1 ≤ Q) (hpos : 1 ≤ logWidth r n)
    (wordEq : b.physical.word n = (logWidth r n)^(E+2))
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (sh).sites)
    (inputs : SignedPacketInputBounds S (d+1) T cells live short w (logWidth r n) E A hooks fmt
      {dir with sites := tiles,entries := J} rfl num)
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r w (R+1) tiles J
      (routingRows sh cells J live))
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k factor : ℕ) (batch : r = stretch b.ρ n)
    (install : SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e)
      adv c k factor (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n) :
    let t := plan.locatedFrozenTable G order position W cube b initial l size A wr hm paid count qpos hpos
      wordEq hg shortLink sitePos inputs window φ q adv c k factor batch install
    let depth := BottomReports.BundleSort.markedDepth cells J
    ∃ pack, t.outputs = signedGridOutputCount cables cells J live 37 pack+(2^depth+2^depth) := by
  exact ⟨_,rfl⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedLocatedEmitterOperands.lean
section

/-! # Recovering every static operand of the located complete signed emission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "J" => (fan S)^T*tiles
local notation "live" => (R+1)*tiles
local notation "short" => 60*logWidth r n
local notation "w" => b.physical.word n
local notation "cells" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
local notation3 (prettyPrint := false) "sh" => boundaryShape S (d+1) T
local notation3 (prettyPrint := false) "cables" => (sh).edges+4*(R+1)*tiles
local notation "desc" => seedDescriptionWidth n r axes d (head*logWidth r n)
  (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+time) link tiles
  (GridHosts.inputBlockWidth r n axes d) J desc
local notation "profileCap" => profileReserve r n
local notation "ceiling" => geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) short fmt T
local notation3 (prettyPrint := false) "prep" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) short)
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema cables live w

variable (count : (fan S)^T*copies=R+1)
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (inputs : SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n) (b.physical.word n) (logWidth r n) E A
      (Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (Boundary.seedFormat G order position copies)
      {freeDirectory R r (G.program.length+time) link (GridHosts.tileCount (Fintype.card (Cube D)) d)
        (GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d) ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d)
        (seedDescriptionWidth n r (Fintype.card (Cube D)) d (head*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r (Fintype.card (Cube D)) d
          (Fintype.card (Direction (Fintype.card (Cube D))))))) with
        sites := GridHosts.tileCount (Fintype.card (Cube D)) d, entries := (fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d}
      rfl (fun z : e.Entry => cube.scalarNumber e (.inl z)))


local notation3 (prettyPrint := false) "emission" late => locatedFrozenEmission G order position W cube b initial l size A
  count hg shortLink sitePos inputs late

set_option maxHeartbeats 5200000 in
/-- Recover the packet operands of the charged emission. The tags, sparse
row widths, real control values and both physical banks have the exact
arguments used by the per-history terminal and directory theorems. -/
theorem locatedFrozenEmission_operands {latePins lateInner : ℕ} {Late : Type}
    (late : Wiring R r time latePins link lateInner n Late) :
    ∃ (vf : (sh).sites≤2^short) (cellsFit : cells+1<2^short) (extend : short≤w)
      (hs : ∀ j, ((prep).tags j).length≤ProgramSchemas.signedTagCapacity (e:=e))
      (hf : ∀ j, ((lastTape).tags j).length≤ProgramSchemas.signedTagCapacity (e:=e))
      (sitesFit : (sh).sites<2^w) (sw : ∀ j, (prep).width j≤w)
      (pad : (roster (sh).sites (prep) (lastTape)).length<2^w),
      let z := emission late
      let boxes := scheduledBoxes (dir) rfl (num) sitePos
      let tpl := template (prep) (lastTape) boxes hs hf
        (FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
        (FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
      let marked := BottomReports.BundleSort.markedDepth cells J
      let coreWords := Total tpl.publicDepth tpl.chunkDepth
      let ctrl : Fin 37 → Fin (2^w) := fun i => Fin.ofNat _ (z.task.controls i.val)
      let banks := z.task.cube.cellWriter initial.frame (RoutingOutputs.controlsBase z.destination cables cells J live) 0
      let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1))
      z.packetWords=coreWords ∧ z.indexBits=marked ∧
        z.outputs=signedGridOutputCount cables cells J live 37 coreWords+(2^marked+2^marked) ∧
        z.directories=frozenPacketDirectories tpl z.destination cables J live marked ∧
        HEq z.emitter (frozenPacketWithBundles (reserve:=profileCap) S G order position Unit late count owners vf
          (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells) cellsFit)) hg shortLink extend (dir) (num) sitePos extend
          z.task.cube.cellBank z.task.cube.cellStride z.task.p.privateGap desc hooks w ctrl hs hf extend sitesFit
          cellsFit sw pad z.destination (head*logWidth r n) banks marked (W.frozenBundleShapes position ((fan S)^T) copies)) := by
  classical
  let shape := inputs sitePos
  dsimp only at shape
  rw [←Nat.mul_assoc 6 (R+1) tiles,←Nat.mul_assoc 4 (R+1) tiles] at shape
  let hs := shape.2.2.2.2.choose
  let hf := shape.2.2.2.2.choose_spec.choose
  let dims := shape.2.2.2.2.choose_spec.choose_spec
  let room := shape.2.1
  exact ⟨room.2.2.2.2.2,room.2.2.2.2.1,room.2.2.2.1,hs,hf,dims.1,shape.2.2.1,dims.2.2.1,rfl,rfl,rfl,rfl,HEq.rfl⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

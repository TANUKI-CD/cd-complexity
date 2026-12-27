-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalSourceReportSparseLaunch
import OAI.Computability.BorderVNP.DiagonalAdmittedSourceCuts
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.DiagonalReturnedWriterReportFrame
import OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalCalendarFundedReportIntervals

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalPaidReturnedSparseFields.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Paying honest sparse rows using their actual ordered source spans -/

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SparseExterior RoutingISA.CompactMachine
open Cube.Physical DiagonalTallyCellReports DiagonalTallyAllocation CellSparse
open scoped Classical
set_option maxHeartbeats 1400000

variable {D R r literalWidth link V g edges entries desc w : ℕ}
    (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin edges)
    (head base : ℕ) (old : Memory w) (actual : Fin arena.fragments.cells → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
    {description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (banks : CellBanks.Layout) (alloc : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub m cs q description)
    (header : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (run : Returns prepareCellReports pub mac s m)
local_atom "mem" => readings run.val.2.2
local_atom "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local_atom "supplied" => fun n : ℕ => mem ((f).supplied+n)
local_atom "bank" => fillFree hg room input (fun _ => false)
local_atom "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local_atom "dir" => freeDirectory R r literalWidth link V g entries desc
local_atom "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local_atom "chosen" => (assignedReportReturnEquiv seed mac s).symm run

open RoutingISA.FragmentRows
set_option maxRecDepth 7200

include place alloc header in
/-- Before the full argument is available, the report's actual publication already proves
ordered spans. A proposed-row budget may use them to pay the genuine sparse row constructor. -/
theorem paid_returned_sparse_fields (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (e : SparseEmission arena f run.val.2.2 fits hCells) {team offsets ctl live ports : ℕ}
    (src : ReportAssignments cs) (returned : (assignedReportReturnEquiv seed mac s).symm run=src)
    (host : Fin cs.length → Fin arena.fragments.cells)
    (bankStart : banks.bankStart=arena.cube.cellBank) (stride : banks.stride=arena.cube.cellStride)
    (wiring : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin arena.fragments.cells, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1≤(pp j.val).2)
    (bases : ∀ v : Fin arena.fragments.cells, mem ((f).host.cells+2*v.val+1)=arena.cube.cellBank+v.val*arena.cube.cellStride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp arena.cube.cellBank arena.cube.cellStride
      input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (len : ((dir).directory pp lp).length<2^w)
    (words : ∀ j : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[j.val].words, x<2^w)
    (ptr : mem (head+8)=publication (head+8)) (total : mem (head+9)=publication (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=publication addr)
    {n : ℕ} (packet : Fin cs.length → CellSparse.Directory) (pw : Fin cs.length → ℕ)
    (hn : 1≤n) (hw : 0<w) (hw' : w≤n) (window : arena.p.scratchStride=SignedTaskArena.scratchWindow n) :
    let R := arena.controlRows team head offsets ctl live ports
    let count := R.toLayout.before (readings e.output) arena.cube.cells
    let proposed := fun i : Fin cs.length => src.val.get (Fin.cast src.length.symm i)
    ∀ (roster : count=cs.length),
    (∀ i : Fin count, (host (Fin.cast roster i)).val=RoutingISA.TypedTaskBuilder.globalCell R.toLayout (readings e.output) i.val) →
    (∀ i, let c := host i; let r := proposed i
      c.val=r.number ∧ actual c=run.val.2.2 ∧ mem ((f).host.cells+2*c.val+1)=r.external ∧ supplied c.val=r.supplied) →
    ((∀ i, SparseExterior.Ordered (supplied (host i).val) 0
        (spans ((f).stream mem) data (host i).val)) →
      ∀ i, let c := host i; let rr := proposed i
      let field : SparseExterior.Field := ⟨rr.supplied,spans ((f).stream mem) data c.val,rr.bits⟩
      (CompactFrame.pack w (Packet.input (packet i) (pw i) field.bytes)).length≤TeamScales.width n (1/2)) →
    ∃ rows : (j : Fin count) → SparseCell arena f run.val.2.2 data j.val,
      (∀ j,(rows j).number=host (Fin.cast roster j) ∧ (rows j).tail=(proposed (Fin.cast roster j)).bits) ∧
      ∀ i : Fin cs.length, let c := host i
        ((e.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports)
          rows c.val).field).values=
            List.ofFn (Placement.endSupply N cell c edgeID finProdFinEquiv.toEmbedding bank ends)++(proposed i).bits := by
  intro R count proposed roster order owned pay
  have sorted (i : Fin cs.length) := (published_report_spans (entries:=entries) (desc:=desc) N cell edgeID head base old
    run.val.2.2 actual hg room pp lp arena.cube.cellBank arena.cube.cellStride place input ends (host i)
    (proposed i).bits wiring counts privateAfter bases read original apart len words ptr total kept).1
  exact returned_sparse_fields (entries:=entries) (desc:=desc) arena N cell edgeID head base old actual hg room
    pp lp place input ends banks alloc seed header run fits hCells e src returned host bankStart stride wiring counts
    privateAfter bases read original apart len words ptr total kept packet pw hn hw hw' window roster order owned (pay sorted)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedSparseProposalFields.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Sparse rows of an actual routed proposal before the argument computation -/

namespace Diagonal.ExternalSew

open VPVNP BurstRAM Crossing Packing Packing.CellAddresses Packing.CellAddressPhysical
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep FragmentRows TypedTaskBuilder SignedTaskArena
open BorderVNP.Cube Physical Physical.NativeAssignments DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory
open CompactMachine SparseExterior CellMacro.Generator CellSparse
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200

variable {D R r literalW link V g edges entries desc pred w J : ℕ}
    (a : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin a.cube.cells) (edgeID : N.Edge ↪ Fin edges)
    (owners : (Cube.Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h) →
      Fin a.cube.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot a.cube.n a.cube.header.d a.cube.header.blocks (a.cube.h*a.cube.b))
    (labels : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin a.cube.cells) (bundle : Fin J → ReportBundle)
    (supply wire : ℕ → ℕ) (pp lp : ℕ → ℕ × ℕ)

local_atom "portEmbedding" =>
  (finProdFinEquiv.toEmbedding : FreeBlock R V ↪ Fin ((R+1)*V))
local_atom "received" =>
  routedReceivedRows a.cube owners labels charts home bundle supply wire
local notation3 (prettyPrint := false) "fragmentOf(" p ", " r ")" =>
  FragmentRows.Layout.fromFrame (readings p 0) (readings (r).val.2.2)
local notation3 (prettyPrint := false) "controlScan(" u ", " p ", " o ", " c ", " l ", " n ")" =>
  a.controlRows (u).val (readings p 0) o c l n
local notation3 (prettyPrint := false) "endDataAt(" g ", " room ", " bits ", " v ")" =>
  Fragments.endData N cell edgeID portEmbedding (fillFree g room bits (fun _ => false))
    (routedEnds N cell owners slot v)

/-- The selected signed source fields are determined by the physical report and fragment emission alone.
The paid bound can use the ordering of the actual spans already returned by the raw publication. -/
theorem routedSparseFieldsBeforeArguments (place : LivePlacement N cell edgeID portEmbedding lp)
    (privateAfter : ∀ (out : ℕ → ℕ) (supplied : ℕ),
       (∀ c : Fin a.cube.cells,out (supplied+c.val)=suppliedSize N cell c) →
       ∀ j : Fin entries,out (supplied+(pp j.val).1)≤(pp j.val).2)
    (widthEq : ∀ c : Fin a.cube.cells, supply c.val=suppliedSize N cell c)
    (v : Routed (b:=a.cube.b) (s:=a.cube.s) owners) (u : Fin (R+1))
    (src : ∀ t, ReportAssignments (((received v)).cells t))
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : RoutingISA.Bank w} {initial : Memory w}
    {banks : CellBanks.Layout} {cursor : ReportCursor}
    (report : Evaluator.Returns prepareCellReports pub mac bank initial)
    {ctl offsets liveBase portCount : ℕ}
    (hg : 0<g) (freeRoom : r*(2*literalW+R*link)≤V*g) (input : FreePort R r literalW → Bool)
    (seed : PreparedReportInput (l:=charts u) pub initial (((received v)).cells u) cursor ((freeDirectory R r literalW link
      V g entries desc)).description)
    (allocation : ReportAllocation a.before a.after banks (charts u) ((received v).cells u) cursor)
    (headers : CellPacket.WordsAt (readings initial) (charts u).headers (((received v).cells u).flatMap
      ReportCell.headerWords))
    (choice : (assignedReportReturnEquiv (w:=w) (l:=charts u) (cs:=(((received v)).cells u)) (q:=cursor)
      (description:=((freeDirectory R r literalW link V g entries desc)).description) (pub:=pub) (m:=initial) seed mac
        bank).symm report=src u)
    (fits : (fragmentOf(pub,report)).Fits w (readings report.val.2.2)) (cellsAt :
      a.fragments.cells=(fragmentOf(pub,report)).cells)
    (emission : SparseEmission a (fragmentOf(pub,report)) report.val.2.2 fits cellsAt)
    (ownerAfter : ∀ c : Fin a.cube.cells, (controlScan(u,pub,offsets,ctl,liveBase,portCount)).owner (readings
      emission.output) c.val=(((fun c : Fin a.cube.cells => owners v.1 (labels c (BorderVNP.Cube.Physical.chosen a.cube.b
      a.cube.s v.1)))) c).val)
    (bankStart : banks.bankStart=(a.cube).cellBank) (stride : banks.stride=(a.cube).cellStride)
    (wiring : Fragments.CableRows N cell edgeID portEmbedding (fragmentOf(pub,report)).host (readings report.val.2.2))
    (counts : ∀ c : Fin a.cube.cells, (readings report.val.2.2) ((fragmentOf(pub,report)).supplied+c.val)=suppliedSize N
      cell c)
    (bases : ∀ c : Fin a.cube.cells, (readings report.val.2.2)
      ((fragmentOf(pub,report)).host.cells+2*c.val+1)=(a.cube).cellBank+c.val*(a.cube).cellStride)
    (memories : Fin (R+1) → Memory w) (atTeam : memories u=report.val.2.2)
    (source : Fragments.SourceWords N cell edgeID portEmbedding hg freeRoom lp (a.cube).cellBank (a.cube).cellStride
      input (routedEnds N cell owners slot v) (fun c => readings (memories (((fun c : Fin a.cube.cells => owners v.1 (labels
        c (BorderVNP.Cube.Physical.chosen a.cube.b a.cube.s v.1)))) c))))
    {rawBase : ℕ} {placed : Memory w} {written : ℕ → ℕ} {I : Type*} [Fintype I]
    {host : I → Fin a.cube.cells} {index : I ↪ ℕ} {width : I → ℕ} {pinRegion : RoutingISA.Pins.Layout}
    (slotted : Evaluator.SlottedWriter a.cube (freeDirectory R r literalW link V g entries desc) pp lp pinRegion pub placed
      rawBase host index width)
    (retained : ReportWords a (readings pub 0) (readings (Directory.ISA.publish placed (readings pub 0) rawBase
      (((freeDirectory R r literalW link V g entries desc)).directory pp lp))) written (readings report.val.2.2) true)
    (arenaFit : (a.cube).stop<2^w)
    (packet : Fin ((received v).cells u).length → CellSparse.Directory) (pw : Fin ((received v).cells u).length → ℕ)
    (wordPos : 0<w) (wordFit : w≤pred+1) (scratch : a.p.scratchStride=SignedTaskArena.scratchWindow (pred+1))
    (pay : (∀ i : Fin ((received v).cells u).length, SparseExterior.Ordered ((readings report.val.2.2)
      ((fragmentOf(pub,report)).supplied+((received v).order ⟨u,i⟩).val)) 0
          (Fragments.spans ((fragmentOf(pub,report)).stream (readings report.val.2.2)) (endDataAt(hg,freeRoom,input,v))
            ((received v).order ⟨u,i⟩).val)) →
      (∀ i : Fin ((received v).cells u).length, (readings report.val.2.2) ((fragmentOf(pub,report)).supplied+((received
        v).order ⟨u,i⟩).val)=suppliedSize N cell ((received v).order ⟨u,i⟩)) →
      ∀ i, (CompactFrame.pack w (Packet.input (packet i) (pw i) ((⟨((src u).val.get (Fin.cast (src u).length.symm
        (i))).supplied,Fragments.spans ((fragmentOf(pub,report)).stream (readings report.val.2.2))
        (endDataAt(hg,freeRoom,input,v)) ((received v).order ⟨u,i⟩).val,((src u).val.get (Fin.cast (src u).length.symm
        (i))).bits⟩ : SparseExterior.Field)).bytes)).length≤TeamScales.width (pred+1) (1/2)) :
    let emitted := readings emission.output
    ∃ size : (controlScan(u,pub,offsets,ctl,liveBase,portCount)).before emitted
      (controlScan(u,pub,offsets,ctl,liveBase,portCount)).cells=((received v).cells u).length,
      ∃ rows : (i : Fin ((controlScan(u,pub,offsets,ctl,liveBase,portCount)).before emitted
        (controlScan(u,pub,offsets,ctl,liveBase,portCount)).cells)) → SparseCell a (fragmentOf(pub,report)) report.val.2.2
        (endDataAt(hg,freeRoom,input,v)) i.val,
        (∀ i,(rows i).number.val=globalCell (controlScan(u,pub,offsets,ctl,liveBase,portCount)).toLayout emitted i.val) ∧
        (∀ i,(rows i).number=((received v).order ⟨u,Fin.cast size i⟩) ∧ (rows i).tail=(((src u).val.get (Fin.cast (src
          u).length.symm (Fin.cast size i)))).bits) ∧
        (∀ i,(readings report.val.2.2) ((fragmentOf(pub,report)).supplied+(rows i).number.val)=supply (rows i).number.val) ∧
        ∀ i : Fin ((received v).cells u).length, let c := ((received v).order ⟨u,i⟩)
          ((emission.globalCells (a:=a) (team:=u.val) (frame:=(readings pub 0)) (offsets:=offsets) (ctl:=ctl)
            («live»:=liveBase)
            (ports:=portCount) rows c.val).field).values=List.ofFn ((pathSupply N cell edgeID portEmbedding owners slot
              (fillFree hg freeRoom input (fun _ => false)) v) c)++(((src u).val.get (Fin.cast (src u).length.symm
              (i)))).bits := by
  intro emitted
  obtain ⟨start,apart,len,wordsFit,ptr,counted,kept⟩ := retained.slottedPublication (a:=a) (freeDirectory R r literalW link
    V g entries desc) pp lp slotted rfl arenaFit
  have after := privateAfter (readings report.val.2.2) (fragmentOf(pub,report)).supplied counts
  let observed := fun c : Fin a.cube.cells => memories (((fun c : Fin a.cube.cells => owners v.1 (labels c
    (BorderVNP.Cube.Physical.chosen a.cube.b a.cube.s v.1)))) c)
  have ord := routed_emitted_ordinals a.cube owners labels charts home bundle supply wire v u
    (controlScan(u,pub,offsets,ctl,liveBase,portCount)) emitted ((received v).cells u)
    ⟨rfl,rfl⟩ rfl rfl ownerAfter
  obtain ⟨roster,eqLen,ordinal⟩ := ord
  have owns (i : Fin ((received v).cells u).length) :
      ((received v).order ⟨u,i⟩).val=(((src u).val.get (Fin.cast (src u).length.symm (i)))).number ∧ observed ((received
        v).order ⟨u,i⟩)=report.val.2.2 ∧
      (readings report.val.2.2) ((fragmentOf(pub,report)).host.cells+2*((received v).order ⟨u,i⟩).val+1)=(((src u).val.get
        (Fin.cast (src u).length.symm (i)))).external ∧ (readings report.val.2.2)
        ((fragmentOf(pub,report)).supplied+((received v).order ⟨u,i⟩).val)=(((src u).val.get (Fin.cast (src u).length.symm
        (i)))).supplied := by
    obtain ⟨number',external',supplied'⟩ := routedProposedCoordinates a.cube owners labels charts home bundle
      supply wire v u (src u) i
    have atOwner : (fun c : Fin a.cube.cells => owners v.1 (labels c (BorderVNP.Cube.Physical.chosen a.cube.b a.cube.s
      v.1))) ((received v).order ⟨u,i⟩)=u := receivedSourceRows_owner charts home bundle
      (fun c => owners v.1 (labels c (BorderVNP.Cube.Physical.chosen a.cube.b a.cube.s v.1)))
      (routedOwnerWord a.cube owners labels v) (routedOwnerWord_at a.cube owners labels v)
      (fun c => a.cube.cellBank+c*a.cube.cellStride) supply wire (fun _ _ _ _ => false) u i
    have key : observed ((received v).order ⟨u,i⟩)=report.val.2.2 := (congrArg memories atOwner).trans atTeam
    have naturalWidth := widthEq ((received v).order ⟨u,i⟩)
    exact ⟨number'.symm,key,(bases _).trans external'.symm,(counts _).trans (naturalWidth.symm.trans supplied'.symm)⟩
  obtain ⟨rows,indices,values⟩ := Fragments.paid_returned_sparse_fields (entries:=entries) («desc»:=desc)
    a N cell edgeID (readings pub 0) rawBase placed observed hg freeRoom pp lp place input (routedEnds N cell owners slot v)
      banks allocation seed headers
    report fits cellsAt emission (src u) choice (fun i => ((received v).order ⟨u,i⟩)) bankStart stride wiring counts after
      bases source start apart len
    wordsFit ptr counted kept packet pw (Nat.succ_pos pred) wordPos wordFit scratch roster ordinal owns
    (fun sorted => pay sorted (fun i => counts ((received v).order ⟨u,i⟩)))
  refine ⟨roster,rows,fun i => (congrArg Fin.val (indices i).1).trans (ordinal i),indices,?_,values⟩
  intro i
  exact (counts _).trans (widthEq (rows i).number).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedSparseProposalFields.lean
section

/-! # Sparse fields of a concrete selected report before its argument checker -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 9000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "C" => plan.compiled
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "budget" => boundaryBudget S mass
local_atom "word₀" => 60*logWidth r (k+1)
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "M" => (C).machine
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local_atom "gap" => parameters.privateGap
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local_atom "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local_atom "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local_atom "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local_atom "original" => originalDescriptionRows M leaf q deliveries rfl order
local_atom "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local_atom "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local_atom "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
local_atom "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local_atom "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local_atom "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local_atom "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local_atom "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local_atom "ch" => (groupedGridRows G₀ axes d order position copies).edge
local_atom "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)


local_atom "received" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin

open BurstRAM CompactMachine SparseExterior CellMacro.Generator
open FragmentRows TypedTaskBuilder SignedTaskArena
open Packing.RoutingOutputs CellAddressPhysical
open CellSparse
local_atom "literalW" => (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a)
local_atom "pp" => NativeDemands.privatePair net (B).cell (B).edgeID port deliveries original live gap
local_atom "lp" => NativeDemands.livePair net (B).cell (B).edgeID port deliveries original live gap

/-- Install the entire returned-row construction on this selected network, its native slot
injection, its received report chart and its actual slotted directory. A physical report
and its own fragment emission suffice for every proposal. -/
noncomputable abbrev issuedSparseFieldsBeforeArguments :=
  routedSparseFieldsBeforeArguments (r:=r) («literalW»:=literalW) (link:=link) (entries:=(deliveries).entries)
    («desc»:=desc) (pred:=k) (w:=rw) (task) net (B).cell (B).edgeID (B).owners (B).slot (packed).label
    charts home bundle supply wire pp lp
    (live_pair_slots (r:=r) (w:=literalW) (link:=link) («desc»:=desc) net (B).cell (B).edgeID port original gap)
    (fun out base counts j => (Nat.le_add_right _ _).trans
      (private_after_returned_supply net (B).cell (B).edgeID port deliveries original live gap out base counts j))
    (fun c => (FinalReports.bank_sizes net (B).cell (fun s => ((B).programs s).program) c).2.2)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

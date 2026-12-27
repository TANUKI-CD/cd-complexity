-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedSewnWireRoute
import OAI.Computability.BorderVNP.CubeTeamRawDeclaration
import OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsSources
import OAI.Computability.BorderVNP.DiagonalSignedPublicationPins
import OAI.Computability.BorderVNP.FiniteEvaluatorTaskReadback
import OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout
import OAI.Computability.BorderVNP.FragmentRows
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
import OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeBanksInputs.lean
section

/-! # Native cube inputs at the published vertex count

The count in frame word 46 indexes the true owned directory. Its native
word-sized owner numbers give exactly the same order as the finite greedy
owners. Each table lookup uses the three emitted words and the corresponding
routed selector and incident payloads, after the cell stage's actual writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical BigOperators

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "width" => bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "argument" => argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))

omit [Fintype F] in
/-- The native word comparison against the published numeric team identifier
keeps precisely the same ordered roles as the physical finite owner map. -/
theorem numbered_pairs : CubeVisits.teamList axis L.blocks number t.val = V.teamPairs R raw t := by
  unfold teamPairs CubeVisits.teamList
  apply List.flatMap_congr
  intro q _
  simp only [CubeVisits.teamRow,Function.comp_apply,Fin.val_inj]

omit [Fintype F] in
/-- The native emitted triples at the original word addresses are exactly the
three words of the actual semantic field visits, in their original order. -/
theorem team_triples (packetBase singleBase base : ℕ) (mem : Memory w)
    (emitted : let A := V.bankData R raw packetBase singleBase
      let xs := CubeVisits.teamList A.axis L.blocks number t.val
      ∀ j : Fin xs.length, (CubeTriple.visit A.packetBase width A.select A.demand A.supply (xs.get j)).tripleAt
        (readings mem) (base+3*j.val)) :
    ∀ j : Fin (V.teamPairs R raw t).length, (V.teamVisit R raw packetBase t j).tripleAt (readings mem) (base+3*j.val) := by
  let read := fun (pv : Packet L.dimension L.alphabet L.blocks × Vertex (L.dimension+1)) => V.visit R raw packetBase pv.1 pv.2
  let atRows (xs : List (Packet L.dimension L.alphabet L.blocks × Vertex (L.dimension+1))) :=
    ∀ j : Fin xs.length, (read (xs.get j)).tripleAt (readings mem) (base+3*j.val)
  change atRows (CubeVisits.teamList axis L.blocks number t.val) at emitted
  change atRows (V.teamPairs R raw t)
  exact V.numbered_pairs R raw t ▸ emitted

variable (packetBase : ℕ) (f : Frame) (count : f.count=(V.teamPairs R raw t).length)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (fresh dst : ℕ)

local notation "stop" => CubeConstants.arenaEnd fresh (CubeDeck.entry table)
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "frame" => CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply

/-- Concrete input of the installed evaluator, using the real published count. -/
noncomputable def cubeInputs : CubePacket.Inputs L.dimension L.bitWidth L.copies L.alternatives L.supply F :=
  CubeDeck.inputs table f fresh (fun i => V.teamVisit R raw packetBase t (Fin.cast count i)) dst D

local notation "Y" => cubeInputs V R raw t packetBase f count table fresh dst

omit [Fintype F] in
/-- The field product computed over the published count equals the product
over actual owned packet/vertex ranks, including an empty directory. -/
theorem cubeInputs_product (fixed : ∀ p, L.table p=table) :
    (∏ i, (Y).scalar i) = ∏ j : Fin (V.teamPairs R raw t).length, V.teamEntry R raw packetBase t j := by
  refine (Fintype.prod_equiv (finCongr count) _ _ fun i => ?_)
  change table ((V.teamVisit R raw packetBase t (Fin.cast count i)).entry D) = L.table _ _
  rw [fixed]
  congr 3

/-- The original shared image physically supplies the lookup, before any cell writes. -/
theorem cubeInputs_original {pub : Arg → Word w} {mem : Memory w} (singleBase : ℕ)
    (actual : CubeDeck.At table f fresh (readings mem)) (loaded : Frame.resident frame (readings pub) (readings mem))
    (emitted : ∀ j : Fin (V.teamPairs R raw t).length,
      (V.teamVisit R raw packetBase t j).tripleAt (readings mem) (f.triples+3*j.val))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=t → (V.bankData R raw packetBase singleBase).Holds mem x)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : stop ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors)
    (banksRoom : ∀ j, (V.teamVisit R raw packetBase t j).base+width ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argument ≤ dst)
    (room : dst+f.count < 2^w) :
    CubePacket.Prepared Y pub mem := by
  let visits (i : Fin f.count) := V.teamVisit R raw packetBase t (Fin.cast count i)
  exact CubeDeck.prepared table f fresh visits dst D pub mem actual loaded (fun i => emitted (Fin.cast count i))
    (fun i => V.team_banks R raw packetBase singleBase mem t views (Fin.cast count i)) tableWord dstWord
    frameRoom tableRoom tripleRoom (fun i => banksRoom (Fin.cast count i)) outputs separate room

/-- A single allocated deck protects its two literal words, its entire fixed
recipe column and the complete scalar table. The ordered triples and packet
banks occupy their own allocated source regions. -/
theorem cubeInputs_sources (l : TypedTaskBuilder.Layout) (deckRange : l.SourceRange fresh (stop-fresh))
    (tripleRange : l.SourceRange f.triples (3*f.count))
    (bankRange : ∀ j, l.SourceRange (V.teamVisit R raw packetBase t j).base width) : CubePacket.Sources Y l := by
  have ends : stop = fresh+2+(CubeConstants.recipes L.dimension L.bitWidth L.copies L.alternatives L.supply).length +
      2^argument := by simp only [CubeConstants.arenaEnd,CubeConstants.idBase,CubeConstants.ids,List.length_ofFn]
  have countPositive := Nat.two_pow_pos argument
  have piece (a k : ℕ) (lo : fresh ≤ a) (hi : a+k ≤ stop) : l.SourceRange a k := by
    have top := deckRange.end_le
    exact ⟨by omega,by rcases deckRange.calls with left|right <;> omega⟩
  refine ⟨piece fresh 1 le_rfl (by omega),piece (fresh+1) 1 (by omega) (by omega),
    piece (fresh+2) _ (by omega) (by omega),piece ptr _ (by unfold CubeConstants.idBase; omega) ?_,
    tripleRange,fun i => bankRange (Fin.cast count i)⟩
  unfold CubeConstants.idBase
  omega

/-- All lookup inputs are genuinely prepared in the final cell memory. The
source regions account for the common fixed deck, the emitted triples and the
addressable banks of the owned vertices. -/
theorem cubeInputs_prepared {pub : Arg → Word w} {mem : Memory w} {n : ℕ}
    (X : Cells.Inputs F) (cells : Cells.Prepared X pub mem n) (singleBase : ℕ)
    (actual : CubeDeck.At table f fresh (readings mem)) (loaded : Frame.resident frame (readings pub) (readings mem))
    (emitted : ∀ j : Fin (V.teamPairs R raw t).length,
      (V.teamVisit R raw packetBase t j).tripleAt (readings mem) (f.triples+3*j.val))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=t → (V.bankData R raw packetBase singleBase).Holds mem x)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : stop ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors)
    (banksRoom : ∀ j, (V.teamVisit R raw packetBase t j).base+width ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argument ≤ dst)
    (room : dst+f.count < 2^w)
    (deckRange : X.layout.SourceRange fresh (stop-fresh))
    (tripleRange : X.layout.SourceRange f.triples (3*f.count))
    (bankRange : ∀ j, X.layout.SourceRange (V.teamVisit R raw packetBase t j).base width) :
    CubePacket.Prepared Y pub (X.post mem) := by
  exact (V.cubeInputs_original R raw t packetBase f count table fresh dst singleBase actual loaded emitted
    views tableWord dstWord frameRoom tableRoom tripleRoom banksRoom outputs separate room).post X cells Y
    (V.cubeInputs_sources R raw t packetBase f count table fresh dst X.layout deckRange tripleRange bankRange)

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeBanksNative.lean
section

/-! # Preparing every routed field visit with the actual owned-group program

The physical traversal reads its delivered row inputs, makes the exact private
choices of the finite path, publishes the number of genuine vertices and
retains the static deck. Its returned memory and the length-only allocation
supply all lookup hypotheses needed before the field cell evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical Padding.Banks TeamRowSources
open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop : ℕ} {initial final : Memory w}

/-- Any allocated frame word except the owned count is unchanged after the physical traversal. -/
theorem Readback.field (h : Readback (l:=l) A owner power base stop initial final) (j : ℕ) (hj : j<112) (other : j≠46) :
    readings final (l.frame+j)=readings initial (l.frame+j) :=
  congrArg Fin.val (h.sourceWords _ (primary hj) (by omega))

/-- The primary frame becomes the genuine cube lookup frame when the count is published.
The original arbitrary count word is immaterial. -/
theorem Readback.resident (h : Readback (l:=l) A owner power base stop initial final) (f : Frame)
    {pub : Arg → Word w} (ptr : readings pub 0=l.frame)
    (count : f.count=(CubeVisits.teamList A.axis blocks owner l.teamID).length)
    (initialFrame : Frame.resident {f with count:=readings initial (l.frame+46)} (readings pub) (readings initial)) :
    f.resident (readings pub) (readings final) := by
  dsimp only [Frame.resident] at initialFrame ⊢
  rw [ptr] at initialFrame ⊢
  obtain ⟨_,tr,rec,ref,ds,z,o,wd,vt⟩ := initialFrame
  exact ⟨h.count.trans count.symm,(h.field 78 (by decide) (by decide)).trans tr,(h.field 79 (by decide) (by decide)).trans rec,
    (h.field 80 (by decide) (by decide)).trans ref,(h.field 45 (by decide) (by decide)).trans ds,
    (h.field 81 (by decide) (by decide)).trans z,(h.field 82 (by decide) (by decide)).trans o,
    (h.field 83 (by decide) (by decide)).trans wd,(h.field 84 (by decide) (by decide)).trans vt⟩

end FiniteEvaluator.CubeTriple

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))

/-- Place the paper's finite packet plan in the native length-only routing arena.
The secondary header starts immediately after the supplied geometry allocation. -/
def planArena (L : FieldPacketPlan N F) (R header profile cells cables maxRows stride : ℕ) : CubeArena.Layout :=
  ⟨⟨header,L.alphabet,L.dimension+1,L.blocks,profile,declarationCap L.dimension L.alphabet L.blocks L.bitWidth L.copies L.supply⟩,
    L.dimension,L.bitWidth,L.copies,L.alternatives,L.supply,cells,cables,maxRows,R+1,stride⟩

variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Arg → Word w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local notation "packetBase" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "singleBase" => CubeArena.Layout.singleBank arena
local notation "A" => bankData V R raw packetBase singleBase
local notation "scan" => CubeArena.Layout.scanner arena (Fin.val (pub 0)) (Fin.val t) (Fin.val axis) (CubeArena.Layout.rowSelectorBits arena)
local notation "vBase" => CubeArena.Layout.vertexBase arena
local notation "publicBase" => CubeArena.Layout.publicBase arena
local notation "power" => CubeArena.Layout.powerBase arena
local notation "fresh" => CubeArena.Layout.stop arena
local notation "f" => CubeAllocation.frame arena table B l sw bw (List.length (teamPairs V R raw t))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (CubeAllocation.after arena table B l sw bw)
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "Y" => cubeInputs V R raw t packetBase f rfl table fresh dst

/-- Original cube precondition and allocated sources at any genuine readback,
also for an inverse-reconstructed physical history. -/
theorem cube_ready_of_readback (initial mem : Memory w)
    (h : CubeTriple.Readback (l:=scan) A number power vBase publicBase initial mem)
    (boot : CubeDeck.At table f fresh (readings initial))
    (initialFrame : Frame.resident {f with count:=readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47)=ptr) (dstWord : readings initial ((pub 0).val+71)=dst)
    (first : (pub 0).val+112 ≤ header) (word : (CubeAllocation.after arena table B l sw bw).packed ≤ 2^w) :
    CubePacket.Prepared Y pub mem ∧ CubePacket.Sources Y (CubeAllocation.tasks arena table B l sw bw) := by
  have ordered := V.numbered_pairs R raw t
  have cap := CubeAllocation.team_count arena axis number t.val
  have length := congrArg List.length ordered
  have bounded : (V.teamPairs R raw t).length ≤ (arena).vertexCap := length.symm ▸ cap
  have place : publicBase ≤ fresh := by
    have ss := (arena).separated
    have pair : (arena).pairBase ≤ (arena).cellBank := Nat.le_add_right ..
    exact ss.2.2.2.1.trans (pair.trans ss.2.2.2.2.2)
  have triple := V.team_triples R raw t packetBase singleBase vBase mem h.triples
  have views x (who : V.owners R raw.1.1 (x.row axis).1=t) := h.views x (congrArg Fin.val who)
  have deck := h.deck table f f fresh place boot
  have frame := h.resident f (pub:=pub) rfl length.symm initialFrame
  have room := CubeAllocation.rooms arena table B l sw bw A rfl bounded first word
  obtain ⟨frameRoom,deckRoom,tripleRoom,bankRoom,descs,refs,endWord⟩ := room
  have regions := CubeAllocation.sources arena table B l sw bw A rfl bounded
  exact ⟨V.cubeInputs_original R raw t packetBase f rfl table fresh dst singleBase deck frame triple views
    ((h.field 47 (by decide) (by decide)).trans tableWord) ((h.field 71 (by decide) (by decide)).trans dstWord)
    frameRoom deckRoom tripleRoom (fun j => bankRoom ((V.teamPairs R raw t).get j).1) descs refs endWord,
    V.cubeInputs_sources R raw t packetBase f rfl table fresh dst _ regions.1 regions.2.1
      (fun j => regions.2.2 ((V.teamPairs R raw t).get j).1)⟩

/-- The native outer loop consumes the original private routed word and returns
with the actual cube inputs ready for evaluation in shared memory. Both the
pre-cell lookup precondition and all regions protected during the cell stage
come from this run and the jointly allocated address space. -/
theorem owned_cube_ready (mac : TeamOpcode.Macros w 8) (r : Bank w) (initial : Memory w)
    (actual claimed : ℕ) (rows : Sym2 (Fin L.alphabet) → Fin (L.dimension+1) → ℕ)
    (setup : TeamRows.PhysicalSetup (l:=scan) A number power vBase publicBase actual claimed rows pub initial)
    (boot : CubeDeck.At table f fresh (readings initial))
    (initialFrame : Frame.resident {f with count:=readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47)=ptr) (dstWord : readings initial ((pub 0).val+71)=dst)
    (first : (pub 0).val+112 ≤ header) (word : (CubeAllocation.after arena table B l sw bw).packed ≤ 2^w) :
    let tape := (((Scatter.nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1)) raw.1.2).2 t).val
    Owned.TraceRun pub mac (TeamRows.ownedGroups L.dimension L.bitWidth L.copies L.alternatives L.supply)
      r initial tape (4+(TeamRows.ticks scan (TeamRows.wordOwner number)
        (TeamRows.physicalCostAt scan L.blocks L.bitWidth L.copies L.alternatives L.supply axis)+11))
      (fun _ mem => CubePacket.Prepared Y pub mem ∧ CubePacket.Sources Y (CubeAllocation.tasks arena table B l sw bw)) := by
  intro tape
  have run := CubeTriple.native_run setup mac r
  have script := V.team_tape R raw t scan rfl rfl packetBase singleBase
  rw [show tape = _ from script]
  apply run.mono le_rfl
  intro _ mem h
  exact V.cube_ready_of_readback R raw t header profile cells cables maxRows stride table B l sw bw pub
    initial mem h boot initialFrame tableWord dstWord first word

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeReadLocation.lean
section

/-! # Every live cube operand in the length-only allocation

A later host or task write can affect the cube only at an actual lookup frame
word, an address in the packet/triple region, or a word in the installed
fixed field deck. The physical receiving-cell bank lies between the last
two intervals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation DiagonalTallyPacketEmit
open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
open private packet_end_le from OAI.Computability.BorderVNP.CubeScatterRawCopy

variable {F : Type*} [Fintype F] {w : ℕ} (a : CubeArena.Layout)
variable (table : TableEntry a.n a.b a.h a.K a.s → F) (B : Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)

local notation "deckEnd" => CubeConstants.arenaEnd a.stop (CubeDeck.entry table)
local notation "width" => bankWidth a.n a.b a.h a.K a.s

omit [Fintype F] in
/-- Lookup addresses depend only on the physical vertex triples and the shape of the
fixed deck. The stored words may encode arbitrary scalar positions. -/
theorem read_location_numbered (ids : TableEntry a.n a.b a.h a.K a.s → ℕ) (f : Frame) (dst : ℕ) (tripleBase : f.triples=a.vertexBase)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase=a.header.packetBase) (cap : f.count ≤ a.vertexCap)
    (visits : Fin f.count → Visit a.n a.b a.h a.K a.s) (banks : ∀ i, ∃ p, (visits i).base=A.packetAddr p)
    (demand : ℕ) (pub : Arg → Word w) {addr : ℕ}
    (read : CubePacket.ReadAt
      (CubeDeck.inputs table f a.stop visits dst demand) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (a.header.packetBase ≤ addr ∧ addr<a.cellBank) ∨ (a.stop ≤ addr ∧ addr<CubeConstants.arenaEnd a.stop ids) := by
  have deck : (CubeConstants.arenaEnd a.stop ids) = a.stop+2+(CubeConstants.recipes a.n a.b a.h a.K a.s).length + 2^argumentWidth a.n a.b a.h a.K a.s := by
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase,CubeConstants.ids,List.length_ofFn]
  have positive := Nat.two_pow_pos (argumentWidth a.n a.b a.h a.K a.s)
  have sep := a.separated
  have pack : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right ..
  have packets : a.packetEnd ≤ a.singleBank := by unfold CubeArena.Layout.singleBank; omega
  have publicBelow : a.publicBase ≤ a.cellBank := sep.2.2.2.1.trans (Nat.le_add_right ..)
  have tops : a.vertexBase+3*f.count ≤ a.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _
  cases read with
  | frame j hj => exact .inl ⟨j,hj,rfl⟩
  | zero =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ a.stop ∧ a.stop < (CubeConstants.arenaEnd a.stop ids)
    omega
  | one =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ a.stop+1 ∧ a.stop+1 < (CubeConstants.arenaEnd a.stop ids)
    omega
  | recipe j bound =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ a.stop+2+j ∧ a.stop+2+j<(CubeConstants.arenaEnd a.stop ids)
    omega
  | value j bound =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ CubeConstants.idBase a.stop a.n a.b a.h a.K a.s+j ∧
      CubeConstants.idBase a.stop a.n a.b a.h a.K a.s+j < (CubeConstants.arenaEnd a.stop ids)
    unfold CubeConstants.idBase
    omega
  | triple j bound =>
    apply Or.inr ∘ Or.inl
    change a.header.packetBase ≤ f.triples+j ∧ f.triples+j<a.cellBank
    rw [tripleBase]
    change j < 3*f.count at bound
    omega
  | bank i j bound =>
    apply Or.inr ∘ Or.inl
    change a.header.packetBase ≤ (visits i).base+j ∧ (visits i).base+j<a.cellBank
    obtain ⟨p,hp⟩ := banks i
    rw [hp]
    have upper := packet_end_le A p
    rw [placed] at upper
    change A.packetAddr p+width ≤ a.packetEnd at upper
    have lo : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
    rw [placed] at lo
    omega

/-- The only three regions reached by the actual allocated finite-field cube lookup. -/
theorem read_location_frame (f : Frame) (dst : ℕ) (tripleBase : f.triples=a.vertexBase)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase=a.header.packetBase) (cap : f.count ≤ a.vertexCap)
    (visits : Fin f.count → Visit a.n a.b a.h a.K a.s) (banks : ∀ i, ∃ p, (visits i).base=A.packetAddr p)
    (demand : ℕ) (pub : Arg → Word w) {addr : ℕ}
    (read : CubePacket.ReadAt
      (CubeDeck.inputs table f a.stop visits dst demand) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (a.header.packetBase ≤ addr ∧ addr<a.cellBank) ∨ (a.stop ≤ addr ∧ addr<deckEnd) :=
  read_location_numbered a table (CubeDeck.entry table) f dst tripleBase A placed cap visits banks demand pub read

/-- The original contiguous task reservation is a specialization of the same lookup read geometry. -/
theorem read_location (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase=a.header.packetBase) {count : ℕ} (cap : count ≤ a.vertexCap)
    (visits : Fin count → Visit a.n a.b a.h a.K a.s) (banks : ∀ i, ∃ p, (visits i).base=A.packetAddr p)
    (demand : ℕ) (pub : Arg → Word w) {addr : ℕ}
    (read : CubePacket.ReadAt
      (CubeDeck.inputs table (frame a table B l sw bw count) a.stop visits (after a table B l sw bw).ids demand) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (a.header.packetBase ≤ addr ∧ addr<a.cellBank) ∨ (a.stop ≤ addr ∧ addr<deckEnd) :=
  read_location_frame a table (frame a table B l sw bw count) (after a table B l sw bw).ids rfl A placed cap visits banks demand pub read

end FiniteEvaluator.CubeAllocation

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical FiniteEvaluator RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ) (pub : Arg → Word w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "packetBase" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "fresh" => CubeArena.Layout.stop arena
local notation "f" => CubeAllocation.frame arena table B l sw bw (List.length (teamPairs V R raw t))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (CubeAllocation.after arena table B l sw bw)
local notation "Y" => cubeInputs V R raw t packetBase f rfl table fresh dst

/-- This three-way classification holds at every authentic raw word assignment,
using the native team count and true packet addresses. -/
theorem cubeRead_location {addr : ℕ} (read : CubePacket.ReadAt Y pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (packetBase ≤ addr ∧ addr < (arena).cellBank) ∨ (fresh ≤ addr ∧ addr < CubeConstants.arenaEnd fresh (CubeDeck.entry table)) := by
  let A := V.bankData R raw packetBase (arena).singleBank
  have count := CubeAllocation.team_count arena (chosen L.bitWidth L.supply raw.1.1) (Fin.val ∘ V.owners R raw.1.1) t.val
  have bounded : (V.teamPairs R raw t).length ≤ (arena).vertexCap :=
    (congrArg List.length (V.numbered_pairs R raw t)).symm ▸ count
  exact CubeAllocation.read_location arena table B l sw bw A rfl bounded (V.teamVisit R raw packetBase t)
    (fun i => ⟨((V.teamPairs R raw t).get i).1,rfl⟩) D pub read

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeOpenSuffix.lean
section

/-! # Physical cube operands across the four instructions following ownership

The padding test reads memory without changing it. The host scatter writes
only its owned cable intervals. The stable bundle directory writes ranges and
bundle rows. The control producer writes the four- and six-word owned tables
and frame word 90. These actual images leave the cube operands available
before the subsequent private report preparation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube Packing

/-- The four fixed instructions following the completed native vertex scan. -/
def code : Code := .block [Padding.verify,HostScatter.program,BundleDirectory.program,CellControlRows.program]

/-- Actual marker-sorted bundle groups and the true tables addressed by the suffix. -/
structure Inputs where
  /-- The stable producer's input and output addresses. -/
  bundles : BundleDirectory.Layout
  /-- Original six-word headers in each cell's sorted order. -/
  groups : ℕ → List BottomReports.BundleHeader
  /-- Width of the physical sorted array. -/
  sortWidth : ℕ
  /-- Addresses of the six-word and four-word per-owned-cell control rows. -/
  control : CellControlRows.Layout

variable {w : ℕ} (H : Inputs) (base : ℕ) (initial : ℕ → ℕ)

/-- The real cable copy into the endpoint cells, after the read-only padding test. -/
def hostImage :=
  let host := HostScatter.Layout.fromFrame base initial
  host.prefix initial host.count

/-- The marker-free bundle table and range stores occur after the cable copies. -/
def Inputs.bundleImage := H.bundles.image H.groups (hostImage base initial) H.bundles.cells

/-- Final image includes the common owned-cell count published in frame word 90. -/
def Inputs.image := H.control.published (H.bundleImage base initial)

/-- Numerical and physical input premises of the four native subroutines, using
the actual preceding writer's image at each boundary. -/
structure Ready (w : ℕ) : Prop where
  paddingHeader : Padding.HeaderFits w base initial
  padding : (Padding.Layout.fromFrame base initial).Fits w initial
  host : (HostScatter.Layout.fromFrame base initial).Fits w initial
  frameRoom : base+94 < 2^w
  headerRoom : initial (base+63)+8 < 2^w
  bundleLoaded : H.bundles.loaded base (hostImage base initial)
  bundleFit : H.bundles.Fits w H.sortWidth
  sections : H.bundles.Sections H.groups H.sortWidth (hostImage base initial)
  total : BundleDirectory.«prefix» H.groups H.bundles.cells=H.bundles.bundles
  controlBase : H.control.frame=base
  fields : H.control.Fields (H.bundleImage base initial)
  controls : H.control.Room w

/-- Chronological bound on this suffix, charging the true local widths and group counts. -/
def Inputs.cost :=
  let p := Padding.Layout.fromFrame base initial
  let h := HostScatter.Layout.fromFrame base initial
  p.budget initial + (68+82*h.count+22*h.incident initial +
    (BundleDirectory.setup.slots+16*H.bundles.cells+30*H.bundles.bundles+1 +
      (CellControlRows.setup.slots+H.control.cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots)))

variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {mem : Memory w}

/-- The four actual programs return exactly when the checked padding is valid,
and every successful chronology produces the same computed word image. -/
theorem run (ready : Ready H (pub 0).val (readings mem) w) :
    TestRun pub mac code s mem (H.cost (pub 0).val (readings mem))
      ((Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
      (fun z => z.mem=H.image (pub 0).val (readings mem)) := by
  let init := readings mem
  let pos := (pub 0).val
  let host := HostScatter.Layout.fromFrame pos init
  let bound := 68+82*host.count+22*host.incident init
  let bundleCost := BundleDirectory.setup.slots+16*H.bundles.cells+30*H.bundles.bundles+1
  let ctlCost := CellControlRows.setup.slots+H.control.cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots
  let write (t : Bank w) (mt : Memory w) (eq : readings mt=H.bundleImage pos init) :
      BoundedRun pub mac CellControlRows.program t mt ctlCost (fun z => z.mem=H.image pos init) := by
    have r := CellControlRows.program_run pub mac t mt H.control ready.controlBase.symm (eq ▸ ready.fields) ready.controls
    exact r.mono le_rfl (fun _ hz => hz.trans (congrArg H.control.published eq))
  have next (t : Bank w) (mt : Memory w) (eq : readings mt=hostImage pos init) :
      BoundedRun pub mac (.seq BundleDirectory.program CellControlRows.program) t mt (bundleCost+ctlCost)
        (fun z => z.mem=H.image pos init) := by
    have r := BundleDirectory.program_runs pub mac t mt H.bundles H.groups (eq ▸ ready.bundleLoaded)
      ready.bundleFit (eq ▸ ready.sections) ready.total
    exact r.seq (fun u mu he => write u mu (he.trans (congrArg (fun x => H.bundles.image H.groups x H.bundles.cells) eq)))
  have cable (t : Bank w) (mt : Memory w) (eq : readings mt=init) :
      BoundedRun pub mac (.seq HostScatter.program (.seq BundleDirectory.program CellControlRows.program)) t mt
        (bound+(bundleCost+ctlCost)) (fun z => z.mem=H.image pos init) := by
    have r := HostScatter.run_fromFrame pub mac t mt (eq ▸ ready.host) ready.frameRoom (eq ▸ ready.headerRoom)
    rw [eq] at r
    exact r.seq (fun u mu he => next u mu he.2.2)
  have pad := Padding.test_verify pub mac s mem pos rfl ready.paddingHeader ready.padding
  apply (pad.seq (fun t mt h => (cable t mt h).asTest (by decide))).mono le_rfl (by simp only [and_true,pos]) (fun _ h => h)

/-- An address outside the actual host-cable intervals, both bundle tables and
both control tables plus the published count survives the entire suffix. -/
theorem image_outside (a : ℕ)
    (cables : let h := HostScatter.Layout.fromFrame base initial
      ∀ i < h.count, ∀ side, h.Owned initial i side → a < h.dest initial i side ∨ h.dest initial i side+h.width initial i ≤ a)
    (ranges : a < H.bundles.ranges ∨ H.bundles.ranges+2*H.bundles.cells ≤ a)
    (rows : a < H.bundles.output ∨ H.bundles.output+6*BundleDirectory.«prefix» H.groups H.bundles.cells ≤ a)
    (ctrl : ¬H.control.outputs a) : H.image base initial a=initial a := by
  have count : a≠H.control.frame+90 := fun eq => ctrl (.inr (.inr eq))
  rw [Inputs.image,CellControlRows.Layout.published,Function.update_of_ne count,CellControlRows.image_outside H.control _ le_rfl ctrl,
    Inputs.bundleImage,H.bundles.image_outside H.groups _ H.bundles.cells a ranges rows]
  exact HostScatter.Layout.prefix_outside _ _ _ _ cables

/-- The four actual output arrays of the bundle and control producers begin
at or above the end of the immutable cube deck. -/
structure AfterDeck (deckEnd : ℕ) : Prop where
  ranges : deckEnd ≤ H.bundles.ranges
  bundles : deckEnd ≤ H.bundles.output
  four : deckEnd ≤ H.control.four
  six : deckEnd ≤ H.control.six

/-- The length-only report and task allocation places these four arrays after
the installed cube deck, for all possible reached local lengths. -/
theorem afterDeck_of_allocation {deckEnd : ℕ} (a : DiagonalTallyAllocation.BeforeTasks)
    (allocated : deckEnd ≤ a.start) (range : H.bundles.ranges=a.ranges) (bundle : H.bundles.output=a.bundleTable)
    (four : H.control.four=a.four) (six : H.control.six=a.six) : AfterDeck H deckEnd := by
  constructor
  all_goals
    simp only [range,bundle,four,six,DiagonalTallyAllocation.BeforeTasks.bundleTable,
    DiagonalTallyAllocation.BeforeTasks.ranges,DiagonalTallyAllocation.BeforeTasks.six,
    DiagonalTallyAllocation.BeforeTasks.four,DiagonalTallyAllocation.BeforeTasks.merged,
    DiagonalTallyAllocation.BeforeTasks.counters,DiagonalTallyAllocation.BeforeTasks.supplement,
    DiagonalTallyAllocation.BeforeTasks.tailWidths]
    omega

variable {F : Type*} [Fintype F] {n b h K d : ℕ}
variable (P : CubePacket.Inputs n b h K d F) (a : CubeArena.Layout) (deckEnd : ℕ)

omit [Fintype F] in
/-- Every genuine returning path of the four-stage suffix preserves the cube's
actual addressed words. The host writes only inside its assigned receiving cells.
The two row producers write above the deck and publish only frame word 90. -/
theorem cube_words (ready : Ready H (pub 0).val (readings mem) w)
    {es t mt} (returned : Runs pub mac code s mem es t mt)
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd)
    (location : ∀ x, CubePacket.ReadAt P pub x →
      (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
        (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd))
    (hostDest : let host := HostScatter.Layout.fromFrame (pub 0).val (readings mem)
      ∀ i < host.count, ∀ side, host.Owned (readings mem) i side →
        a.cellBank ≤ host.dest (readings mem) i side ∧ host.dest (readings mem) i side+host.width (readings mem) i ≤ a.stop)
    (allocated : AfterDeck H deckEnd) : ∀ x, CubePacket.ReadAt P pub x → mt x=mem x := by
  have image : readings mt = H.image (pub 0).val (readings mem) := ((run H ready).sound returned).2
  have first : a.header.packetBase ≤ a.cellBank := by
    have p : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right ..
    have row := a.separated
    have last : a.pairBase ≤ a.cellBank := Nat.le_add_right ..
    omega
  have cellsEnd : a.cellBank ≤ a.stop := Nat.le_add_right ..
  intro x hx
  have marked := location x hx
  have whereAt : (x<a.cellBank ∨ a.stop ≤ x) ∧ x<deckEnd ∧ x ≠ (pub 0).val+90 := by
    rcases marked with ⟨j,hj,rfl⟩ | ⟨lo,hi⟩ | ⟨lo,hi⟩
    · simp [CubePacket.frameWords] at hj; omega
    · omega
    · omega
  apply Fin.ext
  change readings mt x = readings mem x
  rw [image]
  apply image_outside H (pub 0).val (readings mem) x
  · dsimp only
    intro i hi side own
    obtain ⟨start,endAt⟩ := hostDest i hi side own
    rcases whereAt.1 with lt|le
    · exact .inl (lt.trans_le start)
    · exact .inr (endAt.trans le)
  · exact .inl (whereAt.2.1.trans_le allocated.ranges)
  · exact .inl (whereAt.2.1.trans_le allocated.bundles)
  · have four := allocated.four
    have six := allocated.six
    have eq := ready.controlBase
    simp only [CellControlRows.Layout.outputs,eq]
    omega

/-- The lookup precondition produced by the genuine owned-group return still
holds after padding, cable scatter, stable bundle compaction and cell controls. -/
theorem preserve (original : CubePacket.Prepared P pub mem) (ready : Ready H (pub 0).val (readings mem) w)
    {es t mt} (returned : Runs pub mac code s mem es t mt)
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd)
    (location : ∀ x, CubePacket.ReadAt P pub x →
      (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
        (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd))
    (hostDest : let host := HostScatter.Layout.fromFrame (pub 0).val (readings mem)
      ∀ i < host.count, ∀ side, host.Owned (readings mem) i side →
        a.cellBank ≤ host.dest (readings mem) i side ∧ host.dest (readings mem) i side+host.width (readings mem) i ≤ a.stop)
    (allocated : AfterDeck H deckEnd) : CubePacket.Prepared P pub mt :=
  original.transfer P (cube_words H P a deckEnd ready returned low past location hostDest allocated)

end FiniteEvaluator.OpenSuffix

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeOpenLayouts.lean
section

/-! # Signed addresses of the two directory writers after the host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing DiagonalTallyAllocation FiniteEvaluator

variable (t : Layout)

/-- Pointers from signed controls 18–21 and the true frame bundle and cell counts. -/
noncomputable def Layout.bundleLayout (frame control bundles : ℕ) : BundleDirectory.Layout :=
  ⟨frame,control,t.cube.cells,bundles,t.before.ranges,t.before.bundleTable,t.p.bundlePayload,t.p.bundleInverse⟩

/-- Native per-owned-cell controls use the same geometry, receiving banks, and
report reservations as the subsequent signed task and scanner. -/
noncomputable def Layout.controlRows (team frame offsets control live ports : ℕ) : CellControlRows.Layout :=
  { t.tasks team frame offsets control with
    ports := ports, live := live, four := t.before.four, supplemental := t.before.supplement,
    stride := t.before.bound.supplementStride, counters := t.before.counters, merged := t.before.merged,
    reportWords := 1+t.before.bound.gadgets*(1+t.before.bound.countWidth), six := t.before.six,
    ranges := t.before.ranges }

/-- The bundle groups of the fixed native suffix follow the geometry sort's stable
source order, including empty cells. -/
noncomputable def Layout.openInputs (team frame offsets control live ports bundles b : ℕ)
    (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BottomReports.BundleHeader) : OpenSuffix.Inputs :=
  ⟨t.bundleLayout frame control bundles,BundleDirectory.groups owner header,2^b,
    t.controlRows team frame offsets control live ports⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSignedCubeAllocation.lean
section

/-! # Field lookup addresses in the signed evaluator's physical allocation

Its task and lookup buffers follow the full compressed-fragment allocation,
the report metadata and the actual private task windows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
open FiniteEvaluator VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyPacketEmit
open private packet_end_le from OAI.Computability.BorderVNP.CubeScatterRawCopy

/-- The field lookup frame at the actual post-fragment task pointers. -/
noncomputable def Layout.lookupFrame (l : Layout) (count : ℕ) : Frame :=
  ⟨count,l.cube.vertexBase,l.cube.stop+2,l.after.lookupRefs,l.after.lookupRows,l.cube.stop,l.cube.stop+1,
    argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s,Fintype.card (Vertex (l.cube.n+1))⟩

variable (l : Layout)

private theorem lookup_order : l.cube.header.header ≤ l.cube.header.packetBase ∧
    l.cube.header.packetBase ≤ l.cube.packetEnd ∧ l.cube.packetEnd ≤ l.cube.vertexBase ∧
    l.cube.publicBase ≤ l.cube.stop ∧ l.cube.stop ≤ CubeConstants.arenaEnd l.cube.stop l.id ∧
    CubeConstants.arenaEnd l.cube.stop l.id ≤ l.before.limit ∧ l.before.limit ≤ l.after.start := by
  have parts := l.cube.separated
  have before : l.before.start ≤ l.before.limit := by rw [BeforeTasks.footprint]; omega
  refine ⟨?_,Nat.le_add_right ..,?_,parts.2.2.2.1.trans ((Nat.le_add_right ..).trans parts.2.2.2.2.2),
    ?_,l.constants_le_before.trans before,?_⟩
  · unfold CubeHeaderInstall.Inputs.packetBase; omega
  · apply le_trans _ parts.2.1
    unfold CubeArena.Layout.singleBank
    omega
  · unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  · dsimp only [Layout.after,TypedTaskBuilder.Layout.windowsEnd]; omega

/-- The live triples and all packet payloads are below the installed field deck. The
real fragment area, report metadata and private tasks then separate that deck from
the actual generated descriptor, reference and ID arrays. -/
theorem Layout.lookup_rooms {w base count : ℕ}
    (A : Data l.cube.n l.cube.header.d l.cube.header.blocks l.cube.b l.cube.h l.cube.K l.cube.s)
    (placed : A.packetBase = l.cube.header.packetBase) (tripleCap : count ≤ l.cube.vertexCap)
    (reportCap : count ≤ l.p.report.vertices) (digits : argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s ≤ l.p.report.cubeWidth)
    (primary : base+112 ≤ l.cube.header.header) (fit : l.after.packed ≤ 2^w) :
    let f := l.lookupFrame count
    base+112 ≤ l.cube.stop ∧ CubeConstants.arenaEnd l.cube.stop l.id ≤ f.descriptors ∧
      f.triples+3*f.count ≤ f.descriptors ∧
      (∀ p, A.packetAddr p+bankWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s ≤ f.descriptors) ∧
      f.descriptors+2*f.count ≤ f.refs ∧ f.refs+f.count*f.width ≤ l.after.ids ∧ l.after.ids+f.count < 2^w := by
  intro f
  obtain ⟨head,pack,ends,pub,deck,limit,tasks⟩ := lookup_order l
  have high : l.cube.vertexBase+3*count ≤ l.cube.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 tripleCap) _
  have verts : l.cube.vertexBase ≤ l.cube.publicBase := Nat.le_add_right ..
  have cap : count ≤ l.after.bound.vertices := reportCap
  have separate := l.after.lookup_separated cap
  have space : f.refs+count*f.width ≤ f.refs+count*l.after.bound.cubeWidth :=
    Nat.add_le_add_left (Nat.mul_le_mul_left count digits) _
  change base+112 ≤ l.cube.stop ∧ CubeConstants.arenaEnd l.cube.stop l.id ≤ l.after.start ∧
    l.cube.vertexBase+3*count ≤ l.after.start ∧ (∀ p, A.packetAddr p+_ ≤ l.after.start) ∧ _ ∧ _ ∧ _
  refine ⟨by omega,by omega,by omega,?_,separate.1,space.trans separate.2.1,separate.2.2.1.trans_le fit⟩
  intro p
  have bound := packet_end_le A p
  rw [placed] at bound
  change A.packetAddr p+_ ≤ l.cube.packetEnd at bound
  omega

/-- All lookup inputs precede the genuine signed team's call and task outputs. -/
theorem Layout.lookup_sources {count : ℕ} (team frame offsets control : ℕ)
    (A : Data l.cube.n l.cube.header.d l.cube.header.blocks l.cube.b l.cube.h l.cube.K l.cube.s)
    (placed : A.packetBase = l.cube.header.packetBase) (cap : count ≤ l.cube.vertexCap) :
    let t := l.tasks team frame offsets control
    let endDeck := CubeConstants.arenaEnd l.cube.stop l.id
    t.SourceRange l.cube.stop (endDeck-l.cube.stop) ∧ t.SourceRange l.cube.vertexBase (3*count) ∧
      ∀ p, t.SourceRange (A.packetAddr p) (bankWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s) := by
  intro t endDeck
  obtain ⟨_,_,ends,pub,deck,limit,_⟩ := lookup_order l
  have bound : l.cube.vertexBase+3*count ≤ l.cube.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 cap) _
  have keep (base len : ℕ) (low : base+len ≤ l.before.limit) : t.SourceRange base len :=
    ⟨low.trans (by dsimp [t,Layout.tasks,TypedTaskBuilder.Layout.windows]; omega),.inl low⟩
  refine ⟨keep _ _ (by dsimp only [endDeck]; omega),keep _ _ (by omega),fun p => keep _ _ ?_⟩
  have packet := packet_end_le A p
  rw [placed] at packet
  change A.packetAddr p+_ ≤ l.cube.packetEnd at packet
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeOpenControls.lean
section

/-! # Reading the two marked sort banks and the signed controls after host scatter

Only the physical endpoint cells are written by the host copy. The compact
bundle producer then writes the allocated range and row tables. Consequently
the geometry's stable-sort certificate and the signed controls supply the
actual subroutine inputs at both boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellPacketGeometry RoutingISA.CellPacket

/-- Reading the same two physical banks preserves the complete stable bundle
certificate, including the exact range and source words for each global cell. -/
theorem SectionSpec.transfer {C N b dest : ℕ} {owner : Fin N → Fin C} {header : Fin N → BundleHeader}
    {rect : C+6*N+C ≤ 2^b} {m m' : ℕ → ℕ} (h : SectionSpec rect owner header m dest)
    (keep : ∀ a, dest ≤ a → a < dest+2^b+2^b → m' a=m a) : SectionSpec rect owner header m' dest := by
  have rank (i : Fin (2^b)) : m' (dest+(2^b+i.val)) = m (dest+(2^b+i.val)) := by
    have hi := i.isLt
    exact keep _ (by omega) (by omega)
  refine ⟨fun i => (rank i).trans_lt (h.rankBound i),fun c => ?_,fun c => ?_⟩
  · simpa only [rank] using h.markerOrder c
  · obtain ⟨len,words⟩ := h.cell c
    simp only [sectionRange] at len words
    simp only [sectionRange,rank]
    refine ⟨len,fun i => ?_⟩
    have hi := i.isLt
    have ordered := h.markerOrder c
    have stop := h.rankBound (Markers.stop rect c)
    change m' (dest+m (dest+(2^b+(Markers.start rect c).val))+1+i.val) = _
    rw [keep _ (by omega) (by omega)]
    exact words i

end Packing.BottomReports.BundleSort

namespace RoutingISA.SignedTaskArena

open Packing BottomReports BorderVNP.Cube FiniteEvaluator

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}

/-- The ten ordinary frame locations consumed by the two physical producers. -/
structure Layout.OpenFields (t : Layout) (team frame offsets control live ports bundles : ℕ) (m : ℕ → ℕ) : Prop where
  teamWord : m frame=team
  cells : m (frame+15)=t.cube.cells
  bundlesWord : m (frame+66)=bundles
  banks : m (frame+72)=t.cube.hostDirectory
  offsetsWord : m (frame+87)=offsets
  cables : m (frame+7)=t.cube.cables
  liveWord : m (frame+65)=live
  portsWord : m (frame+1)*m (frame+67)=ports
  controlWord : m (frame+92)=control

/-- The routing header gives the cable, offset and live pointers. The remaining
operands are the processor team, cell and bundle counts, physical bank and
secondary-control pointers from the signed frame. -/
theorem Layout.OpenFields.of_header {origin : ℕ} {m : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin t.cube.cables t.cube.cells bundles m)
    (teamWord : m frame=team) (cells : m (frame+15)=t.cube.cells) (bundle : m (frame+66)=bundles)
    (bank : m (frame+72)=t.cube.hostDirectory) (portsWord : m (frame+1)*m (frame+67)=ports)
    (ctrl : m (frame+92)=control) :
    t.OpenFields team frame (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).ends control
      (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).livePairs ports bundles m :=
  ⟨teamWord,cells,bundle,bank,hdr.ends,hdr.edges,hdr.livePairs,portsWord,ctrl⟩

/-- The raw frame remains sufficient on any later image preserving its actually
addressed words. In particular the private count at index 46 is unrestricted. -/
theorem Layout.OpenFields.transfer {m m' : ℕ → ℕ} (h : t.OpenFields team frame offsets control live ports bundles m)
    (keep : ∀ i ∈ [0,1,7,15,65,66,67,72,87,92], m' (frame+i)=m (frame+i)) :
    t.OpenFields team frame offsets control live ports bundles m' := by
  have first := keep 0 (by decide)
  simp only [Nat.add_zero] at first
  exact ⟨first.trans h.teamWord,(keep 15 (by decide)).trans h.cells,(keep 66 (by decide)).trans h.bundlesWord,
    (keep 72 (by decide)).trans h.banks,(keep 87 (by decide)).trans h.offsetsWord,
    (keep 7 (by decide)).trans h.cables,(keep 65 (by decide)).trans h.liveWord,
    by rw [keep 1 (by decide),keep 67 (by decide),h.portsWord],(keep 92 (by decide)).trans h.controlWord⟩

/-- The four directory words and eight row-control operands are the actual
published signed vector, for every team and every number of retained bundles. -/
theorem Layout.OpenFields.inputs {m : ℕ → ℕ} (f : t.OpenFields team frame offsets control live ports bundles m)
    (ctl : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) :
    (t.bundleLayout frame control bundles).loaded frame m ∧ (t.controlRows team frame offsets control live ports).Fields m := by
  exact ⟨⟨rfl,f.cells,f.bundlesWord,f.controlWord,ctl 18,ctl 19,ctl 20,ctl 21⟩,
    ⟨⟨f.teamWord,f.cells,f.banks,f.offsetsWord,f.cables,f.liveWord,f.portsWord,f.controlWord⟩,
      ⟨ctl 11,ctl 12,ctl 13,ctl 14,ctl 15,ctl 16,ctl 17,ctl 18⟩⟩⟩

variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BundleHeader)

local notation "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- Geometry and signed frame at the entry of the suffix imply all memory
preconditions of both directory writers on their actual intermediate images. -/
theorem Layout.open_inputs_read {m : ℕ → ℕ} (f : t.OpenFields team frame offsets control live ports bundles m)
    (ctl : ∀ i : Fin 37, m (control+i.val)=t.controls i.val)
    (rect : t.cube.cells+6*bundles+t.cube.cells ≤ 2^b)
    (bank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (sort : BundleSort.SectionSpec rect owner header m t.p.bundlePayload)
    (primary : frame+112 ≤ t.cube.cellBank) (directory : control+37 ≤ t.cube.cellBank)
    (sorted : t.p.bundleInverse+2^b ≤ t.cube.cellBank)
    (hostDest : let h := HostScatter.Layout.fromFrame frame m
      ∀ i < h.count, ∀ side, h.Owned m i side → t.cube.cellBank ≤ h.dest m i side) :
    (H).bundles.loaded frame (OpenSuffix.hostImage frame m) ∧
      (H).bundles.Sections (H).groups (H).sortWidth (OpenSuffix.hostImage frame m) ∧
      BundleDirectory.«prefix» (H).groups (H).bundles.cells=(H).bundles.bundles ∧
      (H).control.Fields ((H).bundleImage frame m) := by
  have host (a : ℕ) (lo : a<t.cube.cellBank) : OpenSuffix.hostImage frame m a=m a :=
    HostScatter.Layout.prefix_outside _ _ _ _ (fun i hi side own => .inl (lo.trans_le (hostDest i hi side own)))
  have retained := sort.transfer (m':=OpenSuffix.hostImage frame m) (fun a _ hi => host a (by omega))
  have loaded := (f.transfer t (fun i hi => host _ (by simp at hi; omega))).inputs t
    (fun i => (host _ (by have := i.isLt; omega)).trans (ctl i))
  have deck := t.constants_le_before
  have cell := t.cube.separated.2.2.2.2.2
  have base : t.cube.stop ≤ CubeConstants.arenaEnd t.cube.stop t.id := by
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have clear := OpenSuffix.afterDeck_of_allocation (H) t.before le_rfl rfl rfl rfl rfl
  have after (a : ℕ) (lo : a<t.cube.cellBank) : (H).bundleImage frame m a=m a :=
    ((H).bundles.image_outside _ _ _ _ (.inl (lo.trans_le (cell.trans (base.trans (deck.trans clear.ranges)))))
      (.inl (lo.trans_le (cell.trans (base.trans (deck.trans clear.bundles)))))).trans (host a lo)
  have fields := (f.transfer t (fun i hi => after _ (by simp at hi; omega))).inputs t
    (fun i => (after _ (by have := i.isLt; omega)).trans (ctl i))
  exact ⟨loaded.1,(H).bundles.sections_of_sort owner header rect _ bank retained,
    BundleDirectory.prefix_groups owner header,fields.2⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsSparsePatch.lean
section

/-! # The sparse reader after the native task and supplemental writers

The task producer replaces the owned count and emits the true seven-word
rows. The supplemental loop changes only the four descriptor triples and
the merged counter belonging to each of those rows. The sparse reader can
therefore read its controller, its dense pointers, and its physical inputs
from the chronological output of both programs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM CellPacket.Supplement.Batch TypedTaskBuilder DiagonalTallyAllocation

/-- The true typed producer image and the geometry of its supplemental patch. -/
structure SparsePatch {w : ℕ} (Site : Type) (rows : CellControlRows.Layout) (src : ℕ → ℕ) where
  /-- Word memory returned by the typed-task producer. -/
  built : Memory w
  /-- Descriptor geometry of each globally numbered cell. -/
  placed : ℕ → CellPacket.Placed Site
  /-- Address of the original public geometry records. -/
  geometry : ℕ → ℕ
  /-- Supplemental records of each cell. -/
  extra : ℕ → List CellSparse.Record
  room : rows.toLayout.Room src w
  image : readings built = rows.toLayout.published src
  span : ∀ c < rows.cells, src (rows.sorted+rows.padded+(rows.stops+c))-src (rows.sorted+rows.padded+c)-1 =
    3*((placed c).parts.length+3)

variable {w : ℕ} {Site : Type} {rows : CellControlRows.Layout} {src : ℕ → ℕ}

/-- Actual contents after all merged-count and descriptor stores. -/
noncomputable def SparsePatch.memory (x : SparsePatch (w:=w) Site rows src) : Memory w :=
  written x.built (fun i => (produced rows src x.placed x.geometry x.extra i).cell) (rows.before src rows.cells)

/-- Outside the actual sorted descriptor bank and the merged-count column,
any word retains the value emitted by the native seven-word writer. -/
theorem SparsePatch.preserved (x : SparsePatch (w:=w) Site rows src) (addr : ℕ)
    (sorted : addr < rows.sorted ∨ rows.sorted+rows.padded ≤ addr)
    (merged : addr < rows.merged ∨ rows.merged+rows.cells ≤ addr) :
    readings x.memory addr=readings x.built addr := by
  apply congrArg Fin.val (preserve x.built _ (i:=0) (Nat.zero_le _) addr ?_)
  intro j _ hj
  have bound := (global_spec rows.toLayout src hj).1
  obtain ⟨mrg,_,stop,start⟩ := produced_addresses rows src x.placed x.geometry x.extra x.room hj x.span
  let o := produced rows src x.placed x.geometry x.extra j
  change addr ≠ o.layout.merged ∧ (addr < o.layout.tail ∨ o.layout.tail+12 ≤ addr)
  change o.layout.merged=rows.merged+globalCell rows.toLayout src j at mrg
  rw [mrg]
  change globalCell rows.toLayout src j < rows.cells at bound
  exact ⟨by omega,by rcases sorted with h|h; exact .inl (h.trans_le start); exact .inr (stop.le.trans h)⟩

/-- The previous value survives both writers outside their explicit store intervals. -/
theorem SparsePatch.original (x : SparsePatch (w:=w) Site rows src) (addr : ℕ)
    (sorted : addr < rows.sorted ∨ rows.sorted+rows.padded ≤ addr)
    (merged : addr < rows.merged ∨ rows.merged+rows.cells ≤ addr)
    (clear : ¬ rows.outputAt addr) : readings x.memory addr=src addr := by
  rw [x.preserved addr sorted merged,x.image,task_published_outside _ _ addr clear]

/-- The addressed dense-bank start and full raw extent come from the two
words of the true owned seven-word row. -/
theorem SparsePatch.dense_task (x : SparsePatch (w:=w) Site rows src)
    (sorted : rows.sorted+rows.padded ≤ rows.tasks) (merged : rows.merged+rows.cells ≤ rows.tasks)
    {i : ℕ} (owned : i < rows.before src rows.cells) :
    let c := globalCell rows.toLayout src i
    readings x.memory (rows.tasks+7*i+2)=src (rows.banks+2*c+1) ∧
      readings x.memory (rows.tasks+7*i+3)=src (rows.offsets+2*rows.cables+c)+src (rows.tails+c) := by
  intro c
  obtain ⟨hc,ho,rank⟩ := global_spec rows.toLayout src owned
  have field (k : Fin 7) : readings x.memory (rows.tasks+7*i+k.val) =
      (rows.row src c)[k.val]'(by exact k.isLt) := by
    have above := x.room.outputs.2
    change rows.frame+112≤rows.tasks at above
    rw [x.preserved _ (.inr (by omega)) (.inr (by omega)),x.image,TypedTaskBuilder.Layout.published,
      Function.update_of_ne (by omega : rows.tasks+7*i+k.val ≠ rows.frame+90),←rank]
    exact rows.toLayout.image_word src x.room hc le_rfl ho k
  exact ⟨field 2,field 3⟩

variable (a : Layout) {team frame offsets ctl live ports : ℕ}
local notation "R" => a.controlRows team frame offsets ctl live ports

/-- Absolute address order of the geometry and the count reservations. -/
structure Layout.SparsePlacement (a : Layout) (frame ctl : ℕ) : Prop where
  beforeControl : frame+112 ≤ ctl
  primary : frame+112 ≤ a.p.sorted
  controller : ctl+37 ≤ a.p.sorted ∨ a.p.sorted+a.p.padded ≤ ctl
  beforeBank : ctl+37 ≤ a.cube.cellBank
  sortedBank : a.p.sorted+a.p.padded ≤ a.cube.cellBank
  cells : a.cube.cells ≤ a.p.report.cells

/-- Order of the occupied native bank, fragment arrays, merged counters,
six-word headers and typed tables in the single signed reservation. -/
theorem Layout.sparse_order (cells : a.cube.cells ≤ a.p.report.cells) :
    a.cube.cellBank ≤ a.cube.stop ∧ a.cube.stop ≤ a.fragments.start ∧ a.fragments.limit ≤ a.before.merged ∧
    a.before.merged+a.cube.cells ≤ a.before.six ∧ a.before.six+6*a.cube.cells ≤ a.before.limit ∧
    a.before.limit ≤ (a.tasks 0 0 0 0).tasks := by
  have below : a.cube.stop ≤ a.fragments.start := by
    change a.cube.stop ≤ CubeConstants.arenaEnd a.cube.stop a.id
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have bounds : a.before.bound.cells=a.p.report.cells := rfl
  refine ⟨Nat.le_add_right ..,below,?_,?_,?_,Nat.le_add_right ..⟩
  · change a.before.start ≤ a.before.merged
    unfold BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement BeforeTasks.tailWidths; omega
  · unfold BeforeTasks.six BeforeTasks.four; omega
  · unfold BeforeTasks.limit BeforeTasks.bundleTable BeforeTasks.ranges; omega

/-- The three frame words and six indirect controls are physically present
after the two writers, including the newly published count in slot 90. -/
theorem SparsePatch.loaded_in_arena (x : SparsePatch (w:=w) Site (R) src)
    (place : a.SparsePlacement frame ctl) (fields : (R).toLayout.Fields src)
    (controls : ∀ k : Fin 37, k.val ≠ 29 → src (ctl+k.val)=a.controls k.val) :
    (SparseExterior.batchLayout a frame ctl ((R).before src (R).cells)).Loaded (readings x.memory) := by
  have order := a.sparse_order place.cells
  have extent : a.fragments.start ≤ a.fragments.limit := by rw [a.fragments.footprint]; omega
  have below : a.cube.cellBank ≤ (R).merged := order.1.trans (order.2.1.trans (extent.trans order.2.2.1))
  have primary (k : ℕ) (hk : k<112) : readings x.memory (frame+k)=readings x.built (frame+k) :=
    x.preserved _ (.inl (lt_of_lt_of_le (by omega : frame+k<frame+112) place.primary))
      (.inl (by have := place.beforeControl; have := place.beforeBank; omega))
  have scalars (k : ℕ) (hk : k<37) (ne : k≠29) : readings x.memory (ctl+k)=a.controls k := by
    have address : ctl+k < a.cube.cellBank := lt_of_lt_of_le (show ctl+k < ctl+37 by omega) place.beforeBank
    have sorted : ctl+k < (R).sorted ∨ (R).sorted+(R).padded ≤ ctl+k := by
      change ctl+k<a.p.sorted ∨ a.p.sorted+a.p.padded≤ctl+k
      rcases place.controller with h|h <;> omega
    apply (x.original _ sorted (.inl (address.trans_le below)) ?_).trans (controls ⟨k,hk⟩ ne)
    have call : (R).merged ≤ (R).calls := (a.task_bounds team frame offsets ctl).1
    have tasks : (R).merged ≤ (R).tasks := (a.task_bounds team frame offsets ctl).2.1
    have head := place.beforeControl
    change ¬(((R).tasks ≤ ctl+k ∧ _) ∨ (∃ c < (R).cells,ctl+k=(R).calls+3*c) ∨ ctl+k=frame+90)
    rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega
  have base (k : ℕ) (small : k<112) (other : k≠90) : readings x.memory (frame+k)=src (frame+k) := by
    rw [primary k small,x.image]; exact (R).toLayout.published_field src x.room other small
  refine ⟨?_,(base 89 (by decide) (by decide)).trans fields.outer.2.2.2.2.2.2.1,
    (base 92 (by decide) (by decide)).trans fields.outer.2.2.2.2.2.2.2,scalars 17 (by decide) (by decide),
    scalars 31 (by decide) (by decide),scalars 32 (by decide) (by decide),scalars 34 (by decide) (by decide),
    scalars 35 (by decide) (by decide),scalars 36 (by decide) (by decide)⟩
  change readings x.memory (frame+90)=(R).before src (R).cells
  rw [primary 90 (by decide),x.image]
  exact Function.update_self ..

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedReaderKeepInputs.lean
section

/-! # Actual signed evaluator preparation preserves the chosen reader's inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots
open BorderVNP.Cube BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRows
open BorderVNP.FiniteEvaluator DiagonalTallyCellReports DiagonalTallyAllocation
open CellPacket.Supplement.Batch

variable {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem : Memory w}

/-- A startup word below both placement arrays and the emitted directory survives every epoch and publication, except the true row count. -/
theorem afterEpochs_word {o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
    {fresh dest clock : ℕ} {out : Fin o → ℕ} {es geom slotted}
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac r pinMem fresh dest clock out es t geom)
    (l : PrivatePlacement.Layout) (image : l.Image (readings geom) l.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row) (floor x : ℕ)
    (low : floor ≤ fresh ∧ floor ≤ l.raw ∧ floor ≤ l.scratch ∧ floor ≤ base)
    (lo : x<floor) (ct : x≠(pub 0).val+9) :
    Packing.Directory.ISA.publish slotted (pub 0).val base rows x=pinMem x := by
  rw [Packing.Directory.ISA.publish,Function.update_of_ne ct,Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (by omega))]
  exact (Fin.ext (image.outside x (fun _ _ => by omega) (.inl (by omega)))).trans (geometry.preserved _ (by omega))

/-- The real epoch decoder, private-slot writer and raw directory publisher act
above the boot, gate and index banks except for the published raw row count. -/
theorem afterEpochs {o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
    {fresh dest clock : ℕ} {out : Fin o → ℕ} {es geom slotted}
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac r pinMem fresh dest clock out es t geom)
    (l : PrivatePlacement.Layout) (image : l.Image (readings geom) l.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row) (start : ReaderKept A entries pins boot pinMem pinMem)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (low : A.next ≤ fresh ∧ A.next ≤ l.raw ∧ A.next ≤ l.scratch ∧ A.next ≤ base) :
    ReaderKept A entries pins boot pinMem (Packing.Directory.ISA.publish slotted (pub 0).val base rows) := by
  apply start.advance
  intro x hx
  exact afterEpochs_word geometry l image base rows A.next x low (hx.below packet index)
    (frame ▸ hx.ne_field (by decide) (by decide))

/-- The complete checked public route keeps every addressed low word except the published transmission count. -/
theorem afterRoute_word (a : CubeArena.Layout) (pub : Arg → Word w) (emit : Transmission.DataWriter.Layout)
    {g : SharedRows.Layout} {start preData preRoute routed : Memory w} {scheduled : ℕ → ℕ}
    (ctrl : ℕ) (axis : Fin (a.n+1)) (group : ∀ x < a.header.header, scheduled x=readings start x)
    (pair : PairDirectory.Image (a.pairWriter (pub 0).val)
      ((a.cellWriter (pub 0).val ctrl axis).written scheduled a.cells)
      (a.pairWriter (pub 0).val).count (readings preData))
    (shared : g.Emitted (readings (Transmission.DataWriter.publish emit pub preData)) (readings preRoute))
    (gf : g.frame=(pub 0).val) (gr : g.records=emit.output) (ar : emit.output=a.records)
    (path : ∀ x < a.records, routed x=preRoute x)
    (x : ℕ) (under : x<a.header.header) (count : x≠(pub 0).val+13) : routed x=start x := by
  obtain ⟨hd,_,_,_,_,_,pw,gw,gt,ot,op,ph,hr⟩ := a.group_order
  rw [path _ (by omega)]
  apply Fin.ext
  exact (CubeArena.emitted_before_records emit pub preData shared gf gr x (by omega) count).trans
    ((pair.outside x (.inl (by change x<a.pairDirectory; omega))).trans
      (((a.cellWriter _ ctrl axis).written_outside scheduled a.cells x (.inl (by change x<a.hostDirectory; omega))).trans
        (group x under)))

/-- Low-memory readback of the actual checked public prefix, the installed cell
banks, pair-directory writer, both row emitters and complete returning route. -/
theorem afterRoute (a : CubeArena.Layout) (pub : Arg → Word w) (emit : Transmission.DataWriter.Layout)
    {g : SharedRows.Layout} {start preData preRoute routed : Memory w} {scheduled : ℕ → ℕ}
    (ctrl : ℕ) (axis : Fin (a.n+1)) (group : ∀ x < a.header.header, scheduled x=readings start x)
    (pair : PairDirectory.Image (a.pairWriter (pub 0).val)
      ((a.cellWriter (pub 0).val ctrl axis).written scheduled a.cells)
      (a.pairWriter (pub 0).val).count (readings preData))
    (shared : g.Emitted (readings (Transmission.DataWriter.publish emit pub preData)) (readings preRoute))
    (gf : g.frame=(pub 0).val) (gr : g.records=emit.output) (ar : emit.output=a.records)
    (path : ∀ x < a.records, routed x=preRoute x)
    (old : ReaderKept A entries pins boot pinMem start)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (floor : A.next ≤ a.header.header) : ReaderKept A entries pins boot pinMem routed := by
  apply old.advance
  intro x hx
  exact afterRoute_word a pub emit ctrl axis group pair shared gf gr ar path x
    ((hx.below packet index).trans_le floor) (frame ▸ hx.ne_field (by decide) (by decide))

/-- An address below all four control and host outputs survives every actual opening-suffix run, except the owned cell count. -/
theorem afterControls_word (H : OpenSuffix.Inputs) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r m es t mt} (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (run : Runs pub mac OpenSuffix.code r m es t mt) (floor x : ℕ) (low : x<floor)
    (away : x≠(pub 0).val+90)
    (host : let l := HostScatter.Layout.fromFrame (pub 0).val (readings m)
      ∀ i < l.count, ∀ side, l.Owned (readings m) i side → floor ≤ l.dest (readings m) i side)
    (tables : OpenSuffix.AfterDeck H floor) : mt x=m x := by
  have image : readings mt=H.image (pub 0).val (readings m) := ((OpenSuffix.run H ready).sound run).2
  apply Fin.ext
  change readings mt x=readings m x
  rw [image]
  apply OpenSuffix.image_outside
  · dsimp only
    intro i hi side own; exact .inl (low.trans_le (host i hi side own))
  · exact .inl (low.trans_le tables.ranges)
  · exact .inl (low.trans_le tables.bundles)
  · have four := tables.four
    have six := tables.six
    have frameAt := ready.controlBase
    unfold CellControlRows.Layout.outputs
    omega

/-- The four output tables of the padding, host cable, bundle and control block
precede the report scan. The true cable destination of each owned endpoint is
above the reader's inputs. Only field 90 is published in the old frame. -/
theorem afterControls (H : OpenSuffix.Inputs) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r m es t mt} (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (run : Runs pub mac OpenSuffix.code r m es t mt) (old : ReaderKept A entries pins boot pinMem m)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (host : let l := HostScatter.Layout.fromFrame (pub 0).val (readings m)
      ∀ i < l.count, ∀ side, l.Owned (readings m) i side → A.next ≤ l.dest (readings m) i side)
    (tables : OpenSuffix.AfterDeck H A.next) : ReaderKept A entries pins boot pinMem mt := by
  apply old.advance
  intro x hx
  exact afterControls_word H ready run A.next x (hx.below packet index)
    (frame ▸ hx.ne_field (by decide) (by decide)) host tables

/-- Every word below the receiving cells remains available after the true report guesses, except the sparse descriptor count. -/
theorem afterReports_word {pre : BeforeTasks} {post : AfterTasks} {bank : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {m mt : Memory w}
    (alloc : ReportAllocation pre post bank l cs q) (image : readings mt=applyWrites (readings m) (prepareWrites cs q))
    (x : ℕ) (lower : x<bank.bankStart) (ne : x≠l.frame+35) : mt x=m x := by
  apply Fin.ext
  change readings mt x=readings m x
  rw [image]
  apply writes_outside
  intro store hs
  rw [prepareWrites,List.mem_append] at hs
  rcases hs with hc | hc
  · exact Or.inl (lower.trans_le (alloc.aboveBankStart store hc))
  · have eq := List.mem_singleton.mp hc
    subst store
    change x < l.frame+35 ∨ l.frame+35+1 ≤ x
    omega

/-- The actual report writes occupy each assigned cell or a later report bank;
their final one-word publication is at frame field 35. -/
theorem afterReports {pre : BeforeTasks} {post : AfterTasks} {bank : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {m mt : Memory w}
    (alloc : ReportAllocation pre post bank l cs q) (image : readings mt=applyWrites (readings m) (prepareWrites cs q))
    (old : ReaderKept A entries pins boot pinMem m) (frame : l.frame=A.frame)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count) (space : A.next ≤ bank.bankStart) :
    ReaderKept A entries pins boot pinMem mt := by
  apply old.advance
  intro x hx
  exact afterReports_word alloc image x ((hx.below packet index).trans_le space)
    (frame ▸ hx.ne_field (k:=35) (by decide) (by decide))

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedReaderKeepPackets.lean
section

/-! # The row and gate operands through owned rows, sparse exterior and typed calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks BorderVNP.FiniteEvaluator
open CellPacket.Supplement.Batch

variable {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem : Memory w}

/-- The fixed cube installer and genuine owned traversal retain every earlier word apart from the physical vertex count. -/
theorem afterOwned_word (a : CubeArena.Layout) (f : DiagonalTallyPacketEmit.Frame)
    (id : TableEntry a.n a.b a.h a.K a.s → ℕ) {before installed final : Memory w}
    (image : readings installed=CubeConstants.image (CubeConstants.inArena f a.stop a.n a.b a.h a.K a.s)
      (CubeConstants.idBase a.stop a.n a.b a.h a.K a.s) id (readings before))
    {l : TeamRowPrepare.Layout} {blocks : ℕ} {data : Data a.n l.d blocks a.b a.h a.K a.s}
    {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
    {rows : Sym2 (Fin l.d) → Fin (a.n+1) → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r es t} (P : PhysicalSetup data owner power base stop actual claimed rows pub installed)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r installed es t final)
    (x : ℕ) (low : x<actual ∧ x<a.stop) (ne : x≠l.frame+46) : final x=before x := by
  rw [CubeTriple.native_return_low P run x low.1 ne]
  apply Fin.ext
  change readings installed x=readings before x
  rw [image,a.constants_before f id (readings before) low.2]

/-- The genuine constant installer and an arbitrary returning owned traversal leave
the reader's ordinary controls and both pin arrays in place. The owned traversal
writes its result count at frame 46. -/
theorem afterOwned (a : CubeArena.Layout) (f : DiagonalTallyPacketEmit.Frame)
    (id : TableEntry a.n a.b a.h a.K a.s → ℕ) {before installed final : Memory w}
    (image : readings installed=CubeConstants.image (CubeConstants.inArena f a.stop a.n a.b a.h a.K a.s)
      (CubeConstants.idBase a.stop a.n a.b a.h a.K a.s) id (readings before))
    {l : TeamRowPrepare.Layout} {blocks : ℕ} {data : Data a.n l.d blocks a.b a.h a.K a.s}
    {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
    {rows : Sym2 (Fin l.d) → Fin (a.n+1) → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r es t} (P : PhysicalSetup data owner power base stop actual claimed rows pub installed)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r installed es t final)
    (old : ReaderKept A entries pins boot pinMem before) (frame : l.frame=A.frame)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (bounds : A.next ≤ actual ∧ A.next ≤ a.stop) : ReaderKept A entries pins boot pinMem final := by
  apply old.advance
  intro x hx
  have low := hx.below packet index
  exact afterOwned_word a f id image P run x ⟨low.trans_le bounds.1,low.trans_le bounds.2⟩
    (frame ▸ hx.ne_field (k:=46) (by decide) (by decide))

/-- The native task-row publisher and supplemental descriptor splice retain all lower words except the owned-cell count. -/
theorem afterSupplement_word {Site : Type} (rows : CellControlRows.Layout) (m m₁ : Memory w)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings m) w) (image : readings m₁=rows.toLayout.published (readings m))
    (span : ∀ c < rows.cells, readings m (rows.sorted+rows.padded+(rows.stops+c))-readings m (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (floor x : ℕ) (lo : x<floor) (ne : x≠rows.frame+90)
    (reserved : floor ≤ rows.calls ∧ floor ≤ rows.tasks ∧ floor ≤ rows.sorted ∧ floor ≤ rows.merged) :
    let owned := produced rows (readings m) placed geom extra
    let count := rows.before (readings m) rows.cells
    written m₁ (fun i => (owned i).cell) count x=m x := by
  intro owned count
  apply (preserve m₁ _ (i:=0) (Nat.zero_le count) x ?_).trans
  · apply Fin.ext
    change readings m₁ x=readings m x
    rw [image,task_published_outside _ _ x]
    change ¬((rows.tasks ≤ x ∧ x < rows.tasks+7*rows.cells) ∨
      (∃ c < rows.cells, x=rows.calls+3*c) ∨ x=rows.frame+90)
    rintro (⟨h,_⟩ | ⟨c,_,eq⟩ | eq) <;> omega
  · intro i _ hi
    obtain ⟨merged,_,_,tail⟩ := SignedTaskArena.produced_addresses rows (readings m) placed geom extra room hi span
    change x≠(owned i).layout.merged ∧ (x<(owned i).layout.tail ∨ (owned i).layout.tail+12 ≤ x)
    change (owned i).layout.merged=rows.merged+_ at merged
    change rows.sorted ≤ (owned i).layout.tail at tail
    omega

/-- The owned-row header and supplemental splice preserve the earlier advice and
indexes before exterior compression. They only alter high task, merged-count
and sorted descriptor tables, plus frame field 90. -/
theorem afterSupplement {Site : Type} (rows : CellControlRows.Layout) (m m₁ : Memory w)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings m) w) (image : readings m₁=rows.toLayout.published (readings m))
    (span : ∀ c < rows.cells, readings m (rows.sorted+rows.padded+(rows.stops+c))-readings m (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (old : ReaderKept A entries pins boot pinMem m) (frame : rows.frame=A.frame)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (reserved : A.next ≤ rows.calls ∧ A.next ≤ rows.tasks ∧ A.next ≤ rows.sorted ∧ A.next ≤ rows.merged) :
    let owned := produced rows (readings m) placed geom extra
    let count := rows.before (readings m) rows.cells
    ReaderKept A entries pins boot pinMem (written m₁ (fun i => (owned i).cell) count) := by
  intro owned count
  apply old.advance
  intro x hx
  exact afterSupplement_word rows m m₁ placed geom extra room image span A.next x (hx.below packet index)
    (frame ▸ hx.ne_field (k:=90) (by decide) (by decide)) reserved

/-- All words below the sparse exterior compressor’s three output banks survive its exact write image. -/
theorem afterSparse_word (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) {m mt : Memory w}
    (image : readings mt=SparseExterior.written l owned (readings m) l.count)
    (floor x : ℕ) (low : x<floor) (room : floor ≤ l.compact ∧ floor ≤ l.tasks ∧ floor ≤ l.counts) : mt x=m x := by
  apply Fin.ext
  change readings mt x=readings m x
  rw [image]
  apply SparseExterior.written_preserve l owned (readings m) (i:=0) (Nat.zero_le l.count) x
  intro i _ _
  simp only [SparseExterior.Owned.Outside,SparseExterior.Owned.dest]
  exact ⟨Or.inl (by omega),by omega,by omega,by omega⟩

/-- The real sparse exterior compressor only writes inside the per-cell byte
banks, two high task columns and the per-cell counts. -/
theorem afterSparse (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) {m mt : Memory w}
    (image : readings mt=SparseExterior.written l owned (readings m) l.count)
    (old : ReaderKept A entries pins boot pinMem m)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (room : A.next ≤ l.compact ∧ A.next ≤ l.tasks ∧ A.next ≤ l.counts) : ReaderKept A entries pins boot pinMem mt := by
  apply old.advance
  intro x hx
  exact afterSparse_word l owned image A.next x (hx.below packet index) room

/-- The true typed argument writer and every private call retain each addressed word below the call directory. -/
theorem afterTypedCalls_word (l : TypedTaskBuilder.Layout) (oldTable : ℕ → ℕ) {tasks : ℕ → TypedBatch.Task}
    (ar : l.Arenas oldTable w tasks) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {m : Memory w}
    {s es t mf} (called : Runs pub mac callOwnedCells s (TypedBatch.written m tasks (l.before oldTable l.cells)) es t mf)
    (x : ℕ) (low : x<l.calls) : mf x=m x := by
  rw [CellDispatch.memory_after_owned_calls called]
  apply TypedBatch.preserve m tasks (i:=0) (Nat.zero_le _) x
  intro i _ hi
  exact TypedTaskBuilder.below l oldTable ar hi (by have := ar.calls; omega) (Or.inl low)

/-- Both the typed field packer and all possible private-call returns preserve
the lower words. This applies to the newly compressed exterior tasks as well. -/
theorem afterTypedCalls (l : TypedTaskBuilder.Layout) (oldTable : ℕ → ℕ) {tasks : ℕ → TypedBatch.Task}
    (ar : l.Arenas oldTable w tasks) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {m : Memory w}
    {s es t mf} (called : Runs pub mac callOwnedCells s (TypedBatch.written m tasks (l.before oldTable l.cells)) es t mf)
    (old : ReaderKept A entries pins boot pinMem m) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (room : A.next ≤ l.calls) : ReaderKept A entries pins boot pinMem mf := by
  apply old.advance
  intro x hx
  exact afterTypedCalls_word l oldTable ar called x ((hx.below packet index).trans_le room)

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterReturnedOwnedViews.lean
section

/-! # The full unvalidated shared words at the owned-team replay entry

The returned transmission gives the same raw list in both directed buffers
of a strict symbol row. The table installer writes only after those buffers.
Consequently the input to each team's traversal contains its literal received
word, before any selector check, declaration validation, or private replay.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- At the actual handoff from installation to the owned-group loop, both the
scalar scanner metadata and all unvalidated row words are resident together.
The single installer trace supplies both conclusions on the same memory. -/
theorem SharedWriters.replayInputs_after_install (writer : SharedWriters f g src) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (u : Fin (R+1)) (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride)
    (room : ar.ReplayRoom w (readings (H u).pub 0)) (table : f.table = ar.table (readings (H u).pub 0) count)
    (pFrame : g.frame = readings (H u).pub 0)
    (source : ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2) :
    let hist := H u
    let frame := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
      ar.ScannerWords (readings hist.pub 0) u.val decl.1.val (fun x => (group x).val)
        (readings hist.pub) (readings mem) decl.2 ∧
      ar.RawViews (readings hist.pub 0) u.val decl.1.val (fun x => (group x).val) (f.receivedRows g group) mem := by
  intro hist frame idBase fit fields es out mem install
  exact ⟨writer.scannerWords_after_install ar (readings hist.pub 0) count decl.1.val u _ decl.2 template id
      table pFrame room.primary room.axes source fit fields install,
    writer.raw_arena_views symbols u template id banks spacing fit fields install⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

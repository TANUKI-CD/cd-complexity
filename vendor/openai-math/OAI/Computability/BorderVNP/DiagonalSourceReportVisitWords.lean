-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteInvalid
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.DiagonalNativeTerminalCell
import OAI.Computability.BorderVNP.PackedReportPrivateWords
import OAI.Computability.BorderVNP.CellPacketSourceSize
import OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber
import OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster
import OAI.Computability.BorderVNP.PackedCellAddressRead
import OAI.Computability.BorderVNP.DiagonalCompletedReader
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalIssuedHeaderAtRoster
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/FiniteEvaluatorReturnedRowOperands.lean
section

/-! # The finite scalar cell's actual word counts and seven-word launch operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports FiniteEvaluator RoutingISA
open scoped Classical BigOperators

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]
    (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
    (arena stride gap desc g digits : ℕ)
    {D : ℕ} {P A : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → A) (number : A ≃ Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
local_atom "placedCell" => number ∘ cell
local_atom "widths" => fun v => (state v).size
local notation3 (prettyPrint := false) "rowSite" c => Merged.site N cell c sid edges ports state

/-- Reindexing the cell names changes none of the native merged work, incoming, or
total widths; both enumerations are compared to the same natural slot number. -/
theorem numbered_bank_words (c : A) :
    guessedSize N placedCell (number c)+siteSize N placedCell (number c) widths = (rowSite c).work ∧
    suppliedSize N placedCell (number c) = (rowSite c).incoming := by
  let code := number.toEmbedding.trans Fin.valEmbedding
  have numeric := Merged.CellKey.bankSizes N placedCell Fin.valEmbedding (number c) state
  have original := Merged.CellKey.bankSizes N cell code c state
  exact ⟨congrArg₂ (·+·) (numeric.1.symm.trans original.1) (numeric.2.1.symm.trans original.2.1),
    numeric.2.2.symm.trans original.2.2⟩

variable {x : σ → Bool} (physical : Represents N (number ∘ cell) (fun v => (state v).size) sid edges ports F x)
    (sizeFit : ∀ c, guessedSize N (number ∘ cell) c+siteSize N (number ∘ cell) c (fun v => (state v).size)+
      suppliedSize N (number ∘ cell) c < 2^w)
    {cap h t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V)
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (sx : Pins R B h → Bool) (ly : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local_atom "args" => operand F boxes entry arena stride gap desc g digits (x:=x)
local_atom "dir" => History.directory S L boxes sh lh (priv g digits) (rep g digits)
  args sx ly cells off box

include physical sizeFit in
/-- The actual transposed finite-field report emitter writes precisely the named
cell's private work count and its bit-major scalar count positions. -/
theorem directory_named (c : A) (room : (rowSite c).size+digits*g ≤ 2^w) :
    (dir).privateWires (number c).castSucc=(rowSite c).work ∧
      (dir).reports (number c).castSucc=Reports.fields (rowSite c).size g digits := by
  obtain ⟨work,input⟩ := numbered_bank_words N cell number state sid edges ports c
  have size := congrArg₂ (·+·) work input
  change _ = (rowSite c).size at size
  have info := directory_real F boxes entry arena stride gap desc g digits N placedCell state sid edges ports
    physical sizeFit S L sh lh sx ly cells off box (number c) (size ▸ room)
  exact ⟨info.1.trans work,info.2.trans (congrArg (fun n => Reports.fields n g digits) size)⟩

end CellPacketGeometry.History.Native.FiniteFields

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited CellSparse Packet CellPacketGeometry CellPacketGeometry.SiteWords
open RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement RoutingISA.TypedTaskBuilder
open scoped Classical

variable {D C s e p slots : ℕ} {P A Orig : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → A) (number : A ≃ Fin C)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin e) (portID : P ↪ Fin p) (state : N.Site → Site)
    (owners : Fin s → Fin C) (aligned : ∀ v, owners (siteID v)=number (cell v))
    (D₀ : SiteWords.Directory (Fin slots) Orig (C+1)) (places : ℕ → Placed Orig)
    (shape : TypedBatch.SourceShape (fun c : Fin (C+1) => places c.val) D₀)
    (fs : Orig → List Factor) (g digits : ℕ) (c : A)
local_atom "row" => site N cell c siteID edgeID portID state

include shape aligned in
/-- After the physical task scan chooses this global cell number, the rebasing of
the descriptor, external, scratch and burst pointers preserves the exact sparse
directory and work count consumed by the finite validator. The single directory
readback is the canonical row supplied by the terminal geometry return. -/
theorem produced_row_operands (l : CellControlRows.Layout) (mem : ℕ → ℕ) (geom : ℕ → ℕ)
    (i : ℕ) (ordinal : globalCell l.toLayout mem i=(number c).val)
    (orig : (places (number c).val).factors=fs)
    (actual : (D₀.placed (number c).castSucc 0 (fun _ => 0) fs 0 0 0 0 0 []).directory =
      FinalCell.directory (fun j => (owners j).val) N (fun v => (number (cell v)).val)
        siteID edgeID portID state (number c).val (D₀.reports (number c).castSucc))
    (fields : D₀.privateWires (number c).castSucc=(row).work ∧
      D₀.reports (number c).castSucc=Reports.fields (row).size g digits) :
    let owned := Batch.produced l mem places geom (fun _ => []) i
    owned.placed.directory=Placement.packet N cell c siteID edgeID portID state (Reports.fields (row).size g digits) ∧
      owned.placed.privateWires=(row).work := by
  have h := shape.privateWires (number c).castSucc
  have same : (places (number c).val).directory =
      (D₀.placed (number c).castSucc 0 (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk ((places (number c).val).boxes.map (Source.factors (places (number c).val).factors))
      (places (number c).val).rows (places (number c).val).reports = _
    rw [orig,show (places (number c).val).boxes = _ from shape.boxes (number c).castSucc,
      show (places (number c).val).rows = _ from shape.records (number c).castSucc,
      show (places (number c).val).reports = _ from shape.reports (number c).castSucc]
    rfl
  have source := (same.trans actual).trans (CellKey.packet_directory N cell c siteID
    (number.toEmbedding.trans Fin.valEmbedding) (fun j => (owners j).val) (fun v => congrArg Fin.val (aligned v))
    edgeID portID state (D₀.reports (number c).castSucc)).symm
  rw [fields.2] at source
  change (places (globalCell l.toLayout mem i)).directory = _ ∧ (places (globalCell l.toLayout mem i)).privateWires = _
  rw [ordinal]
  exact ⟨source,h.trans fields.1⟩

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorReturnedTerminalOperands.lean
section

/-! # Field-valued private operands from a returning native terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs FiniteEvaluator RoutingISA.CellPacket RoutingISA.CellPacket.Supplement
open RoutingISA.TypedTaskBuilder

variable {s : Shape} {n C d k w t cap q J P active reserve control g digits : ℕ}
variable {X Y Z H R B Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (original : Fin J → Fin s.sites) (arena stride gap desc : ℕ) (valid : Z ⊕ Bool)
local_atom "fields" => FiniteFields.liveFrame (H:=H) F boxes original arena stride gap desc g digits
variable (S : FrozenTape.Schema R B)
local_atom "L₀" => FinalTies.tieSchema s.edges n w
local_atom "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
local_atom "priv" => FiniteFields.priv (C:=C) (entries:=J) g digits
local_atom "reports" => FiniteFields.rep (C:=C) (entries:=J) g digits
local_atom "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh
  (FiniteFields.priv (C:=C) (entries:=J) g digits) (FiniteFields.rep (C:=C) (entries:=J) g digits)).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local_atom "y₀" => Retained.branch aug ord fit x word
local_atom "z₀" => src.eval y₀
local_atom "h₀" => keep.eval y₀
local_atom "read₀" => Sum.elim z₀ h₀
local_atom "c₀" => TerminalTable.cell F cp z₀
local_atom "off₀" => TerminalTable.bitStart F z₀
local_atom "box₀" => TerminalTable.boxStart F boxes cp z₀
local_atom "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local_atom "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (A : Type) (semantic : N.Site → A) (number : A ≃ Fin C) (state : N.Site → Site)
local_atom "cell" => number ∘ semantic
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local_atom "packetAt" => Retained.packetBase dest s.edges C J P control
local_atom "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

/-- Extend a physical real-or-spare cell table to the native natural-numbered scan. -/
def placeAt {O : Type} (p : Fin (C+1) → Placed O) (j : ℕ) : Placed O :=
  p ⟨min j C,Nat.lt_succ_of_le (min_le_right ..)⟩

private theorem placeAt_slot {O : Type} (p : Fin (C+1) → Placed O) (c : Fin (C+1)) :
    placeAt p c.val = p c :=
  congrArg p (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ c.isLt)))

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private theorem reported_operands {ram : ℕ → ℕ} (fs : Orig → List Factor)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
(slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool)
    (published : Published G₀ (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer
      ((T₀).arguments ((f₀).arguments read₀) field₀) ram)
    (canonical : ∀ c : Fin C, ∀ sl pb db eb sb bb ext,
      ((G₀).placed c.castSucc hdr sl fs pb db eb sb bb ext).directory =
        FinalCell.directory (fun j => (c₀ j).val) N (fun v => (cell v).val) rows.site rows.edge ports state
          c.val ((G₀).reports c.castSucc)) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        ram slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+ram (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) ram) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work := by
  obtain ⟨fitPublic,fitDescriptors,real,memory⟩ := published.places G₀ pointer ram
    slot fs externalBase scratch burst external address
  refine ⟨fitPublic,fitDescriptors,?_⟩
  intro places
  refine ⟨memory,?_⟩
  intro l source geom i c owned countFit p logical
  have shape : TypedBatch.SourceShape (fun c : Fin (C+1) => placeAt places c.val) G₀ := by
    simpa only [placeAt_slot] using real
  have factors : (placeAt places (number c).val).factors=fs := by
    rw [show (number c).val = (number c).castSucc.val from rfl,placeAt_slot]
    rfl
  have actual := canonical (number c) (fun _ => 0) 0 0 0 0 0 []
  have numeric := FiniteFields.directory_named F boxes original arena stride gap desc g digits N semantic number state
    rows.site rows.edge ports physical sizeFit S (L₀) sh lh (old.eval read₀) ((f₀).binding.eval read₀)
    c₀ off₀ box₀ c countFit
  have args : (f₀).arguments read₀ = FiniteFields.operand F boxes original arena stride gap desc g digits (x:=z₀) := by
    funext v
    apply congrArg (ParseBatchSort.value (w:=w))
    funext bit
    exact FiniteFields.liveFrame_eval F boxes original arena stride gap desc g digits z₀ h₀ (v,bit)
  apply Merged.produced_row_operands N semantic number rows.site rows.edge ports state c₀
    (fun v => TerminalTable.cell_live F N cell rows.site rows.edge ports state cp physical v)
    G₀ (placeAt places) shape fs g digits c l source geom i owned factors actual
  rw [args]
  exact numeric

/-- The real geometry subroutine fixes the marker memory and launch operands of every compact finite-field row. -/
theorem returned_finite_operands (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W) (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) es after result)
    (slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        (readings result) slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+readings result (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) (readings result)) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work := by
  have receive := returned F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr hk original livePorts controls src keep aug ord fit x word cp N rows ports cell state fs
    hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit
    limitRoom bounds sourceRoom descRoom header width run
  exact reported_operands (F := F) (occupied := occupied) (portUsed := portUsed) (boxes := boxes)
    (old := old) (original := original) (arena := arena) (stride := stride) (gap := gap) (desc := desc)
    (valid := valid) (S := S) (sh := sh) (lh := lh) (pointer := pointer) (hdr := hdr)
    (src := src) (keep := keep) (aug := aug) (ord := ord) (fit := fit) (x := x) (word := word) (cp := cp)
    (N := N) (rows := rows) (ports := ports) (A := A) (semantic := semantic) (number := number) (state := state)
    fs physical sizeFit slot address externalBase scratch burst external receive.2.1 receive.2.2

/-- The complete front-receipt words determine the same finite-field launch data. -/
theorem returned_finite_operands_of_words (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W)
    (constants : ∀ bit, src.eval y₀ (.inr bit)=bit)
    (front : ∀ i, readings result (dest+i.val) = ParseBatchSort.value (fun j =>
      (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep).eval y₀ (i,j)))
    (slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        (readings result) slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+readings result (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) (readings result)) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work := by
  have sectionWords := Retained.packet_image_of_words F hk width original livePorts controls emit₀ src keep
    y₀ constants dest result front
  have receive := published_words F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey
    siteRoom keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state
    fs hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows
    vectors limit limitRoom bounds sourceRoom descRoom header sectionWords.2.2.2
  exact reported_operands (F := F) (occupied := occupied) (portUsed := portUsed) (boxes := boxes)
    (old := old) (original := original) (arena := arena) (stride := stride) (gap := gap) (desc := desc)
    (valid := valid) (S := S) (sh := sh) (lh := lh) (pointer := pointer) (hdr := hdr)
    (src := src) (keep := keep) (aug := aug) (ord := ord) (fit := fit) (x := x) (word := word) (cp := cp)
    (N := N) (rows := rows) (ports := ports) (A := A) (semantic := semantic) (number := number) (state := state)
    fs physical sizeFit slot address externalBase scratch burst external receive.1 receive.2

/-- The returned packet words in an arbitrary native memory image determine all field launch operands. -/
theorem returned_finite_operands_in_ram (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (ram : ℕ → ℕ) (packetWords : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), ram (packetAt+i.val) =
      ParseBatchSort.value (fun j => (emit₀).eval read₀ (.inl (i,j))))
    (slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        ram slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+ram (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) ram) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work := by
  have receive := published_ram F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey
    siteRoom keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state
    fs hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows
    vectors limit limitRoom bounds sourceRoom descRoom header ram packetWords
  exact reported_operands (F := F) (occupied := occupied) (portUsed := portUsed) (boxes := boxes)
    (old := old) (original := original) (arena := arena) (stride := stride) (gap := gap) (desc := desc)
    (valid := valid) (S := S) (sh := sh) (lh := lh) (pointer := pointer) (hdr := hdr)
    (src := src) (keep := keep) (aug := aug) (ord := ord) (fit := fit) (x := x) (word := word) (cp := cp)
    (N := N) (rows := rows) (ports := ports) (A := A) (semantic := semantic) (number := number) (state := state)
    fs physical sizeFit slot address externalBase scratch burst external receive.1 receive.2

/-- After placement uses the scratch prefix, the retained packet suffix still determines each field-valued launch. -/
theorem returned_finite_operands_of_packet_words (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (packetWords : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), readings result (packetAt+i.val) =
      ParseBatchSort.value (fun j => (emit₀).eval read₀ (.inl (i,j))))
    (slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        (readings result) slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+readings result (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) (readings result)) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work :=
  returned_finite_operands_in_ram F occupied portUsed boxes old original arena stride gap desc valid S sh lh hs
    oldKey bindKey siteRoom keyRoom base pointer pad hdr (control:=control) src keep aug ord fit x word cp N rows
    ports A semantic number state fs hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom
    capRoom three known reportRows vectors limit limitRoom bounds sourceRoom descRoom header (readings result) packetWords
    slot address externalBase scratch burst external

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorProducedCellMemory.lean
section

/-! # The finite task's descriptor marker span and private prepass memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing.Inherited FrozenTape CellSparse Packet CellPacketGeometry.LiveWords

/-- The fixed chunk-label count is exactly the live physical reference count
after the row anchors regroup the site words. -/
theorem directory_chunk_count {R B U V O E Q : Type} {a C cap d t : ℕ}
    (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V) (boxes : Fin a → List (Source.Box O))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
    (pointer : O → Q) :
    (template S L boxes sh lh priv rep).chunkLabels.length=
      ((directory S L boxes sh lh priv rep args x y cells off box).referenceRows pointer).length := by
  let T := template S L boxes sh lh priv rep
  let owner := cellOf S L x y cells
  let fields := fun i => scalarArgs (cap:=cap) S L x y off box ((roster a S L).get i)
  let D := T.directory owner args fields
  simpa only [directory,T,owner,fields,D,List.length_map] using congrArg List.length
    ((T.chunkLabels_eval owner args fields pointer).trans (D.regroup_owners (anchor S L x y) pointer).symm)

end CellPacketGeometry.History

namespace CellPacketGeometry.History.Native

open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords
open RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement RoutingISA.TypedTaskBuilder

variable {O : Type}

/-- The immutable prefix and its last four reserved triples have the full actual
descriptor span, even for the spare cell or an original site with an empty body. -/
theorem CellMemory.descriptor_span {p : Placed O} {geom exclusive : ℕ} {mem : ℕ → ℕ}
    (h : CellMemory p geom exclusive mem) : exclusive=p.descriptorBase+3*(p.parts.length+3) := by
  rw [h.endAddress,CellPacket.descriptors_length,Supplement.prefixChunks,Source.chunks_length]
  simp only [Supplement.prefixParts,Placed.parts,Source.plan,List.length_cons,List.length_append,List.length_map,
    List.length_nil]
  omega

/-- Changing the receiving, scratch, and burst pointers of the typed native row
preserves its entire immutable prepass image at the actual start descriptor. -/
theorem CellMemory.atTask {c geom exclusive : ℕ} {mem : ℕ → ℕ} (l : CellControlRows.Layout)
    (src : ℕ → ℕ) (p : ℕ → Placed O) (h : CellMemory (p c) geom exclusive mem)
    (base : l.sorted+src (l.sorted+l.padded+c)+1=(p c).descriptorBase) :
    CellMemory (l.atCell src p c) geom exclusive mem := by
  refine ⟨?_,h.prefixWords,h.geometry,h.count,?_,?_⟩
  · change WordsAt mem (l.sorted+src (l.sorted+l.padded+c)+1) _
    rw [base]
    exact h.prefixDescriptors
  · change WordsAt mem ((l.sorted+src (l.sorted+l.padded+c)+1)+_) _
    rw [base]
    exact h.tail
  · change exclusive=(l.sorted+src (l.sorted+l.padded+c)+1)+_+12
    rw [base]
    exact h.endAddress

variable {a C pb db dest hdr : ℕ} {E : Type}
    (G : SiteWords.Directory (Fin a) O (C+1)) (ptr : O → E)
    (fit : C+1+G.words.length+(C+1) ≤ 2^pb)
    (space : C+1+(Schema.coords (G.referenceRows ptr).length).length+(C+1) ≤ 2^db)
    (mem : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor)
    (ext scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool)
local_atom "places" => atRanges (dest:=dest) (H:=hdr) G ptr fit space mem slot fs
  ext scratch burst external
local_atom "p" => Terminal.placeAt places
local_atom "geometry" => fun c => (p c).publicBase+((Supplement.prefixParts (p c)).flatMap Part.publicBuffer).length
local_atom "desc" => descriptorBank dest pb

/-- The public slice for every real or spare slot ends no later than its
descriptor bank. Its payload is a sublist of the first padded rectangle and
the inverse marker rank is a genuine index of that same rectangle. -/
theorem atRanges_public_end
    (rank : ∀ j : Fin (2^pb), mem (dest+(2^pb+j.val))<2^pb) (c : Fin (C+1)) :
    (places c).publicBase+((places c).parts.flatMap Part.publicBuffer).length≤descriptorBank dest pb := by
  have words := congrArg List.length (publicArray G fit c)
  simp only [List.length_map] at words
  have bound : ((places c).parts.flatMap Part.publicBuffer).length≤2^pb := by
    rw [←show ((CellSparse.Packet.Source.plan (G.privateWires c) (G.cellBoxes c) (G.cellRecords c)
      (G.reports c)).flatMap Part.publicBuffer).length=((places c).parts.flatMap Part.publicBuffer).length from rfl,
      ←words]
    exact (List.length_filter_le ..).trans_eq (List.length_finRange)
  have left := rank (Markers.start fit c)
  change dest+mem (dest+(2^pb+(Markers.start fit c).val))+1+_ ≤ dest+(2^pb+2^pb)
  omega

variable (l : CellControlRows.Layout) (src : ℕ → ℕ) (sorted : l.sorted = descriptorBank dest pb)
    (padded : l.padded=2^db) (stops : l.stops=C+1+(Schema.coords (G.referenceRows ptr).length).length)
    (markers : ∀ j : Fin (2^db),
      src (descriptorBank dest pb+(2^db+j.val))=mem (descriptorBank dest pb+(2^db+j.val)))

include sorted padded markers stops in
/-- The native task scans the same descriptor markers as the returned geometry,
including the spare marker. At each reached row it sees all prefix descriptors,
public words, record/report words and reserved triples at the producer's own
rebased addresses. Only the two marker banks need to survive the typed writes. -/
theorem atRanges_produced_memory
    (memory : ∀ c, CellMemory (places c) ((places c).publicBase+((Supplement.prefixParts (places c)).flatMap Part.publicBuffer).length)
      (desc+mem (desc+(2^db+(Markers.stop space c).val))) mem) :
    (∀ c : Fin (C+1), src (l.sorted+l.padded+(l.stops+c.val))-src (l.sorted+l.padded+c.val)-1 =
      3*((places c).parts.length+3)) ∧
    ∀ (i : ℕ) (c : Fin (C+1)), globalCell l.toLayout src i = c.val →
      let owned := Batch.produced l src p geometry (fun _ => []) i
      CellMemory owned.placed owned.geometry (l.sorted+src (l.sorted+l.padded+(l.stops+c.val))) mem := by
  have lo (c : Fin (C+1)) : src (l.sorted+l.padded+c.val)=mem (desc+(2^db+(Markers.start space c).val)) := by
    simpa only [sorted,padded,Nat.add_assoc,Markers.start] using markers (Markers.start space c)
  have hi (c : Fin (C+1)) : src (l.sorted+l.padded+(l.stops+c.val))=mem (desc+(2^db+(Markers.stop space c).val)) := by
    simpa only [sorted,padded,stops,Nat.add_assoc,Markers.stop] using markers (Markers.stop space c)
  have base (c : Fin (C+1)) : l.sorted+src (l.sorted+l.padded+c.val)+1=(places c).descriptorBase := by
    rw [lo,sorted]
    rfl
  constructor
  · intro c
    have h := (memory c).descriptor_span
    rw [←base,←hi,←sorted] at h
    omega
  · intro i c heq owned
    have cast : p c.val=places c := congrArg places (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ c.isLt)))
    change CellMemory (l.atCell src p (globalCell l.toLayout src i)) (geometry (globalCell l.toLayout src i)) _ _
    rw [heq]
    apply CellMemory.atTask
    · rw [hi,sorted]
      dsimp only
      rw [cast]
      exact memory c
    · rw [cast]
      exact base c

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootedPublishedWidths.lean
section

/-! # Native private widths at the published marker ranges of the genuine geometry return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open RoutingISA.CompactMachine PackedHistoryCircuit DiagonalResidueRAM CellMacro.Generator BorderVNP.Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {regs : Fin (R+1) → RoutingISA.Bank w} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {wire : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub regs args live wire u)
local_atom "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local_atom "installed" => install gen n mac
local_atom "L" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local_atom "f" => G.transferFrame u (args u).header (args u).dst
local_atom "F" => G.processorFields u live wire (args u).ibase (args u).hbase (args u).starbase
local_atom "initial" => processorMemory F w

open Crossing Packing Packing.Inherited Packing.CellAddresses CellPacketGeometry CellPacketGeometry.History.Native
open CellSparse CellSparse.Packet CellSparse.Packet.Source RoutingISA.CellPacket

variable {D C a p chunk at₀ hdr : ℕ} {O E P : Type} {bits : P → ℕ}
    (dir : SiteWords.Directory (Fin a) O (C+1)) (ptr : O → E) (arg : E → ℕ)
    (slot : O → ℕ) (fs : O → List Factor)
    (ext scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool)
    (N : Network D P bits) (cell : N.Site → ℕ) (state : N.Site → Site)

/-- Apply the chosen packet theorem's returned-cell fields to the memory
of this exact reconstruct path. The physical arrays retain their marker
ranges, descriptor contents, and starting wire of each external field. -/
theorem BootedPinStart.publishedPrivateWidths {o time dest : ℕ} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin (L).guessWidth → Bool) → Memory w → Prop}
    (paths : ProfilePaths (withStartup pinGeometry) (L).guessWidth (pub u) installed (regs u) initial ok
      time dest words resident)
    (address : ∀ j, arg (ptr j)=slot j)
    (all : ∀ ret : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial,
      Published dir p chunk at₀ hdr ptr arg (readings ret.val.2.2) ∧
        ∀ c : Fin C, dir.privateWires c.castSucc=FinalCell.privateBits N cell state c.val)
    (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    let ram := readings geo.val.2.2
    resident g geo.val.2.2 ∧ B.used+traceCost (B.pins g).val.1+traceCost geo.val.1≤time ∧
    Published dir p chunk at₀ hdr ptr arg ram ∧
    ∃ fit : C+1+dir.words.length+(C+1)≤2^p,
    ∃ space : C+1+(Schema.coords (dir.referenceRows ptr).length).length+(C+1)≤2^chunk,
      let cells := atRanges (dest:=at₀) (H:=hdr) dir ptr fit space ram slot fs ext scratch burst external
      TypedBatch.SourceShape cells dir ∧
      (∀ c, CellMemory (cells c) ((cells c).publicBase+((Supplement.prefixParts (cells c)).flatMap Part.publicBuffer).length)
        (descriptorBank at₀ p+ram (descriptorBank at₀ p+(2^chunk+(Markers.stop space c).val))) ram) ∧
      ∀ c : Fin C, (Terminal.placeAt cells c.val).privateWires=externalBase N cell c.val (fun v => (state v).size) := by
  intro ram
  obtain ⟨⟨published,width⟩,kept,clock,_⟩ := B.allReturns_on_pin paths
    (fun _ m => Published dir p chunk at₀ hdr ptr arg (readings m) ∧
      ∀ c : Fin C, dir.privateWires c.castSucc=FinalCell.privateBits N cell state c.val) all g geo
  obtain ⟨fit,space,shape,read⟩ := published.places dir ptr ram slot fs ext scratch burst external address
  refine ⟨kept,clock,published,fit,space,shape,read,?_⟩
  intro c
  let places := atRanges (dest:=at₀) (H:=hdr) dir ptr fit space ram slot fs ext scratch burst external
  have ordinal : Terminal.placeAt places c.val=places c.castSucc :=
    congrArg places (Fin.ext (Nat.min_eq_left c.isLt.le))
  exact (congrArg Placed.privateWires ordinal).trans ((shape.privateWires c.castSucc).trans (width c))

/-- The true packet at each real cell ordinal has the private width, output
addresses and native instruction directory of the corresponding final cell. -/
theorem BootedPinStart.publishedCellFields {o time dest : ℕ} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin (L).guessWidth → Bool) → Memory w → Prop}
    (paths : ProfilePaths (withStartup pinGeometry) (L).guessWidth (pub u) installed (regs u) initial ok
      time dest words resident)
    (address : ∀ j, arg (ptr j)=slot j)
    (reports : Fin C → List (List ℕ)) (directories : Fin C → CellSparse.Directory)
    (all : ∀ ret : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial,
      Published dir p chunk at₀ hdr ptr arg (readings ret.val.2.2) ∧
        ∀ c : Fin C,
          (dir.privateWires c.castSucc=FinalCell.privateBits N cell state c.val ∧ dir.reports c.castSucc=reports c) ∧
            ∀ s pb db eb sc bu bytes,
              (dir.placed c.castSucc hdr s fs pb db eb sc bu bytes).directory=directories c)
    (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    let ram := readings geo.val.2.2
    resident g geo.val.2.2 ∧ B.used+traceCost (B.pins g).val.1+traceCost geo.val.1≤time ∧
    Published dir p chunk at₀ hdr ptr arg ram ∧
    ∃ fit : C+1+dir.words.length+(C+1)≤2^p,
    ∃ space : C+1+(Schema.coords (dir.referenceRows ptr).length).length+(C+1)≤2^chunk,
      let cells := atRanges (dest:=at₀) (H:=hdr) dir ptr fit space ram slot fs ext scratch burst external
      TypedBatch.SourceShape cells dir ∧
      (∀ c, CellMemory (cells c) ((cells c).publicBase+((Supplement.prefixParts (cells c)).flatMap Part.publicBuffer).length)
        (descriptorBank at₀ p+ram (descriptorBank at₀ p+(2^chunk+(Markers.stop space c).val))) ram) ∧
      ∀ c : Fin C,
        (Terminal.placeAt cells c.val).privateWires=externalBase N cell c.val (fun v => (state v).size) ∧
        (Terminal.placeAt cells c.val).reports=reports c ∧ (Terminal.placeAt cells c.val).directory=directories c := by
  intro ram
  obtain ⟨kept,clock,published,fit,space,shape,read,width⟩ :=
    B.publishedPrivateWidths dir ptr arg slot fs ext scratch burst external N cell state paths address
      (fun ret => ⟨(all ret).1,fun c => ((all ret).2 c).1.1⟩) g geo
  obtain ⟨ret,_⟩ := B.fullGeometryReturn g geo
  refine ⟨kept,clock,published,fit,space,shape,read,?_⟩
  intro c
  let places := atRanges (dest:=at₀) (H:=hdr) dir ptr fit space ram slot fs ext scratch burst external
  have ordinal : Terminal.placeAt places c.val=places c.castSucc :=
    congrArg places (Fin.ext (Nat.min_eq_left c.isLt.le))
  obtain ⟨⟨_,report⟩,source⟩ := (all ret).2 c
  refine ⟨width c,(congrArg Placed.reports ordinal).trans ((shape.reports c.castSucc).trans report),?_⟩
  exact (congrArg Placed.directory ordinal).trans (source slot _ _ _ _ _ _)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedOwnerWidth.lean
section

/-! # Read the physical owner's private-wire width before choosing its bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CellMacro.Generator BorderVNP.Cube TeamContraction CompactMachine CellDispatch
open CellPacket CellPacketGeometry.History.Native.Terminal CellPacketGeometry CellSparse
open Crossing Packing Packing.Inherited Packing.CellAddresses
open scoped Classical

variable {T n w axes box lanes sel symbols C : ℕ} {id : TableEntry axes box lanes sel symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver n w) (p : ∀ u, (S u).Prefix)
    (owner : Fin C → Fin T) (base : Fin T → ℕ)
    (table : ∀ u, OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (ownerWord owner))

include table in
/-- The physical native three-word table at the sole owner of a numbered
cell contains that owner's tag and covers the cell ordinal. -/
theorem dispatchOwner (c : Fin C) :
    let u := owner c
    let f := Frame.ofMemory (S u).pub ((S u).postMemory (p u))
    c.val<f.count ∧ readings ((S u).postMemory (p u)) (f.address c.val)=f.team := by
  intro u f
  rw [show f = ⟨u.val,base u,C⟩ from (table u).frame]
  refine ⟨c.isLt,?_⟩
  exact ((table u).atRow c.val c.isLt).trans (by simp [ownerWord,u])

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (state : Site.Programs N)

private theorem place_private {Key Slot : Type} (field : SiteWords.Directory Key Slot (C+1))
    (places : Fin (C+1) → Placed Slot) (shape : TypedBatch.SourceShape places field) (c : Fin C) :
    (placeAt places c.val).privateWires=field.privateWires c.castSucc := by
  have number : (⟨min c.val C,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (C+1))=c.castSucc :=
    Fin.ext (Nat.min_eq_left c.isLt.le)
  exact (congrArg (fun i => (places i).privateWires) number).trans (shape.privateWires c.castSucc)

include table in
/-- At every owned ordinal of every attained tuple, the published private
word is exactly the number of private bank digits of its decoded network.
The geometry emitter supplies its physical row header. The supplement, report
digits and restored exterior can vary arbitrarily at that row. -/
theorem published_owner_width {Key Slot : Type}
    (directory : Fin T → SiteWords.Directory Key Slot (C+1))
    (places : Fin T → Fin (C+1) → Placed Slot)
    (shape : ∀ u, TypedBatch.SourceShape (places u) (directory u))
    (emitted : ∀ (u : Fin T) (c : Fin C), (directory u).privateWires c.castSucc =
      FinalCell.privateBits N (fun v => (cell v).val) (fun v => (state v).program) c.val)
    (published : ∀ u, let f := Frame.ofMemory (S u).pub ((S u).postMemory (p u))
      ∀ i < f.count, readings ((S u).postMemory (p u)) (f.address i)=f.team →
        (((S u).generated (p u)).cell i).privateWires=(placeAt (places u) i).privateWires)
    (c : Fin C) : (((S (owner c)).generated (p (owner c))).cell c.val).privateWires =
      externalBase N cell c (fun v => (state v).program.size) := by
  obtain ⟨inside,owns⟩ := dispatchOwner S p owner base table c
  have real := published (owner c) c.val inside owns
  obtain ⟨guesses,localSize,_⟩ := FinalReports.bank_sizes N cell (fun v => (state v).program) c
  refine real.trans ((place_private (directory (owner c)) (places (owner c)) (shape (owner c)) c).trans
    ((emitted (owner c) c).trans ?_))
  exact congrArg₂ Nat.add guesses localSize

section Returning
variable {R : ℕ} (S₁ : Fin (R+1) → PositiveTeam id SparseExterior.driver n w) (p₁ : ∀ u, (S₁ u).Prefix)
    (owner₁ : Fin C → Fin (R+1)) (base₁ : Fin (R+1) → ℕ)
    (table₁ : ∀ u, OwnerTable (S₁ u).pub ((S₁ u).postMemory (p₁ u)) ⟨u.val,base₁ u,C⟩ (ownerWord owner₁))

include table₁ in
/-- Read the width on an attained native prefix directly from the two
physical receipts. The sparse task launcher returns its typed row image.
The supported continuation identifies its owner₁ call with that same
logical source, still before independent private bank bits are chosen. -/
theorem submitted_owner_width {Key Slot : Type}
    (directory : Fin (R+1) → SiteWords.Directory Key Slot (C+1))
    (places : Fin (R+1) → Fin (C+1) → Placed Slot)
    (shape : ∀ u, TypedBatch.SourceShape (places u) (directory u))
    (emitted : ∀ (u : Fin (R+1)) (c : Fin C), (directory u).privateWires c.castSucc =
      FinalCell.privateBits N (fun v => (cell v).val) (fun v => (state v).program) c.val)
    (records : Fin (R+1) → ℕ → List Record) (ext : Fin (R+1) → ℕ → SparseExterior.Field)
    (source : (u : Fin (R+1)) → PinStart.SparseSource id (fun v => (S₁ v).start) (u := u) (p₁ u))
    (submitted : ∀ u, (source u).arguments.rows.cells =
      fun i => SparseExterior.logicalCell (placeAt (places u) i) (records u i) (ext u i))
    (seen : ∀ u, let f := Frame.ofMemory (S₁ u).pub ((S₁ u).postMemory (p₁ u))
      ∀ i < f.count, readings ((S₁ u).postMemory (p₁ u)) (f.address i)=f.team →
        ((S₁ u).generated (p₁ u)).cell i=(source u).logicalAt i)
    (c : Fin C) : (((S₁ (owner₁ c)).generated (p₁ (owner₁ c))).cell c.val).privateWires =
      externalBase N cell c (fun v => (state v).program.size) := by
  apply published_owner_width S₁ p₁ owner₁ base₁ table₁ N cell state directory places shape emitted _ c
  intro u f i hi mine
  have hit := congrArg CellInput.privateWires (seen u i hi mine)
  have printed := congrArg CellInput.privateWires (congrFun (submitted u) i)
  exact hit.trans printed

end Returning

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSparsePlacementEvidence.lean
section

/-! # Native source placement retained together with the issued cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM CellPacket CellPacketGeometry.History.Native CellDispatch CompactMachine CellSparse

variable {Key Slot : Type} {C n : ℕ}

/-- The marker-indexed geometric directory which generated a sparse source.
The retained physical field includes the restored exterior and all signed
report bits on the same cell. -/
abbrev SavedSparsePlacement (directory : CellPacketGeometry.SiteWords.Directory Key Slot (C+1))
    (logical : ℕ → CellInput) : Type :=
  PLift (∃ (places : Fin (C+1) → Placed Slot) (extras : ℕ → List Record) (fields : ℕ → SparseExterior.Field),
    TypedBatch.SourceShape places directory ∧
    logical=fun i => SparseExterior.logicalCell (Terminal.placeAt places i) (extras i) (fields i))

/-- Preserve the recorded destination ordinals and exact source received from
the sparse call generator in one copy of the geometric report data. -/
def savedSparsePlacement (directory : CellPacketGeometry.SiteWords.Directory Key Slot (C+1))
    (places : Fin (C+1) → Placed Slot) (shape : TypedBatch.SourceShape places directory)
    (patch : ℕ → Placed Slot) (placed : patch=Terminal.placeAt places) (extras : ℕ → List Record)
    (fields : ℕ → SparseExterior.Field) (logical : ℕ → CellInput)
    (generated : logical=fun i => SparseExterior.logicalCell (patch i) (extras i) (fields i)) :
    SavedSparsePlacement directory logical :=
  ⟨⟨places,extras,fields,shape,placed ▸ generated⟩⟩

namespace PinStart

open BorderVNP.Cube
variable {T dim box lanes candidates symbols w : ℕ} {X Y : Type}
    {KeyAt SlotAt : Y → Type} {cellsAt : Y → ℕ}

/-- The physical marker and sparse field record for one original team. -/
def savedPlacementAt (directory : (f : Y) → CellPacketGeometry.SiteWords.Directory
    (KeyAt f) (SlotAt f) (cellsAt f+1))
    (id : TableEntry dim box lanes candidates symbols → ℕ) (U : X → Fin (T+1) → PinStart SparseExterior.driver n w)
    (f : Y) (z : Σ x, JointPrefix id (U x)) (u : Fin (T+1)) (native : SparseSource id (U z.1) (z.2 u)) : Type :=
  SavedSparsePlacement (directory f) native.logicalAt

/-- The saved placement for each team depends on the selected original
history and on the exact sparse source from that native return. -/
def savedPlacements (directory : (f : Y) → CellPacketGeometry.SiteWords.Directory
    (KeyAt f) (SlotAt f) (cellsAt f+1))
    (id : TableEntry dim box lanes candidates symbols → ℕ) (U : X → Fin (T+1) → PinStart SparseExterior.driver n w)
    (f : Y) (z : Σ x, JointPrefix id (U x)) (native : (u : Fin (T+1)) → SparseSource id (U z.1) (z.2 u)) : Type :=
  (u : Fin (T+1)) → savedPlacementAt directory id U f z u (native u)

end PinStart

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedCallPlacement.lean
section

/-! # Actual sparse placement at every selected global ordinal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.Inherited CellSparse DiagonalTallyCellReports RoutingISA
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native
open CellSparse.Packet CellSparse.Packet.Source RoutingISA.CellPacket

variable {D n d blocks b h K teams slots : ℕ} {P Orig E : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K teams)

/-- Read the returned directory at exactly the total global lookup used by the
sparse producer. The published start and stop markers supplied by the native
geometry are the addresses of the same placed packet. -/
theorem CoreDirectory.nativeCallPlacement
    (geometry : SiteWords.Directory (Fin slots) Orig (B.cells+1)) {p chunk dest header : ℕ}
    (ptr : Orig → E) (args : E → ℕ) (ram : ℕ → ℕ) (publication : Published geometry p chunk dest header ptr args ram)
    (slot : Orig → ℕ) (fs : Orig → List Factor) (ext scratch burst : Fin (B.cells+1) → ℕ)
    (bytes : Fin (B.cells+1) → List Bool) (address : ∀ i, args (ptr i)=slot i)
    (parsedOwner publishedOwner : Fin B.siteRows → ℕ)
    (occupied : ∀ v, parsedOwner (B.siteID v)=publishedOwner (B.siteID v))
    (layout : ReportLayout)
    (returned : ∀ c : Fin B.cells,
      (geometry.privateWires c.castSucc=FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val ∧
        geometry.reports c.castSucc=countFields (FinalCell.countBase N (fun v => (B.cell v).val)
          (fun v => (B.programs v).program) c.val) layout.gadgets layout.countWidth) ∧
      ∀ addr pb db eb sc bu bs, (geometry.placed c.castSucc header addr fs pb db eb sc bu bs).directory =
        FinalCell.directory publishedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
          (fun v => (B.programs v).program) c.val (geometry.reports c.castSucc))
    (hf : B.cells+1+geometry.words.length+(B.cells+1)≤2^p)
    (hs : B.cells+1+(Schema.coords (geometry.referenceRows ptr).length).length+(B.cells+1)≤2^chunk)
    (c : Fin B.cells) :
    let rows := atRanges (dest:=dest) (H:=header) geometry ptr hf hs ram slot fs ext scratch burst bytes
    let pl := Terminal.placeAt rows c.val
    CellMemory pl (pl.publicBase+((Supplement.prefixParts pl).flatMap Part.publicBuffer).length)
        (descriptorBank dest p+ram (descriptorBank dest p+(2^chunk+(Markers.stop hs c.castSucc).val))) ram ∧
    pl.directory=FinalCell.directory parsedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
      (fun v => (B.programs v).program) c.val (countFields
        (FinalCell.countBase N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val)
        layout.gadgets layout.countWidth) ∧
    pl.privateWires=FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val := by
  intro rows pl
  obtain ⟨_,_,read,shape⟩ := B.nativePublishedRows geometry ptr args ram publication slot fs ext scratch burst bytes
    address parsedOwner publishedOwner occupied layout returned
  have same : pl = rows c.castSucc := congrArg rows (Fin.ext (Nat.min_eq_left c.isLt.le))
  rw [same]
  exact ⟨read _,shape c⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSuppliedOriginalDirectories.lean
section

/-! # Keeping the physical launch in the acquired source family -/

namespace OAI
namespace Computability
namespace BorderVNP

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

variable (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)

local_atom "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local_atom "U" => fun x u => (B x u).start
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local_atom "active" => PinStart.preCallSupport U id
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local_atom "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)
    (portSource : (Fin d → Bool) → Ports bits) (ownedSite : ∀ h, Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : (Fin d → Bool) → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (rc : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
    (who : ∀ h, (core h).Route symbols → Fin (core h).cells → Fin (R+1))
    (owner : ∀ (i : Fin d → Bool) (h : Hist) (v : (core h).Route symbols) (u : Fin (R+1)) (j : Fin ((rc i h v).cells u).length),
      who h v ((rc i h v).order ⟨u,j⟩)=u)
    (taskBase : ℕ)

local_atom "Router" => (fun h : Hist => (core h).Route symbols)
local_atom "Report" => CoreDirectory.Proposals core charts rc
local_atom "Bare" => ((x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id))
local_atom "Parsed" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  Router Report
variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
/-- Enumerate the *supplied* native launch of every original team. Its
receipt and placement are dependent fields of that very launch. -/
noncomputable def PreparedHistoryDecoder.suppliedOriginalDirectories
    {Keys Slots : Hist → Type} {cells : Hist → ℕ}
    (directory : (h : Hist) → CellPacketGeometry.SiteWords.Directory (Keys h) (Slots h) (cells h+1))
    (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool), (Σ p : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
        Σ v : (core h).Route symbols, CoreDirectory.Proposals core charts rc i h v) :=
  let front := fun f : Parsed => routedBareTuple routed f
  let localSource := fun (z : Bare) (u : Fin (R+1)) =>
    PinStart.SparseSource id (fun t => (B z.1 t).start) (z.2 u)
  let nativeAt := fun z : Bare => (u : Fin (R+1)) → localSource z u
  let reads := fun (f : Parsed) (z : Bare) (u : Fin (R+1)) (ns : localSource z u) =>
    CoreDirectory.IssuedReceipt core portSource ownedSite bottom charts rc f u (pub u) ((z.2 u).2.val.2.2)
      taskBase (who f.2.1 f.2.2.1) ns.logicalAt
  let held := fun (f : Parsed) (z : Bare) (u : Fin (R+1)) (ns : localSource z u) =>
    SavedSparsePlacement (directory f.2.1) ns.logicalAt
  let record := fun (f : Parsed) (z : Bare) (native : nativeAt z) =>
    PLift (∀ u, reads f z u (native u)) × (∀ u, held f z u (native u))
  fun (packets : ∀ (f : Parsed) (u : Fin (R+1)), Σ ns : localSource (front f) u,
      PLift (reads f (front f) u ns) × held f (front f) u ns) =>
    let acquired (f : Parsed) : (native : nativeAt (front f)) × record f (front f) native :=
      ⟨(fun u => (packets f u).1), ⟨fun u => (packets f u).2.1.down⟩, fun u => (packets f u).2.2⟩
    (acquired,decoder.issuedNativeFamily routed record acquired)

variable {Keys Slots : Hist → Type} {cells : Hist → ℕ}
    (directory : (h : Hist) → CellPacketGeometry.SiteWords.Directory (Keys h) (Slots h) (cells h+1))

/-- The type of the map taking a routed branch and its already issued
per-team packets to the joint native source. -/
noncomputable def PreparedHistoryDecoder.OriginalPacketMap : Type _ :=
  type_of% (decoder.suppliedOriginalDirectories core portSource ownedSite bottom charts rc who taskBase directory)

/-- Keep the type of the original packet map named when installing it on
the much larger concrete calendar. -/
noncomputable def PreparedHistoryDecoder.originalPacketMap :
    PreparedHistoryDecoder.OriginalPacketMap (id:=id) (G:=G) (pub:=pub) (reg:=reg) (pin:=pin)
      (L:=L) (headerWidth:=headerWidth) (code:=code) (args:=args) (fixed:=fixed) (hw:=hw)
      (size:=size) (base:=base) (fit:=fit) (B:=B) core portSource ownedSite bottom charts rc who taskBase directory :=
  decoder.suppliedOriginalDirectories core portSource ownedSite bottom charts rc who taskBase directory

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSuppliedAtRosterRoutes.lean
section

/-! # Data-valued original input on the physical issuer's route -/

namespace OAI
namespace Computability
namespace BorderVNP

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

variable {Keys Slots : Hist → Type} {cells : Hist → ℕ}
    (directory : (h : Hist) → CellPacketGeometry.SiteWords.Directory (Keys h) (Slots h) (cells h+1))

/-- The packet map at the already attained routing on this physical roster. -/
noncomputable def PreparedHistoryDecoder.SuppliedPacketsAtRoute : Type _ :=
  type_of% (decoder.originalPacketMap core roster.ports roster.site roster.bundles roster.charts roster.rows
    roster.team taskBase directory routed)

/-- Retain each supplied native launch along the very routing used by the
physical issuer, with its owner and original signed row data. -/
noncomputable def PreparedHistoryDecoder.suppliedPacketsAtRoute :
    decoder.SuppliedPacketsAtRoute limit burst privateSize core roster taskBase routed directory :=
  decoder.originalPacketMap core roster.ports roster.site roster.bundles roster.charts roster.rows
    roster.team taskBase directory routed

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedRosterIssuance.lean
section

/-! # Issuing at the actual decoder of the selected original roster -/

namespace OAI
namespace Computability
namespace BorderVNP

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

local_atom "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local_atom "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

/-- With the original route already checked at the reader's exact source,
retain the candidate's native issuing operation. -/
noncomputable def PreparedHistoryDecoder.candidateAtRoutes :
    decoder.CandidateIssuance limit burst privateSize core roster taskBase routed :=
  decoder.candidateIssuance limit burst privateSize core roster taskBase routed

/-- The retained operation uses the same source chart as its routed return. -/
noncomputable def PreparedHistoryDecoder.heldAtRoutes
    (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) :
    decoder.HeldIssuance limit burst privateSize core roster taskBase routed kept :=
  decoder.heldIssuance limit burst privateSize core roster taskBase routed kept

variable {Keys Slots : Hist → Type} {cells : Hist → ℕ}
    (directory : (h : Hist) → CellPacketGeometry.SiteWords.Directory (Keys h) (Slots h) (cells h+1))

local_atom "originalPlacement" =>
  PinStart.savedPlacements (fun f : parsedFields => directory f.2.1) id (fun x u => (B x u).start)

/-- For the returned original roster, the saved part is the very placement
and sparse-field array at each selected history's true source directory. -/
noncomputable def PreparedHistoryDecoder.originalHeldAtRoutes :
    decoder.HeldIssuance limit burst privateSize core roster taskBase routed originalPlacement :=
  decoder.heldAtRoutes limit burst privateSize core roster taskBase routed originalPlacement

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOwnerBaseOnFundedPackets.lean
section

/-! # Owner tables on the native calls of the actual funded packets -/

namespace OAI
namespace Computability
namespace BorderVNP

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

variable {Keys Slots : Hist → Type} {cells : Hist → ℕ}
    (directory : (h : Hist) → CellPacketGeometry.SiteWords.Directory (Keys h) (Slots h) (cells h+1))

local_atom "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local_atom "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

local_atom "routeAt" => (fun h : Hist => (core h).Route symbols)
local_atom "reportAt" => CoreDirectory.Proposals core roster.charts roster.rows
private abbrev nativeDomain {X : Sort*} {Y : X → Sort*} (_ : (x : X) → Y x) := X

local_atom "launchedPackets" =>
  decoder.suppliedPacketsAtRoute limit burst privateSize core roster taskBase routed directory

local_atom "truePlacements" =>
  (fun (f : parsedFields) (z : barePrefix) (ns : nativeAt(z)) =>
    (u : Fin (R+1)) → SavedSparsePlacement (directory f.2.1) (ns u).logicalAt)

local notation3 (prettyPrint := false) "next(" calls ")" => (fun z u => @SelectedCalls.next _ _ _ calls z u)
local notation3 (prettyPrint := false) "team(" calls ")" => supportedTeam id B limit burst privateSize (next(calls))
local notation3 (prettyPrint := false) "prep(" calls ")" =>
  (decoder.supported limit burst privateSize (next(calls)) routeAt reportAt routed).val


local notation3 (prettyPrint := false) "actualCalls(" funds ")" =>
  NativeCalls id B limit burst privateSize ((launchedPackets funds).2)

/-- The public base and owner rows on the actual calls that use the second
component of the complete funded packet submission. -/
noncomputable def PreparedHistoryDecoder.ownerBaseOnFundedPackets (funded : nativeDomain launchedPackets)
    (calls : actualCalls(funded)) :
    {a : parsedFields → Fin (R+1) → ℕ //
      PreparedOwned.OwnerTablesAt (team(calls)) (prep(calls)) (fun h => (core h).cells) roster.team a} :=
  decoder.ownerBaseAtRoutes limit burst privateSize core roster taskBase routed
    truePlacements (launchedPackets funded).1 calls

/-- Every field and every receiving team uses the very pre-call base of the
original reader on which the funded inputs were observed. -/
theorem PreparedHistoryDecoder.ownerBaseOnFundedPackets_address (funded : nativeDomain launchedPackets)
    (calls : actualCalls(funded)) (f : parsedFields) (u : Fin (R+1)) :
    (decoder.ownerBaseOnFundedPackets limit burst privateSize core roster taskBase routed directory funded calls).val f u
      = taskBase := rfl



end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalStoredSiteIndices.lean
section

/-! # Indices of the physical receipt at an original calendar site

The input to the sparse packet issuer fixes its owner table, logical row
order, and source calls. The placement equivalence fixes the directory in
the original geometry. These choices precede the receipt of the native
source and are recovered from the types of those two operations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.SignedCalendarAt

open Lean Meta RoutingISA.Evaluator CellPacketGeometry
open BorderVNP.Cube.Physical.NativeAssignments.CoreDirectory

/-- Coordinates of the original owner and read evidence together with the
original saved-placement directory at the same field and team. -/
structure OriginalStoredSiteIndices where
  /-- The owner function whose values the native program reads from its owner bank. -/
  owner : Expr
  /-- The type of a received cell row at the selected field and team. -/
  indexType : Expr
  /-- The native logical index associated to each original row. -/
  index : Expr
  /-- The source call expected at each such row. -/
  want : Expr
  /-- Number of tag keys of the original site directory. -/
  tags : Expr
  /-- The original directory bounds its rows by this parameter plus one. -/
  rows : Expr
  /-- The original geometry directory, before moving the saved placement to the emitted directory. -/
  directory : Expr

/-- The literal dependent pair expected by the supplied packet assembler at
the original field and team. Its first projection is the native source. -/
def originalStoredPacketType (issuer f u : Expr) : MetaM Expr := do
  let .forallE _ packets _ _ ← whnf (← inferType issuer) | throwError "missing original packet map"
  let .forallE _ _ column _ ← whnf packets | throwError "missing original packet field"
  let .forallE _ _ site _ ← whnf (column.instantiate1 f) | throwError "missing original packet team"
  let some sigma ← whnfUntil (site.instantiate1 u) ``Sigma | throwError "expected an original native packet"
  return sigma

private def originalDirectoryIndices (placement : Expr) : MetaM (Expr × Expr × Expr) := do
  forallBoundedTelescope (← inferType placement) (some 1) fun logical conclusion => do
    let some movement ← whnfUntil conclusion ``Iff | throwError "missing original placement equivalence"
    let some available ← whnfUntil movement.getAppArgs[0]! ``Nonempty | throwError "missing original placement"
    let some saved ← whnfUntil available.getAppArgs[0]! ``SavedSparsePlacement |
      throwError "missing original saved sparse directory"
    let #[key,_,rows,directory,_] := saved.getAppArgs | throwError "unexpected saved placement arguments"
    let some keys ← whnfUntil key ``Fin | throwError "expected finite original tags"
    let tags := keys.getAppArgs[0]!
    let free := #[tags,rows,directory].foldl collectFVars {}
    if free.fvarSet.contains logical[0]!.fvarId! then throwError "directory depends on a temporary source"
    return (tags,rows,directory)

/-- Read the seven source coordinates from the issuer at `f` and `u` and the
placement equivalence at that original history. The resulting expressions
contain none of the temporary source, receipt or row variables. -/
def originalStoredSiteIndices (issuer f u placement : Expr) : MetaM OriginalStoredSiteIndices := do
  let (tags,rows,directory) ← originalDirectoryIndices placement
  let site ← originalStoredPacketType issuer f u
  withLocalDeclD `native site.getAppArgs[0]! fun native => do
    let some pair ← whnfUntil (mkApp site.getAppArgs[1]! native) ``Prod |
      throwError "expected the original issued receipt and placement"
    let some lift ← whnfUntil pair.getAppArgs[0]! ``PLift | throwError "missing original receipt"
    let some receipt ← whnfUntil lift.getAppArgs[0]! ``IssuedReceipt | throwError "missing original row evidence"
    let constructor := mkAppN (mkConst ``IssuedReceipt.mk receipt.getAppFn.constLevels!) receipt.getAppArgs
    forallBoundedTelescope (← inferType constructor) (some 2) fun observations _ => do
      let some table ← whnfUntil (← inferType observations[0]!) ``RoutingISA.CellDispatch.OwnerTable |
        throwError "missing the original owner table"
      let owner := table.getAppArgs.back!
      forallBoundedTelescope (← inferType observations[1]!) (some 1) fun row equality => do
        let some read ← whnfUntil equality ``Eq | throwError "missing the logical read at the original row"
        let lhs := read.getAppArgs[1]!
        unless lhs.isApp do throwError "missing the native logical index"
        let indexType ← inferType row[0]!
        let index ← mkLambdaFVars row lhs.appArg!
        let want ← mkLambdaFVars row read.getAppArgs[2]!
        -- The original calendar has shared expressions. Traverse each one only once.
        let free := #[owner,indexType,index,want].foldl collectFVars {}
        for temporary in (observations.push native) ++ row do
          if free.fvarSet.contains temporary.fvarId! then throwError "source read depends on a temporary witness"
        return ⟨owner,indexType,index,want,tags,rows,directory⟩

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourceReportVisitWords.lean
section

/-! # Source reports on the returned control memory and the native cell stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open VPVNP.BurstRAM Packing RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep FiniteEvaluator.OpenSuffix
open DiagonalTallyAllocation

variable {l k : ReportLayout} {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {mem : Memory w} {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}

/-- Read the actual grouped headers and delivered one-copy words after the
four native controls, on every proposed assignment in the reindexed source
directory. The report assignment can change every selectable bit. -/
theorem received_source_after_controls (d : BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (sortWidth : ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (ret : Returns controls pub mac s mem) (src : List (ReportCell k)) :
    let H : Inputs := ⟨d,BundleDirectory.groups owner fun j => (source j).header,sortWidth,rows⟩
    let raw := hostImage (pub 0).val (readings mem)
    let cs := directoryCells d rows l owner source (grouped d owner source raw) counts
    H.ReturnImage ret → Bindings pre d rows l → rows.Room w → l.ScannerControls raw →
    l.control+28 ≤ banks.bankStart → (l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control) →
    (∀ j,(∃ c∈cs,(owner j).val=c.number) → (source j).delivered l description raw ∧ (source j).SiteRoom l w description) →
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride → SameReportCells cs src →
    ∀ z : ReportAssignments src, ∀ c ∈ z.val, c.Received w description (readings ret.val.2.2) := by
  intro H raw cs image bind room words before separate delivered alloc intervals same z
  have original := physicalInput_owned d rows l owner source bind w description raw counts room words before separate
    delivered alloc intervals
  exact same.source_received _ (fun c hc => image.2.2.symm ▸ original.received c hc) z

end DiagonalTallyCellReports.ReportDirectory

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports

variable {T C : ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (src : (u : Fin T) → ReportAssignments (R.cells u))

/-- Per-team finite tapes for the proposed source rows, extended by false
beyond the reserved report stream. -/
noncomputable def sourceReportStream (u : Fin T) (p : ℕ) : Bool :=
  if h : p < (reportBits (R.cells u)).length then
    (reportAssignmentEquiv (R.cells u)).symm (src u) ⟨p,h⟩ else false

/-- At the true native owner and compact ordinal, the report chosen on the
entire global stream is the concrete cell of this team's proposal. -/
theorem reportedWithTape_source (u : Fin T) (i : Fin (R.cells u).length) :
    R.reportedWithTape (R.sourceReportStream src) (fun _ => 0) (R.order ⟨u,i⟩) =
      (src u).val.get (Fin.cast (src u).length.symm i) := by
  have same : cellsOfTape (R.cells u) ((reportAssignmentEquiv (R.cells u)).symm (src u))=(src u).val :=
    congrArg Subtype.val ((reportAssignmentEquiv (R.cells u)).apply_symm_apply (src u))
  let get (j : (u : Fin T) × Fin (R.cells u).length) :=
    (tapeCells (R.sourceReportStream src j.1) 0 (R.cells j.1)).get (Fin.cast (tapeCells_length ..).symm j.2)
  refine (congrArg get (R.order.symm_apply_apply ⟨u,i⟩)).trans ?_
  have equalGet : ∀ {xs ys : List (ReportCell l)}, xs=ys →
      ∀ (a : Fin xs.length) (b : Fin ys.length), a.val=b.val → xs.get a=ys.get b := by
    rintro xs _ rfl a b hv
    exact congrArg xs.get (Fin.ext hv)
  exact equalGet same _ _ rfl


end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

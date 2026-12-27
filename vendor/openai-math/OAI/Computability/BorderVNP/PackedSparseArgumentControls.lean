-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalNativeTerminalCell
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.PackedHistoryChosenProjectedReserved
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.GeometryGateCeiling
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
import OAI.Computability.BorderVNP.TransmissionStartupArena
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds

-- OAI/Computability/BorderVNP/CellPacketGeometryProfileReturn.lean
section

/-! # Cell packets and all control words on a complete native profile return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator

/-- The actual output memory of any returning pin-and-geometry path contains
the declared packet words. The proof also covers words on which acceptance is
discovered only by observing a return. -/
theorem ProfilePaths.words_of_return {w k o time dest : ℕ} {body : Code} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin k → Bool) → Memory w → Prop}
    (paths : ProfilePaths body k pub mac bank mem ok time dest words resident)
    (run : Returns body pub mac bank mem) :
    ∀ i, readings run.val.2.2 (dest+i.val) = words i := by
  obtain ⟨p,h⟩ := paths.outputs (paths.passes.mp ⟨run⟩)
  obtain ⟨g,rfl⟩ := p.surjective run
  exact (h g).2.2.2

end PackedHistoryCircuit

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs VPVNP RoutingISA.Evaluator

variable {s : Shape} {n C d k w t cap q J P active reserve control : ℕ}
variable {X Y Z H R B E Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (fields : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (E × Fin w)) (valid : Z ⊕ Bool)
variable (S : FrozenTape.Schema R B)
local notation3 "L₀" => FinalTies.tieSchema s.edges n w
local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
variable (priv : Fin (C+1) → E) (reports : Fin (C+1) → List (List E))
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (original : Fin J → Fin s.sites) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 "y₀" => Retained.branch aug ord fit x word
local notation3 "z₀" => src.eval y₀
local notation3 "h₀" => keep.eval y₀
local notation3 "read₀" => Sum.elim z₀ h₀
local notation3 "c₀" => TerminalTable.cell F cp z₀
local notation3 "off₀" => TerminalTable.bitStart F z₀
local notation3 "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- Full positive preparations, including any fresh pin choices, expose the
cell assignments, routing arrays, declared control operands, every public
packet word and every opaque descriptor reference at their actual RAM
addresses. This applies before subsequent private cells are evaluated. -/
theorem prepared_packet (fs : Orig → List Factor)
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
    (width : w≤W) (constants : ∀ bit, src.eval y₀ (.inr bit) = bit)
    {body : Code} {guess time : ℕ} {ok : Prop} {resident : (Fin guess → Bool) → Memory W → Prop}
    (paths : ProfilePaths body guess pub mac bank mem ok time dest
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) resident)
    (run : Returns body pub mac bank mem) :
    let out := readings run.val.2.2
    Image F original livePorts z₀ dest out ∧
    (∀ i : Fin (C+(J+C)), out (dest+s.edges*3+RoutingOutputs.count s.edges C J P+i.val) =
      value (fun j => (privateViews F original).eval z₀ (i,j))) ∧
    (∀ i, out (controlsBase dest s.edges C J P+i.val) = (controls i).val) ∧
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      out ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) := by
  intro out
  have wordImage := paths.words_of_return run
  obtain ⟨routing,owners,ctl,bytes⟩ := Retained.packet_image_of_words F hk width original livePorts controls emit₀ src keep
    y₀ constants dest run.val.2.2 wordImage
  refine ⟨routing,owners,ctl,?_⟩
  exact published_words F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state fs hist physical
    resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom
    bounds sourceRoom descRoom header bytes

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorDescriptorOrder.lean
section

/-! # The real inverse descriptor-sort ranks respect the physical cell order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding
open private field keyPin natBit from OAI.Computability.BorderVNP.CellPacketGeometryArrays
open private key_mono from OAI.Computability.BorderVNP.CellPacketGeometryMarkers

/-- Ranks in the returned inverse chunk sort, at the two marker indices for
every cell (including the spare). -/
structure DescriptorRanks (C stops db bank : ℕ) (mem : ℕ → ℕ) : Prop where
  startBound : ∀ c : Fin C, mem (bank+(2^db+c.val))<2^db
  stopBound : ∀ c : Fin C, mem (bank+(2^db+(stops+c.val)))<2^db
  separate : ∀ a b : Fin C, a<b →
    mem (bank+(2^db+(stops+a.val))) < mem (bank+(2^db+b.val))

/-- Both physical inverse-sort banks, including the public-word bound needed
when scanning the immutable public buffer up to the descriptor bank. -/
structure PacketRanks (C stops p d dest : ℕ) (mem : ℕ → ℕ) : Prop
    extends DescriptorRanks C stops d (descriptorBank dest p) mem where
  publicBound : ∀ j : Fin (2^p), mem (dest+(2^p+j.val))<2^p

/-- The complete ranks survive later writes when the real inverse-sort words
are retained. The only capacity used here is the fixed size of that sort. -/
theorem DescriptorRanks.readback {C stops d bank : ℕ} {first last : ℕ → ℕ}
    (rank : DescriptorRanks C stops d bank first) (space : stops+C≤2^d)
    (agree : ∀ j : Fin (2^d), last (bank+(2^d+j.val))=first (bank+(2^d+j.val))) :
    DescriptorRanks C stops d bank last := by
  have start (c : Fin C) := agree ⟨c.val,by have := c.isLt; omega⟩
  have stop (c : Fin C) := agree ⟨stops+c.val,by have := c.isLt; omega⟩
  refine ⟨fun c => (start c).trans_lt (rank.startBound c),fun c => (stop c).trans_lt (rank.stopBound c),?_⟩
  intro a b less
  exact (stop a).trans_lt ((rank.separate a b less).trans_eq (start b).symm)

namespace Schema

variable {σ E : Type} [Fintype σ] [Fintype E] {C N M k w p d : ℕ}

/-- Marker keys are hardwired to the cell ordinal. No hypothesis on the
data keys or the private descriptors is needed for their inverse ranks. -/
theorem packet_marker_ranks_of_output (fit : C+N+C≤2^p) (space : C+(coords M).length+C≤2^d)
    (dest H : ℕ) (refs : Fin M → Reference N E) (upstream : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (keysFit : C<2^k) (sourceFit : dest+2^p<2^w) (hd : 2^d≤2^w) (header : H<2^w) (one : 1<2^w)
    (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total p d), mem (dest+i.val)=value (fun j =>
      (joint (source C p d upstream) (expression C d fit dest H refs)).eval x (.inl (i,j)))) :
    PacketRanks C (C+(coords M).length) p d dest mem := by
  let frame := source C p d upstream
  let up := frame.eval x
  let key := fun i : Fin (2^d) => value fun j => up (.inr (.inl (i,j)))
  obtain ⟨π,_,_,publicRanks,second⟩ := joint_values frame (expression C d fit dest H refs) x (by omega) hd
  obtain ⟨τ,order,_,inverse⟩ := second (fun i => expression_fits fit dest H refs up π i sourceFit header one)
  have ranks (i : Fin (2^d)) : mem (descriptorBank dest p+(2^d+i.val))=(τ.symm i).val := by
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd]
      using (output (outputIndex (.inr (.inr i)))).trans (inverse i)
  have left (c : Fin C) : key (Markers.start space c)=c.val := by
    simp [key,up,frame,source,Frame.step_eval,field,keyPin,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      Nat.mod_eq_of_lt (c.isLt.trans keysFit)]
  have right (c : Fin C) : key (Markers.stop space c)=c.val := by
    simp [key,up,frame,source,Frame.step_eval,field,keyPin,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      Nat.mod_eq_of_lt (c.isLt.trans keysFit)]
  constructor
  swap
  · intro j
    exact ((output (outputIndex (.inl (.inr j)))).trans (publicRanks j)).trans_lt (π.symm j).isLt
  refine ⟨fun c => (ranks (Markers.start space c)) ▸ (τ.symm (Markers.start space c)).isLt,
    fun c => (ranks (Markers.stop space c)) ▸ (τ.symm (Markers.stop space c)).isLt,?_⟩
  intro a b less
  change mem (_+(2^d+(Markers.stop space a).val)) < mem (_+(2^d+(Markers.start space b).val))
  rw [ranks,ranks]
  by_contra! bad
  have rev := key_mono key τ order (show τ.symm (Markers.start space b)≤τ.symm (Markers.stop space a) from bad)
  simp only [Function.comp_apply,Equiv.apply_symm_apply,left,right] at rev
  exact (Nat.not_le_of_gt less) rev

end Schema

namespace LiveWords

open Packing.BankPacket

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C q k w : ℕ}

/-- The native site-major directory inherits these ranks without assumptions on
the current branch's records, strings, or owners. -/
theorem Template.ordered_descriptor_ranks (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s<2^q) (dest H : ℕ) (x : σ → Bool) (keysFit : C<2^k)
    (sourceFit : dest+2^T.publicDepth<2^w) (hd : 2^T.chunkDepth≤2^w) (header : H<2^w) (one : 1<2^w)
    (mem : ℕ → ℕ) (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val)=
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    PacketRanks C (C+(Schema.coords T.chunkLabels.length).length) T.publicDepth T.chunkDepth dest mem :=
  Schema.packet_marker_ranks_of_output T.sort_rooms.1 T.sort_rooms.2.1 dest H (T.reference baseOwner pin)
    (T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad) x keysFit sourceFit hd header one mem output

end LiveWords

namespace History.Native

open Packing.Inherited FrozenTape LiveWords CellSparse Packet GeometryFrameEncoding

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

/-- Read the sorted descriptor ranks from the same retained terminal bus that
produces the finite evaluator's cell packet. The record payload and the
private geometry may vary arbitrarily between returned histories. -/
theorem Feeds.ordered_descriptor_ranks (F : Feeds σ R B U V E a d t k w)
    (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (hd : d≤q) (ht : t≤q) (room : a<2^q) (keysFit : C+1<2^k)
    (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
    (pad : (roster a S L).length<2^q) (dest H : ℕ) (x : σ → Bool) (mem : ℕ → ℕ)
    (sourceFit : dest+2^(template S L boxes sh lh priv rep).publicDepth<2^w)
    (descFit : 2^(template S L boxes sh lh priv rep).chunkDepth≤2^w) (header : H<2^w) (one : 1<2^w)
    (output : ∀ i : Fin (Total (template S L boxes sh lh priv rep).publicDepth (template S L boxes sh lh priv rep).chunkDepth),
      mem (dest+i.val)=value (fun j => (F.ordered S L boxes sh lh priv rep hd ht room
        (Nat.lt_trans (Nat.lt_succ_self C) keysFit) hs hl base pointer pad dest H).eval x (.inl (i,j)))) :
    let T := template S L boxes sh lh priv rep
    PacketRanks (C+1) (C+1+(CellPacketGeometry.Schema.coords T.chunkLabels.length).length)
      T.publicDepth T.chunkDepth dest mem := by
  let croom := Nat.lt_trans (Nat.lt_succ_self C) keysFit
  let upstream := source (cap := cap) S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
    hd ht room croom hs hl
  let origin := anchors S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w) hd ht room
  apply (template S L boxes sh lh priv rep).ordered_descriptor_ranks upstream origin base pointer pad dest H
    (F.frame.eval x) keysFit sourceFit descFit header one mem
  intro i
  exact (output i).trans (congrArg value (funext fun j => F.ordered_eval S L boxes sh lh priv rep hd ht room
    (Nat.lt_trans (Nat.lt_succ_self C) keysFit) hs hl base pointer pad dest H x (.inl (i,j))))

end History.Native

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingPublishedRun.lean
section

/-! # Native private placement and demand publication in one execution

From the actual geometry result, run the original-site prefix pass and then the compact
directory writer in the same memory. The output includes exactly the positive rows and
the true row count. Address room is obtained from the real cell-bank sizes and public
dimensions. An arbitrary value read by an unused terminal slice places no constraint on
the initial memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D s m n C d k b W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ]

set_option maxHeartbeats 1000000 in
/-- One real native instruction trace computes the occupied placements and all seven-word
delivery records. Its two portions make no guesses and have positive sign. -/
theorem Image.publish_directory (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n C d k b σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : Fin (dir.teams*dir.sites) → P)
    (origin base gap extent : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin (readings mem))
    (header : Header (pub 0).val origin m C dir.entries (readings mem))
    (shape : Directory.ISA.frameLayout (readings pub) (readings mem) = dir)
    (dest : frameField (readings pub) (readings mem) 8 = base)
    (readGap : readings mem (readings mem ((pub 0).val+92)+8) = gap)
    (controlRoom : readings mem ((pub 0).val+92)+8 < 2^W)
    (before : (pub 0).val+92 < base) (reserve : base+7*dir.candidates ≤ origin)
    (bounds : dir.DestinationBounds) (teams : 0 < dir.teams) (fields : 0 < dir.fields)
    (sites : dir.processors ≤ dir.sites) (originals : dir.entries ≤ dir.teams*dir.sites)
    (cap : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ extent) :
    let head := (pub 0).val
    let b₀ := bases origin m C dir.entries
    let q := privateLayout head origin m C dir.entries dir.description gap
    Directory.ISA.wordBound (Directory.ISA.placementBound dir b₀.privatePairs b₀.livePairs extent) < 2^W →
    ∃ (es fs : List (TeamRAM.Event W)) (t u : Bank W) (mid : Memory W),
      let rows := dir.directory (Directory.ISA.placement (readings mid) b₀.privatePairs)
        (Directory.ISA.placement (readings mid) b₀.livePairs)
      let result := Directory.ISA.publish mid head base rows
      Runs pub mac PrivatePlacement.program bank mem es t mid ∧ q.Image (readings mem) dir.entries (readings mid) ∧
      Runs pub mac Directory.ISA.program t mid fs u result ∧
      Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program) bank mem (es++fs) u result ∧
      traceCost (es++fs) ≤ PackedHistoryCircuit.deliveryScanTicks dir.entries dir.teams dir.sites ∧
      ∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus := by
  intro head b₀ q room
  let B := Directory.ISA.placementBound dir b₀.privatePairs b₀.livePairs extent
  have small : B < 2^W := by
    refine lt_of_le_of_lt ?_ room
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have limits : b₀.livePairs ≤ B ∧ extent ≤ B := by dsimp [B,Directory.ISA.placementBound]; omega
  have lo : origin ≤ b₀.livePairs := by dsimp [b₀,bases]; omega
  have hl : base ≤ origin := (Nat.le_add_right ..).trans reserve
  have headerRoom := before.trans_le (hl.trans (lo.trans limits.1))
  have entries : readings mem (head+66) = dir.entries := congrArg Directory.Layout.entries shape
  have desc : readings mem (head+69) = dir.description := congrArg Directory.Layout.description shape
  obtain ⟨es,t,mid,run,ct,pref⟩ := img.private_run N cell aux siteID edgeID portID F net code fit original live
    pub mac bank mem origin dir.description gap header entries desc readGap (headerRoom.trans small) controlRoom
    (limits.1.trans_lt small) (fun c => (cap c).trans_lt (limits.2.trans_lt small))
  change q.Image (readings mem) dir.entries (readings mid) at pref
  have kept (j : ℕ) (hj : j≤92) : frameField (readings pub) (readings mid) j =
      frameField (readings pub) (readings mem) j := by
    apply private_before_ends pref
    change head+j < (bases origin m C dir.entries).ends
    dsimp only [bases]
    omega
  have now : Directory.ISA.frameLayout (readings pub) (readings mid) = dir := by
    rw [←shape]
    dsimp only [Directory.ISA.frameLayout]
    rw [kept 1 (by decide),kept 2 (by decide),kept 3 (by decide),kept 4 (by decide),
      kept 66 (by decide),kept 67 (by decide),kept 68 (by decide),kept 69 (by decide),kept 70 (by decide)]
  have offsets := img.occupied_offsets N cell aux siteID edgeID portID F net code fit original live
    head origin dir.description gap extent (readings mem) (readings mid) pref cap
  have hp : origin ≤ b₀.privatePairs := by dsimp [b₀,bases]; omega
  obtain ⟨fs,u,writer,cf⟩ := Directory.ISA.occupied_program_runs pub mac t mid dir base b₀.privatePairs b₀.livePairs
    extent bounds teams fields sites originals now ⟨(kept 8 (by decide)).trans dest,
      (kept 64 (by decide)).trans header.privatePairs,(kept 65 (by decide)).trans header.livePairs⟩
    offsets.1 offsets.2 room (by change head+70<base; omega) ⟨reserve.trans hp,reserve.trans lo⟩
  have joint := run.seq writer
  refine ⟨es,fs,t,u,mid,run,pref,writer,joint,?_,?_⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add ct cf
  · exact joint.unsigned_events (by decide)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryDemandPublication.lean
section

/-! # The positive demand directory on each real chosen profile return

The actual return carries the installed ordinary and extended scalar words, the emitted
28 controls, and the final placement image. Both native placement passes continue from
that return's registers and memory, with no further profile choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing GeometryFrameEncoding
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport TeamContraction.ProcessorSlots
open DiagonalResidueRAM

variable {K s m n C d k b W o guesses time origin dg : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {S Z : Type*} [Fintype S] [Fintype Z]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- On every accepting execution of the real profile reader, the private prefix and
directory scanner publish exactly the chosen physical rows into the reserved workspace.
The initial scalar words are decoded from the actual startup. -/
theorem profile_demand_publication (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : CellAddressCircuit.Fields s m n C d k b (S ⊕ Bool)) (source : Frame Z S) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F ((withSewnFields source).eval input))
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (width : b ≤ W) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (controls : Fin 28 → Fin (2^b)) (rest : Frame (S ⊕ Bool) (Outputs o b))
    (arena : StartupArena) (team : Fin arena.teams) (slot : ℕ) (p : ReferencePacket W dg)
    (other : Arg → Word W) (body : Code) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W) (ok : Prop)
    {PF : Pins.ProcessorFields (arena.operands team slot p).layout} (frame : BroadcastFrame) (A : AdviceLayout)
    (headerBits : List Bool) (extent : ℕ) :
    let a := D.teams*D.sites
    let B := arena.operands team slot p
    let pub := B.bank (core (withDemandBase other arena.next) origin m C)
    let words := fun i => ParseBatchSort.value (fun j => (controlEmitter F hk (siteID ∘ original) (portID ∘ live)
      rest source controls).eval input (i,j))
    let resident := fun g after => BootResidence (F:=PF) (k:=guesses) arena team slot p frame A pub mac headerBits mem bank g after ∧
      Header arena.frame origin m C D.entries (readings after) ∧
      readings after (arena.frame+92) = controlsBase origin m C D.entries a ∧ DirectoryHeader D arena.frame after
    let q := privateLayout arena.frame origin m C D.entries D.description (controls 8).val
    let t := bases origin m C D.entries
    ProfilePaths body guesses pub mac bank mem ok time origin words resident →
    B.Fits W → D.teams = B.layout.teams ∧ D.processors = B.layout.processors ∧
      D.literal = B.layout.literal ∧ D.link = B.layout.link →
    D.DestinationBounds → 0 < D.teams → 0 < D.fields → D.processors ≤ D.sites → D.entries ≤ a →
    arena.next+7*D.candidates ≤ origin → controlsBase origin m C D.entries a+8 < 2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+(controls 8).val+D.entries*D.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound D t.privatePairs t.livePairs extent) < 2^W →
    ∀ v : Returns body pub mac bank mem, ∃ (es fs : List (TeamRAM.Event W)) (z u : Bank W) (mid : Memory W),
      let rows := D.directory (Directory.ISA.placement (readings mid) t.privatePairs)
        (Directory.ISA.placement (readings mid) t.livePairs)
      let result := Directory.ISA.publish mid arena.frame arena.next rows
      Runs pub mac PrivatePlacement.program v.val.2.1 v.val.2.2 es z mid ∧
      q.Image (readings v.val.2.2) D.entries (readings mid) ∧
      Runs pub mac Directory.ISA.program z mid fs u result ∧
      Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program) v.val.2.1 v.val.2.2 (es++fs) u result ∧
      traceCost (es++fs) ≤ deliveryScanTicks D.entries D.teams D.sites ∧
      ∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus := by
  intro a B pub words resident q t paths fit dims bounds teams fields sites originalCap reserve controlRoom cap wordRoom v
  obtain ⟨E,effects⟩ := paths.outputs (paths.passes.mp ⟨v⟩)
  obtain ⟨g,rfl⟩ := E.surjective v
  let h := E g
  obtain ⟨⟨_,z,saved,_,boot,kept⟩,header,ptr,ext⟩ := paths.memory h g (effects g).1
  have same : (pub 0).val = arena.frame := B.frameBase_word _ fit
  have first := (resident_frames arena team slot p (Pins.extendGuess g) same boot kept).1
  have low : arena.frame+112 ≤ arena.next := by
    dsimp [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have nextRoom : arena.next < 2^W :=
    ((Nat.le_add_right ..).trans reserve).trans_lt
      ((show origin ≤ controlsBase origin m C D.entries a by dsimp [controlsBase,bases]; omega).trans_lt (by omega))
  have ext' : DirectoryHeader D (pub 0).val h.val.2.2 := same ▸ ext
  obtain ⟨shape,base⟩ := decoded_demand_header D B other arena.next origin m C h.val.2.2 dims fit nextRoom fields first ext'
  obtain ⟨img,_,control⟩ := profile_controls F hk (siteID ∘ original) (portID ∘ live) rest source controls input
    origin h.val.2.2 width (effects g).2.2.2
  have run := img.publish_directory D N cell aux siteID edgeID portID F rep ids wireFit original live
    origin arena.next (controls 8).val extent pub mac h.val.2.1 h.val.2.2 (same ▸ header) shape base
    (by rw [same,ptr]; exact control 8) (by rw [same,ptr]; exact controlRoom)
    (by rw [same]; omega) reserve bounds teams fields sites originalCap cap wordRoom
  simpa only [same] using run

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalChosenPinPublication.lean
section

/-! # Publishing the reached frozen profile after its own physical pin return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit Packing

variable {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
    (boot : Runs pub mac JointHeader.bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pins v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)

include boot stable positive pinChoices readChoices in
/-- Decompose the complete profile run on its selected Boolean pin. The
geometry finishes at exactly the returned RAM and registers, with its
entire clock accounted for before any group or private call. -/
theorem chosenGeometryAfterPin (v : Fin k → Bool) :
    ∃ geo : Returns GeometryAdvice.reconstruct pub mac (pins v).val.2.1 (pins v).val.2.2,
      geo.val.2 = (profile v).val.2 ∧ geo.val.1.flatMap TeamRAM.Event.choices=[] ∧
        traceCost (profile v).val.1 = traceCost trace+2+traceCost (pins v).val.1+traceCost geo.val.1 := by
  obtain ⟨z,m,pre,head,rfl,start,copy⟩ := Runs.seq_iff.mp boot
  obtain ⟨rest,shape,tail⟩ := (evaluation_startup_iff f pinGeometry start copy stable positive).mp (profile v).property
  obtain ⟨r,mem,ps,gs,split,prepare,read⟩ := Runs.seq_iff.mp tail
  let chosen : Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved := ⟨(ps,r,mem),prepare⟩
  obtain ⟨a,ha⟩ := pins.surjective chosen
  have events : (pins a).val.1 = ps := congrArg (fun t => t.val.1) ha
  have exactPin : ps.flatMap TeamRAM.Event.choices = List.ofFn a := events ▸ pinChoices a
  have none : (dispatchPrefix f saved pre head).flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => List.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero ((dispatchPrefix_effects f start copy).1.choices e he))
  have stream := readChoices v
  rw [shape,split,List.flatMap_append,none,List.nil_append,List.flatMap_append,exactPin] at stream
  have len := congrArg List.length stream
  simp only [List.length_append,List.length_ofFn] at len
  have silent : gs.flatMap TeamRAM.Event.choices = [] := List.length_eq_zero_iff.mp (by omega)
  rw [silent,List.append_nil] at stream
  obtain rfl := List.ofFn_injective stream
  have pair : (pins a).val.2 = (r,mem) := congrArg (fun t => t.val.2) ha
  have actual : Runs pub mac GeometryAdvice.reconstruct (pins a).val.2.1 (pins a).val.2.2 gs
      (profile a).val.2.1 (profile a).val.2.2 := by
    rw [pair]
    exact read
  let geo : Returns GeometryAdvice.reconstruct pub mac (pins a).val.2.1 (pins a).val.2.2 :=
    ⟨(gs,(profile a).val.2),actual⟩
  exact ⟨geo,rfl,silent,(profile_at_pin_return f (start.seq copy) stable positive pins pinChoices profile readChoices a geo).2.2⟩

include boot stable positive pinChoices readChoices in
/-- A fitted placement and publication on the profile's output give the two
actual consecutive stage returns on that pin, with the same intermediate and
final RAM, even before the group scheduler has run. -/
theorem chosenPin_publication (v : Fin k → Bool) {es fs mid placed after published}
    (place : Runs pub mac PrivatePlacement.program (profile v).val.2.1 (profile v).val.2.2 es mid placed)
    (publish : Runs pub mac Directory.ISA.program mid placed fs after published) :
    ∃ epoch : Returns epochPlacement pub mac (pins v).val.2.1 (pins v).val.2.2,
    ∃ dir : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2,
      epoch.val.2=(mid,placed) ∧ dir.val=(fs,after,published) ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧ dir.val.1.flatMap TeamRAM.Event.choices=[] ∧
      traceCost trace+2+traceCost (pins v).val.1+traceCost epoch.val.1+traceCost dir.val.1 =
        traceCost (profile v).val.1+traceCost es+traceCost fs := by
  obtain ⟨geo,endState,silent,cost⟩ := chosenGeometryAfterPin f boot stable positive pins pinChoices profile readChoices v
  have first := geo.property
  change Runs pub mac GeometryAdvice.reconstruct _ _ geo.val.1 (geo.val.2).1 (geo.val.2).2 at first
  rw [endState] at first
  let epoch : Returns epochPlacement pub mac (pins v).val.2.1 (pins v).val.2.2 :=
    ⟨(geo.val.1++es,mid,placed),first.seq place⟩
  have ep : es.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun a ha => (place.unsigned_events (by decide) a ha).1
  have de : fs.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun a ha => (publish.unsigned_events (by decide) a ha).1
  refine ⟨epoch,⟨(fs,after,published),publish⟩,rfl,rfl,?_,de,?_⟩
  · change (geo.val.1++es).flatMap TeamRAM.Event.choices=[]
    simp only [List.flatMap_append,silent,ep,List.nil_append]
  · change _ + traceCost (geo.val.1++es) + traceCost fs = _
    rw [Transmission.cost_append,cost]
    omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeRouteWindow.lean
section

/-! # The measured cost of the four real routing passes at a prepared signed branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Transmission Finset TeamContraction.ProcessorSlots
open private route_iff from OAI.Computability.BorderVNP.CubeLabelNetworkRun
open private prepare_iff from OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
variable {w : ℕ}

/-- The native range scan pays the selected role's real per-bit rate, including the
smaller rate for outbound original data. This holds for every accepted word spelling. -/
theorem transmission_image_cost {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : l.Image row before (readings m)) (al : l.Allocated w) (ordered : l.Ordered)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before) (hf : (pub 0).val=l.frame)
    (loaded : l.frameFields before) (f : BroadcastFrame) (atFrame : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (teams : f.teams=l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : RouteRanges l pub m) (z : TableReturn pub mac s m) :
    let team := directoryFrame pub m 0
    traceCost z.val.1 ≤ setup.slots+(20+decision.depth)*l.count+
      (∑ i ∈ range l.count, (tableRange l m i).teamCost team)+1 := by
  intro team
  let a := Schedule.of_table image al pub hf loaded f atFrame fit teams capacity
  let rows := tableRange l m
  have count := image_count image al pub hf loaded
  have spans (i : ℕ) (hi : i < (directoryFrame pub m 13).val) : ScheduledRange f _ (rows i) :=
    ScheduledRange.of_table image al rowsFit initial f teams (count ▸ hi)
  have teamVal : team.val = f.team := by simpa [team,directoryFrame,frameField,readings] using a.frame.1
  have table := image_directory image al pub hf loaded
    (fun i hi => Range.directorySeparated_of_ordered ordered _ _ (ranges.destinations i hi))
  have safe := allTableArithmetic rows team a teamVal (directoryFrame pub m 13).val spans
    (fun i hi => teams.symm ▸ Range.scheduleSeparated_of_ordered image ordered pub hf loaded _ _ (ranges.destinations i (count ▸ hi)))
  obtain ⟨bits,permit,_,stream⟩ := table_sound rows pub mac m s table safe z.property
  have cost := (table_return_effects rows pub mac m s bits (table bits) permit z stream).2.1
  simpa only [count] using cost

/-- Charge the exact startup, pin and all four routing stages to the paper's physical core
budget. The post-schedule row fields are read from the actual returned scheduler memory. -/
theorem coreTicks_covers_route (l : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (ordered : l.Ordered) (rowsFit : l.RowsFit w row)
    (hf : (pub 0).val=l.frame) (loaded : l.frameFields (readings m)) (initial : l.recordsMatch row (readings m))
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams=l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : ∀ mt : Memory w, l.Image row (readings m) (readings mt) → RouteRanges l pub mt)
    (used pinTicks count : ℕ) (startup : used ≤ jointBudget count w+f.readTicks+2)
    (pins : pinTicks ≤ pinSetup.slots+17*(f.processors*f.literal)+1) :
    ∃ mt : Memory w, l.Image row (readings m) (readings mt) ∧
      ∀ z : Returns route pub mac s m, used+pinTicks+traceCost z.val.1 ≤
        coreTicks count f l row (tableRange l mt) (directoryFrame pub mt 0) := by
  obtain ⟨es,t,mt,pre,ct,_,image⟩ := scheduleTable_image pub mac s m l row al rowsFit hf loaded initial
  change l.Image row (readings m) (readings mt) at image
  have test := route_checks pub mac t mt image al ordered rowsFit hf loaded f im fit teams capacity
  refine ⟨mt,image,?_⟩
  rintro ⟨⟨fs,q,mq⟩,go⟩
  obtain ⟨x,mx,as,bs,rfl,begin,transmit⟩ := Runs.seq_iff.mp (route_iff.mp go)
  obtain ⟨y,my,cs,ds,rfl,schedule,checks⟩ := Runs.seq_iff.mp begin
  obtain ⟨rfl,rfl,rfl⟩ := schedule.unique_of_deterministic (by decide) pre
  obtain ⟨rfl,passed⟩ := test.sound checks
  obtain ⟨hs,_,valid,cost⟩ := test.complete passed
  obtain ⟨rfl,_,_⟩ := checks.unique_of_deterministic (by decide) valid
  have scan := transmission_image_cost pub mac x _ image al ordered rowsFit initial hf loaded f
    (image.broadcast_of_ordered ordered hf im) fit teams capacity (ranges _ image) ⟨(bs,q,mq),transmit⟩
  change used+pinTicks+traceCost ((cs++ds)++bs) ≤ _
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at ct cost scan ⊢
  unfold coreTicks routingCheckTicks
  omega

/-- Charge the same routing kernel when the physical history interpreter already supplies
a combined startup, pin and pre-route charge. The arithmetic cancels both fixed prefix
allowances, which prevents charging the literal input scan twice. -/
theorem coreTicks_covers_profile_route (l : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (ordered : l.Ordered) (rowsFit : l.RowsFit w row)
    (hf : (pub 0).val=l.frame) (loaded : l.frameFields (readings m)) (initial : l.recordsMatch row (readings m))
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams=l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : ∀ mt : Memory w, l.Image row (readings m) (readings mt) → RouteRanges l pub mt)
    (count prefixCost beforeTicks : ℕ)
    (paid : prefixCost ≤ (jointBudget count w+f.readTicks+2)+(pinSetup.slots+17*(f.processors*f.literal)+1)+beforeTicks) :
    ∃ mt : Memory w, l.Image row (readings m) (readings mt) ∧
      ∀ z : Returns route pub mac s m, prefixCost+traceCost z.val.1 ≤
        coreTicks count f l row (tableRange l mt) (directoryFrame pub mt 0)+beforeTicks := by
  obtain ⟨mt,image,cost⟩ := coreTicks_covers_route l row pub mac s m al ordered rowsFit hf loaded initial
    f im fit teams capacity ranges (jointBudget count w+f.readTicks+2) (pinSetup.slots+17*(f.processors*f.literal)+1)
    count le_rfl le_rfl
  exact ⟨mt,image,fun z => by have hz := cost z; omega⟩

/-- Decompose the true public preparation trace into the deterministic public table work,
the four charged routing passes, and the true local input construction. -/
theorem preparation_charges {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m}
    (epochs groups args : Code) (z : Returns (prepareExpansion epochs groups args) pub mac s m) :
    ∃ p : Returns (beforeRoute epochs groups) pub mac s m,
      ∃ r : Returns route pub mac p.val.2.1 p.val.2.2,
        ∃ a : Returns args pub mac r.val.2.1 r.val.2.2,
          z.val.2 = a.val.2 ∧ traceCost z.val.1 = traceCost p.val.1+traceCost r.val.1+traceCost a.val.1 := by
  obtain ⟨u,mu,bs,other,ev,pre,tail⟩ := Runs.seq_iff.mp ((prepare_iff epochs groups args).mp z.property)
  obtain ⟨v,mv,rs,gs,rfl,route,input⟩ := Runs.seq_iff.mp tail
  refine ⟨⟨(bs,u,mu),pre⟩,⟨(rs,v,mv),route⟩,⟨(gs,z.val.2),input⟩,rfl,?_⟩
  rw [ev]
  simp only [traceCost,VPVNP.RAMBuckets.cost_append,Nat.add_assoc]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativePhysicalWindow.lean
section

/-! # Phase charges on the actual signed evaluator after a positive common tag -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open BorderVNP.Cube BorderVNP.Cube.Tally

variable {dim box lanes selectors symbols w k : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
variable (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)

local notation "mac" => install gen n routines
local notation "groups" => scheduleGroups dim (selectorWidth dim selectors lanes)
local notation "args" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)

/-- Construct the residual window when the authenticating profile already includes the
charged startup and pins. This permits one measured bound for the initial geometry,
published directory, group scheduler and actual routing passes together. -/
def SignedStageWindow.ofJoinedCharges (used limit core beforeTicks argumentsCalls tallyTicks readerTicks : ℕ)
    (fits : core+beforeTicks+argumentsCalls+tallyTicks+readerTicks ≤ limit)
    (routeFit : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
      ∀ z : Returns route pub mac p.val.2.1 p.val.2.2,
        used+traceCost (pins b).val.1+traceCost p.val.1+traceCost z.val.1 ≤ core+beforeTicks)
    (arguments : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
      ∀ z : Returns route pub mac p.val.2.1 p.val.2.2,
      ∀ a : Returns args pub mac z.val.2.1 z.val.2.2,
        traceCost a.val.1+privateDirectoryTicks pub a.val.2.2 ≤ argumentsCalls)
    (tally : ∀ b (p : SignedPreps id pub routines gen n s m pins b)
      (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2)
      (z : Returns (finishExpansion signedOccurrences) pub mac c.val.2.1 c.val.2.2),
        traceCost z.val.1 ≤ tallyTicks)
    (reader : ∀ b (x : SignedExpansions id pub routines gen n s m pins b)
      (z : Returns leadEntry pub mac x.val.2.1 x.val.2.2), traceCost z.val.1 ≤ readerTicks) :
    SignedStageWindow id pub routines gen n s m pins used limit where
  tallyTicks := tallyTicks
  readerTicks := readerTicks
  tally := tally
  reader := reader
  fitted := by
    intro b p
    obtain ⟨pre,z,a,output,measured⟩ := preparation_charges epochPlacement groups args p
    rw [output,measured]
    have hz := routeFit b pre z
    have ha := arguments b pre z a
    omega

/-- Construct the actual residual window from measured before-route, core, argument/call,
tally and reader allowances. Each dependent state is the output of the preceding native
code. A prepared prefix still contributes to the finite prefix domain when a later test fails. -/
def SignedStageWindow.ofCharges (used limit core beforeTicks argumentsCalls tallyTicks readerTicks : ℕ)
    (fits : core+beforeTicks+argumentsCalls+tallyTicks+readerTicks ≤ limit)
    (before : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
        traceCost p.val.1 ≤ beforeTicks)
    (coreFit : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
      ∀ z : Returns route pub mac p.val.2.1 p.val.2.2,
        used+traceCost (pins b).val.1+traceCost z.val.1 ≤ core)
    (arguments : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
      ∀ z : Returns route pub mac p.val.2.1 p.val.2.2,
      ∀ a : Returns args pub mac z.val.2.1 z.val.2.2,
        traceCost a.val.1+privateDirectoryTicks pub a.val.2.2 ≤ argumentsCalls)
    (tally : ∀ b (p : SignedPreps id pub routines gen n s m pins b)
      (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2)
      (z : Returns (finishExpansion signedOccurrences) pub mac c.val.2.1 c.val.2.2),
        traceCost z.val.1 ≤ tallyTicks)
    (reader : ∀ b (x : SignedExpansions id pub routines gen n s m pins b)
      (z : Returns leadEntry pub mac x.val.2.1 x.val.2.2), traceCost z.val.1 ≤ readerTicks) :
    SignedStageWindow id pub routines gen n s m pins used limit :=
  SignedStageWindow.ofJoinedCharges id pub routines gen n s m pins used limit core beforeTicks argumentsCalls tallyTicks readerTicks
    fits (fun b p z => by have hp := before b p; have hz := coreFit b p z; omega) arguments tally reader

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativePublishedWindow.lean
section

/-! # The real geometric profile and demand-directory clock before routing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP VPVNP.BurstRAM Crossing GeometryFrameEncoding GeometryAdvice Packing
open BorderVNP.Cube CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open private seq_assoc from OAI.Computability.BorderVNP.GeometryAdvicePrepare

variable {w u o b : ℕ}

set_option maxRecDepth 4000 in
/-- A returning reconstruction has the charged true geometry result, including the
memory frame, even when its interpreter contains dormant free-input instructions. -/
theorem geometry_return_cost (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (input : PhysicalInput pub m f a L P l base start src t x)
    (r : Returns reconstruct pub mac s m) :
    GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true ∧
      traceCost r.val.1 ≤ GeometryAdviceRate.ticks t.size u o b w ∧
      GeometryOutput.Result (a.image f.stride m (a.words*w)) r.val.2.2 l base start t x := by
  have ok : GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true := by
    by_contra failed
    exact reconstruct_invalid pub mac s m f a L P l base start src t x fit space layout input
      (Bool.eq_false_iff.mpr failed) r.property
  obtain ⟨es,z,mz,run,charge,empty,result⟩ := reconstruct_runs pub mac s m f a L P l base start src t x
    fit space layout input ok
  obtain ⟨events,_,memory⟩ := DiagonalResidueRAM.unique_returns (c := reconstruct) (by decide)
    run r.property (tail := r.val.1.flatMap TeamRAM.Event.choices) (tail' := []) (by simp [empty])
  rw [←events,←memory]
  refine ⟨ok,?_,result⟩
  simpa only [GeometryAdvice.cost,GeometryOutput.stagedTicks,GeometryOutput.packetCount,
    GeometryAdviceRate.ticks,GeometryAdviceRate.packetWords,Nat.add_assoc] using charge

private theorem before_iff (dim bits : ℕ) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es z mz} :
    Runs pub mac (beforeRoute epochPlacement (scheduleGroups dim bits)) s m es z mz ↔
      Runs pub mac (.seq reconstruct (.seq (.seq PrivatePlacement.program Directory.ISA.program)
        (scheduleGroups dim bits))) s m es z mz := by
  change Runs pub mac (.seq (.seq reconstruct PrivatePlacement.program) (.seq _ _)) s m es z mz ↔ _
  rw [←seq_assoc]
  simp only [Runs.seq_iff (a := reconstruct),seq_assoc]
  rfl

variable {D sites wires ports cells axes k digit : ℕ} {Port : Type*} [Fintype Port] {width : Port → ℕ}
variable {σ : Type*} [Fintype σ]

/-- Starting from the true profile circuit and the real network placements, every completed
before-route pass has the charged public clock. The third stage reads the directory produced
by the first two in the same memory, with the actual published seven-word rows. -/
theorem published_before_cost (dir : Directory.Layout) (N : Network D Port width) (cell : N.Site → Fin cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin wires)
    (portID : Port ↪ Fin ports) (F : Fields sites wires ports cells axes k digit σ) {bits : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F bits) (code : ∀ c, (F.cells c).val = c.val)
    (wordFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^digit)
    (original : Fin dir.entries → N.Site) (live : Fin (dir.teams*dir.sites) → Port)
    (origin base gap extent : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (g : GeometryOutput.Layout) (work start : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (placed : GeometryOutput.Placement pub g work start a.dense src t)
    (input : PhysicalInput pub m f a L P g work start src t x)
    (bounds : dir.DestinationBounds) (teams : 0 < dir.teams) (fields : 0 < dir.fields)
    (siteCount : dir.processors ≤ dir.sites) (originals : dir.entries ≤ dir.teams*dir.sites)
    (capacity : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ extent)
    (before : (pub 0).val+92 < base) (reserve : base+7*dir.candidates ≤ origin)
    (room : let v := bases origin wires cells dir.entries
      Directory.ISA.wordBound (Directory.ISA.placementBound dir v.privatePairs v.livePairs extent) < 2^w)
    (emission : ∀ gm, GeometryOutput.Result (a.image f.stride m (a.words*w)) gm g work start t x →
      Image F (siteID ∘ original) (portID ∘ live) bits origin (readings gm) ∧
      Header (pub 0).val origin wires cells dir.entries (readings gm) ∧
      Directory.ISA.frameLayout (readings pub) (readings gm) = dir ∧
      frameField (readings pub) (readings gm) 8 = base ∧
      readings gm (readings gm ((pub 0).val+92)+8) = gap ∧ readings gm ((pub 0).val+92)+8 < 2^w)
    (z dim selectorBits : ℕ) (p : ScheduleClock.Placements)
    (group : ∀ gm mid v,
      GeometryOutput.Result (a.image f.stride m (a.words*w)) gm g work start t x →
      (privateLayout (pub 0).val origin wires cells dir.entries dir.description gap).Image
        (readings gm) dir.entries (readings mid) →
      let d := bases origin wires cells dir.entries
      let result := Directory.ISA.publish mid (pub 0).val base
        (dir.directory (Directory.ISA.placement (readings mid) d.privatePairs) (Directory.ISA.placement (readings mid) d.livePairs))
      ScheduleClock.AtEntries pub mac (ScheduleClock.passes pub mac z dim selectorBits result p) v result)
    (r : Returns (beforeRoute epochPlacement (scheduleGroups dim selectorBits)) pub mac s m) :
    ∃ gm mid : Memory w, GeometryOutput.Result (a.image f.stride m (a.words*w)) gm g work start t x ∧
      (privateLayout (pub 0).val origin wires cells dir.entries dir.description gap).Image
        (readings gm) dir.entries (readings mid) ∧
      let d := bases origin wires cells dir.entries
      let result := Directory.ISA.publish mid (pub 0).val base
        (dir.directory (Directory.ISA.placement (readings mid) d.privatePairs) (Directory.ISA.placement (readings mid) d.livePairs))
      let labels := LabelIndex.layout (pub 0).val (readings result)
      traceCost r.val.1 ≤ GeometryAdviceRate.ticks t.size u o b w +
        ScheduleClock.beforeDirectory dir.teams dir.sites dir.entries +
        ScheduleClock.descriptorTicks labels (readings result) z p.header.a p.groups p.teams +
        ScheduleClock.declarationTicks (p.header.decoder p.broadcast) dim selectorBits := by
  obtain ⟨v,gm,gs,rest,events,geometry,tail⟩ := Runs.seq_iff.mp ((before_iff dim selectorBits).mp r.property)
  obtain ⟨t₀,dm,ds,ss,rfl,directory,schedule⟩ := Runs.seq_iff.mp tail
  obtain ⟨_,cg,result⟩ := geometry_return_cost pub mac s m f a L P g work start src t x fit space placed input ⟨(gs,v,gm),geometry⟩
  obtain ⟨img,hdr,shape,dest,readGap,controlRoom⟩ := emission gm result
  obtain ⟨es,fs,z₀,t₁,mid,_,pref,_,run,ct,_⟩ := img.publish_directory dir N cell aux siteID edgeID portID F
    net code wordFit original live origin base gap extent pub mac v gm hdr shape dest readGap controlRoom
    before reserve bounds teams fields siteCount originals capacity room
  obtain ⟨events',bank',mem'⟩ := directory.unique_of_deterministic (by decide) run
  subst dm
  have sched := ScheduleClock.scheduleGroups_traceCost pub mac z dim selectorBits p (group gm mid t₀ result pref) schedule
  refine ⟨gm,mid,result,pref,?_⟩
  rw [events,events']
  change traceCost gs ≤ _ at cg
  have scan : traceCost (es++fs) ≤ ScheduleClock.beforeDirectory dir.teams dir.sites dir.entries := by
    simpa only [PackedHistoryCircuit.deliveryScanTicks,ScheduleClock.beforeDirectory,Nat.add_assoc] using ct
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at cg scan sched ⊢
  omega

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeProfileDirectory.lean
section

/-! # The true demand directory starts on the decoded enriched profile's output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open PackedHistoryCircuit Packing
open OAI.Computability.BorderVNP.RoutingISA.Evaluator (before_iff)

/-- The physical original-site and demand-directory passes in a complete native
preparation begin in the exact state of the chosen adaptive history. This identifies
the live profile words and charges the original startup, pins and geometry once. -/
theorem beforeRoute_after_profile {w k : ℕ} (f : BroadcastFrame) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {initial : Memory w} {es z saved}
    (boot : Runs pub mac JointHeader.bootHeader s initial es z saved) (stable : f.Stable (readings z))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (streams : ∀ b, (pins b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (guesses : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (b : Fin k → Bool) (dim bits : ℕ) (p : Returns (beforeRoute epochPlacement (scheduleGroups dim bits))
      pub mac (pins b).val.2.1 (pins b).val.2.2) :
    ∃ directory : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac
        (profile b).val.2.1 (profile b).val.2.2,
      ∃ groups : Returns (scheduleGroups dim bits) pub mac directory.val.2.1 directory.val.2.2,
        p.val.2=groups.val.2 ∧ traceCost es+2+traceCost (pins b).val.1+traceCost p.val.1 =
          traceCost (profile b).val.1+traceCost directory.val.1+traceCost groups.val.1 := by
  obtain ⟨v,mv,gs,tail,events,g,after⟩ := Runs.seq_iff.mp ((before_iff dim bits).mp p.property)
  obtain ⟨u,mu,ds,ss,rfl,place,schedule⟩ := Runs.seq_iff.mp after
  have same := profile_at_pin_return f boot stable positive pins streams profile guesses b ⟨(gs,v,mv),g⟩
  obtain ⟨state,_,ticks⟩ := same
  rw [state]
  refine ⟨⟨(ds,u,mu),place⟩,⟨(ss,p.val.2),schedule⟩,rfl,?_⟩
  rw [events,ticks]
  simp only [traceCost,RAMBuckets.cost_append]
  change _ + (traceCost gs + (traceCost ds + traceCost ss)) = _ + traceCost gs + traceCost ds + traceCost ss
  omega

/-- Use the directory actually published on an authenticated profile return to charge
all preceding instructions and the true eleven-pass group scheduler. The descriptor and
declaration clocks refer to that publication's memory. -/
theorem profile_schedule_charge {w k : ℕ} (f : BroadcastFrame) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {initial : Memory w} {es z saved}
    (boot : Runs pub mac JointHeader.bootHeader s initial es z saved) (stable : f.Stable (readings z))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (streams : ∀ b, (pins b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (guesses : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (b : Fin k → Bool) (dim bits zLabels time entries teams sites : ℕ) (p : ScheduleClock.Placements)
    (paid : traceCost (profile b).val.1 ≤ time)
    (directory : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac (profile b).val.2.1 (profile b).val.2.2)
    (scan : traceCost directory.val.1 ≤ deliveryScanTicks entries teams sites)
    (ready : ScheduleClock.AtEntries pub mac (ScheduleClock.passes pub mac zLabels dim bits directory.val.2.2 p)
      directory.val.2.1 directory.val.2.2)
    (r : Returns (beforeRoute epochPlacement (scheduleGroups dim bits)) pub mac (pins b).val.2.1 (pins b).val.2.2) :
    let mem := readings directory.val.2.2
    let labels := Cube.LabelIndex.layout (pub 0).val mem
    traceCost es+2+traceCost (pins b).val.1+traceCost r.val.1 ≤ time+
      ScheduleClock.beforeDirectory teams sites entries+ScheduleClock.descriptorTicks labels mem zLabels p.header.a p.groups p.teams+
      ScheduleClock.declarationTicks (p.header.decoder p.broadcast) dim bits := by
  intro mem labels
  obtain ⟨actual,groups,_,joined⟩ := beforeRoute_after_profile f boot stable positive pins streams profile guesses b dim bits r
  have same : actual = directory := by
    obtain ⟨events,bank,memory⟩ := actual.property.unique_of_deterministic (by decide) directory.property
    exact Subtype.ext (Prod.ext events (Prod.ext bank memory))
  subst actual
  have cost := ScheduleClock.scheduleGroups_traceCost pub mac zLabels dim bits p ready groups.property
  change traceCost groups.val.1 ≤ ScheduleClock.descriptorTicks labels mem zLabels p.header.a p.groups p.teams +
    ScheduleClock.declarationTicks (p.header.decoder p.broadcast) dim bits at cost
  have scanned : traceCost directory.val.1 ≤ ScheduleClock.beforeDirectory teams sites entries := by
    simpa only [deliveryScanTicks,ScheduleClock.beforeDirectory,Nat.add_assoc] using scan
  omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeCalibratedWindow.lean
section

/-! # Residual clock from the calibrated §11 evaluator allowance -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator
open BorderVNP.Cube BorderVNP.Cube.Tally ScheduleClock

variable {dim box lanes selectors symbols w k : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
variable (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)

/-- Use the physical complete allowance, with independent pre- and post-call cube charges.
The remaining arguments are the measured return bounds of the five native phases, at their
actual chronological boundaries. The resulting window feeds the signed product at the
processor's true residual clock. -/
def SignedStageWindow.ofPhaseAllowance
    (used limit core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H
      publicWords powers exterior rectangle reader : ℕ)
    (bound : completeAllowance core geometry fixed R V entries cells bundles desc decl cables cubeUnits
      (2*F) H w publicWords powers exterior (rectangle+reader) ≤ limit) :=
  let c := phaseCharges core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H w
    publicWords powers exterior rectangle reader
  SignedStageWindow.ofCharges id pub routines gen n s m pins used limit c.core c.before c.argumentsCalls c.finish c.reader
    ((sum_le_completeAllowance core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H w
      publicWords powers exterior rectangle reader).trans bound)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedFinishWindow.lean
section

/-! # The selected public finish window on each returning private-call suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports DiagonalTallyAllocation
open BorderVNP.Cube

/-- The measured cube-ID writer, actual report descriptor list, and physically
owned vertices bound every returning finish at the already allocated phase
window, including a finish which will feed a zero residue entry. -/
theorem FinishInput.returned_phase {teams dim width w : ℕ} {t : Fin teams} {rows : Fin teams → Fin dim → ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {state : Bank w} {mem : Memory w}
    {xs : List (List Bool)} (receipt : FinishInput t rows width pub mac state mem xs)
    {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    {n b h K s packetWidth vertices units pubWords powers : ℕ}
    (cubeRecords : Fin vertices → Operand)
    (actual : receipt.operands=cellOperands cs q++List.ofFn cubeRecords)
    (widthOne : ∀ v, (cubeRecords v).digits.length=1)
    (writer : traceCost receipt.earlier ≤ selectedOperandsTicks vertices packetWidth)
    (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords)
    (use : teamWeighted cs ≤ powers) (wordFit : width ≤ w)
    (nonempty : 1 ≤ units) (visited : vertices ≤ TeamRowClock.physicalCoefficient n b h K s * units)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    traceCost z.val.1 ≤ cubeCoefficient n b h K s packetWidth*units +
      64*(pubWords+powers+TeamRowClock.physicalCoefficient n b h K s*units)+
      512*(teams+1)*(dim+1)*(w+1) := by
  let a := receipt.post.arenaFor receipt.operands.length receipt.raw dim teams t.val width
  have clock := (receipt.returned z).1
  have cost := alignedWork_le a cs q vertices cubeRecords widthOne pubWords powers w countFields use
    (by change receipt.operands.length=_; rw [actual]) wordFit
  change alignTallies.slots+allocateTallies.slots+a.work w (cellOperands cs q++List.ofFn cubeRecords) ≤
    64*(pubWords+powers+vertices)+512*(teams+1)*(dim+1)*(w+1) at cost
  rw [←actual] at cost
  change traceCost receipt.earlier ≤ packetIDTicks vertices packetWidth at writer
  exact clock.trans ((Nat.add_le_add writer cost).trans (finish_window nonempty visited))

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalUniformPostReceipt.lean
section

/-! # Uniform phase windows of actual local post-call receipts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports DiagonalResidueRAM
open TeamContraction.ProcessorSlots RoutingISA.SignedTaskArena

variable {teams dim subt w : ℕ} {team : Fin teams} {rows : Fin teams → Fin dim → ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {pre : Bank w} {mem : Memory w} {claim : List (List Bool)}
    (h : FinishInput team rows subt pub mac pre mem claim)

/-- All returning nonlead teams read their original team guard from the actual
post-call directory. Only the six-instruction branch is traversed by the reader. -/
theorem FinishInput.nonleadTicks (l : SignedTaskArena.Layout) (A : StartupArena)
    (arena : h.post=l.after) (protect : ∀ k<l.after.start, k≠(pub 0).val+35 → h.selected k=mem k)
    (frame : (pub 0).val=A.frame) (placement : A.next≤l.cube.header.header)
    (teamWord : (mem (pub 0).val).val = team.val) (off : team.val≠0)
    (z : Returns (finishExpansion signedOccurrences) pub mac pre mem)
    (v : Returns leadEntry pub mac z.val.2.1 z.val.2.2) : traceCost v.val.1≤7 := by
  have alloc := h.allocation
  have cap := h.capacity
  rw [arena] at alloc cap
  have initial : ReaderKept A 0 0 mem mem mem := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have kept := ReaderKept.after_finish A 0 0 l h.raw dim teams team.val subt pub mac pre h.bank mem mem mem
    h.selected h.earlier h.operands claim h.prepare protect alloc z.property frame (by simp) (Nat.zero_le _) placement cap initial
  have saved := kept.control 0 (by decide)
  rw [Nat.add_zero,←frame] at saved
  have other : z.val.2.2 (pub 0).val ≠ 0 := fun eqn => off (teamWord.symm.trans ((congrArg Fin.val saved).symm.trans (congrArg Fin.val eqn)))
  exact (lead_other_ticks other v.property).1 |>.le.trans (by decide)

/-- Convert the separately measured finish costs on an actual team to the
uniform physical phase. The complete rectangle shares the batch allowance
with the actual selected reader. -/
theorem uniform_finish_of_packet {batch R X P L fixed K F H units words powers rectangle cost : ℕ}
    (source : cost ≤ F*units+64*(words+powers+H*units)+rectangle)
    (global : words≤P) (localSize : powers≤L) (cube : units≤2*L) (bank : rectangle≤batch) :
    cost ≤ (uniformWindows batch R X P L K fixed F H).finish := by
  have paidF := Nat.mul_le_mul_left F cube
  have paidH := Nat.mul_le_mul_left H cube
  change cost ≤ 65*P+(64+2*F+128*H)*L+batch
  calc
    cost ≤ F*(2*L)+64*(P+L+H*(2*L))+batch :=
      source.trans (by gcongr)
    _ ≤ _ := by ring_nf; omega

end TeamContraction.JointHeader.PositiveFields

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction.JointHeader.PositiveFields
variable {w : ℕ}

/-- Local tagged rows and the true post-call accumulator at the end of a
returning team's fragment and typed private writer. The measured bound
uses this team's actual report cells, power slots and owned vertices. -/
structure PhysicalPost {teams d width : ℕ} (team : Fin teams) (l : SignedTaskArena.Layout)
    (P L F H : ℕ) (pub : Arg → Word w) (rt : TeamOpcode.Macros w 8)
    (pre : Bank w) (m : Memory w) (z : Returns (finishExpansion signedOccurrences) pub rt pre m) where
  /-- Bit fields of the shared subtotal claim presented to the tally suffix. -/
  claims : List (List Bool)
  /-- Natural subtotal in each team and coordinate, with the local row certified by `receipt`. -/
  rows : Fin teams → Fin d → ℕ
  /-- Inputs and execution witnessing the local operand counts and allocation for the tally suffix. -/
  receipt : FinishInput team rows width pub rt pre m claims
  location : receipt.post=l.after
  retained : ∀ k<l.after.start,k≠(pub 0).val+35 → receipt.selected k=m k
  /-- Allowance for the public gadget report fields in the finish cost. -/
  words : ℕ
  /-- Allowance for the weighted power slots in the team’s cell reports. -/
  powers : ℕ
  /-- Allowance for the cube work and the team’s owned vertex visits in the finish cost. -/
  units : ℕ
  occupied : words ≤ P
  slots : powers ≤ L
  localUnits : units ≤ 2*L
  measured : traceCost z.val.1 ≤ F*units+64*(words+powers+H*units)+512*(teams+1)*(d+1)*(w+1)

/-- Read the same local receipt at its canonical original team and coordinate
cardinalities. This changes indices only after proving both size identities. -/
def PhysicalPost.reindex {T T' d d' width P L F H : ℕ} {i : Fin T} {u : Fin T'}
    {l : SignedTaskArena.Layout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {pre : Bank w} {m : Memory w} {z : Returns (finishExpansion signedOccurrences) pub mac pre m}
    (data : PhysicalPost (d:=d) (width:=width) i l P L F H pub mac pre m z)
    (count : T=T') (dimension : d=d') (slot : i.val=u.val) :
    PhysicalPost (d:=d') (width:=width) u l P L F H pub mac pre m z := by
  subst T'
  subst d'
  obtain rfl : i=u := Fin.ext slot
  exact data

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPhysicalClaimFinish.lean
section

/-! # The genuine local finish receipt on an arbitrary returning team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyRAM
open DiagonalTallyMaterialize DiagonalResidueRAM

/-- Build the signed native finish receipt without a passing path on any
other team. The rows here are the actual words in the proposed header.
The native guards force this team's raw operands to have valid coordinates
and unwrapped local sums. Its own row comparison then proves that its
decoded header words are exactly those local sums. -/
theorem localFinishOfReturn {w dim teams width raw : ℕ} (team : Fin teams) (post : AfterTasks)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (state start : Bank w) (mem selected : Memory w)
    (events : List (TeamRAM.Event w)) (os : List Operand) (xs : List (List Bool))
    (prepare : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem events start selected)
    (seed : SelectedSeed post pub mem raw dim teams team.val width)
    (keep : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+(teams*dim)*width ≤ post.start)
    (room : post.localBase+dim+teams*dim+dim+dim+1+dim*w<2^w)
    (teamsFit : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (operands : supplied selected post.fresh post.descriptors os)
    (count : (selected ((pub 0).val+35)).val=os.length) (capacity : os.length ≤ post.bound.operands)
    (apart : ∀ k, operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34)
    (data : DiagonalTallyBits.WordsAt mem raw xs) (length : xs.length=teams*dim) (sizes : ∀ b∈xs,b.length=width)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    let a := post.arenaFor os.length raw dim teams team.val width
    let rows := fun (i : Fin teams) (c : Fin dim) => (claimWord (w := w) a.frame xs i.val c.val).val
    ∃ h : FinishInput team rows width pub mac state mem xs,
      h.post=post ∧ h.raw=raw ∧ h.operands=os ∧ h.earlier=events ∧ h.selected=selected := by
  intro a rows
  obtain ⟨u,mu,_,_,_,first,aligned⟩ := Runs.seq_iff.mp (signedFinish_split.mp z.property)
  obtain ⟨_,us,mus⟩ := first.unique_of_deterministic (by decide) prepare
  subst u
  subst mu
  have read (i : ℕ) (hi : i ≤ 101) (hne : i≠35) :
      selected ((pub 0).val+i)=mem ((pub 0).val+i) := keep _ (by omega) (by omega)
  have before : post.start ≤ post.fresh := by rw [post.footprint]; omega
  have low : post.fresh ≤ post.localBase := Nat.le_add_right ..
  have fit : a.Fits w (pub 0).val :=
    post.arena_fits capacity (by omega) (by omega) room team.isLt teamsFit widthFit wpos
  have initial : a.alignedSeed pub selected post.descriptors := by
    refine post.aligned_seed pub selected raw dim teams team.val width os.length capacity ?_ ?_ count ?_ ?_ ?_ ?_ ?_ ?_
    · rw [read 33 (by decide) (by decide)]; exact seed.dimensions.1
    · rw [read 34 (by decide) (by decide)]; exact seed.dimensions.2
    · rw [read 36 (by decide) (by decide)]; exact seed.common.1
    · rw [read 38 (by decide) (by decide)]; exact seed.common.2.1
    · rw [read 39 (by decide) (by decide)]; exact seed.common.2.2.1
    · rw [read 40 (by decide) (by decide)]; exact seed.common.2.2.2
    · rw [read 44 (by decide) (by decide)]; exact seed.words.1
    · rw [read 101 (by decide) (by decide)]; exact seed.words.2
  obtain ⟨coords,sums⟩ := a.guards_of_aligned pub mac start selected os post.descriptors initial fit
    (by omega) (supplied_mono _ (post.arena_lower capacity raw dim teams team.val width) _ _ operands) apart rfl aligned
  have input := seed.alignedInput post pub mem selected raw dim teams team.val width os xs keep frame rawLo rawHi room
    team.isLt teamsFit widthFit wpos operands count capacity apart coords sums data length sizes
  have matching := alignedAllocateAndEvaluate_sound a pub mac start selected os xs post.descriptors input aligned
  have total (c : Fin dim) : a.localRow os c.val=rows team c := by
    exact (word_val w _ (sums c.val c.isLt)).symm.trans (congrArg Fin.val (matching c.val c.isLt))
  exact ⟨⟨post,raw,os,events,start,selected,prepare,input,total,capacity⟩,rfl,rfl,rfl,rfl,rfl⟩

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveHeaderProfile.lean
section

/-! # Recovery of the source profile from a genuine positive geometry return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP BurstRAM RoutingISA VerifierNetwork PackedHistoryCircuit TeamContraction ProcessorSlots
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

variable {σ S V I : Type*} [Fintype σ] [Fintype S] [Fintype V]
variable {reserve active axes groups cap teams dim tally w o b d : ℕ} {L : Pins.Layout}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- Every actual successful geometry reconstruction on the parsed physical packet
determines a unique original history for its checked profile encoding. The output
bank, choice tape and signed contribution belong to the same native return. -/
theorem profile_of_return (p : Fields) (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fits : active ≤ reserve) (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (encode : I ≃ {v : Fin reserve → Bool // validProfile order fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) v})
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (post : ProfileOperands P f A rp pub p.bits mem) (D : Packing.Directory.Layout) (head free team : ℕ)
    (boot : Stripe) (bootBits : List Bool) (strings : Fin D.entries → Fin D.description → Bool)
    (fresh off ell : ℕ) (old : Fin 81 → Word w) (froom : f.Fits w (pub 0).val) :
    let t := geometryTable history order fits emit x
    let st := Allocation.stripe fresh reserve t.size o b off ell
    let packed := Allocation.packed fresh reserve t.size o b w
    let bits := serialized (packet (w:=w) fresh packed t (profileSources f))
    let fs := Allocation.fields old fresh reserve t.size o b off ell
    JointImage D head free boot st bootBits bits strings team P → rp.extension = fs →
    (pub 0).val+112 ≤ f.dst → f.dst+1+reserve ≤ fresh → b ≤ w → 0 < ell →
    off+ell ≤ f.literal → GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell →
    Allocation.stop fresh reserve t.size o b w < 2^w → ∀ {es after result},
      Runs pub mac reconstruct bank mem es after result →
      (∃! q : I, (encode q).val = p.profile) ∧
        GeometryReturn pub mac bank mem fresh (Allocation.dest fresh reserve t.size o b)
          (GeometryAdviceRate.ticks t.size reserve o b w) (emittedWords history order fits emit x p.profile) es after result := by
  intro t st packed bits fs image extension past before width positive literal budget room es after result run
  have copied : ProfileOperands P f A rp pub (Cube.RouteRecords.emittedHeader p.profile p.cube tally p.rawCounts 0) mem :=
    p.bits_eq_emitted ▸ post
  obtain ⟨check,complete⟩ := checked_geometry_runs history order fits emit x P f A rp pub mac bank mem p.profile
    (Cube.DeclarationBits.spelling p.cube) tally 0 p.rawCounts copied D head free team boot bootBits strings
    fresh off ell old froom image extension past before width positive literal budget room
  have valid := check.mp ⟨es,_,run.execute⟩
  let q := encode.symm ⟨p.profile,valid⟩
  have correct : (encode q).val = p.profile := congrArg Subtype.val (encode.apply_symm_apply _)
  obtain ⟨trace,z,mz,success⟩ := complete valid
  have same := (success.unique _ es).mp run.execute
  obtain rfl := same.1
  obtain ⟨_,rfl,rfl⟩ := run.eq_of_shared_events success.run (tail:=[]) (tail':=[]) rfl
  exact ⟨⟨q,correct,fun z hz => encode.injective (Subtype.ext (hz.trans correct.symm))⟩,success⟩

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveHeaderInstalled.lean
section

/-! # Positive header fields in every actual residual native evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins RoutingISA.Evaluator Routing JointHeader
open scoped BigOperators Classical

variable {R r d link n w reserve axes groups cap dim tally : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally

/-- A nonzero native positive product has exactly one raw field tuple. Each team's
charged residual evaluator has these actual profile, cube and tally fields in RAM.
The allocation ends at the last subtotal bit. -/
theorem positive_product_parsed (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link)
    (fixed : Block (R+1)) (hw : 0 < w) (width : ∀ u, (args u).header = L.header)
    (exactWidth : L.header = PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let val := positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext
    (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, packetUnitBudget (args u).advice.count w (G.transferFrame u (args u).header (args u).dst)
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ S.limit.val) →
    (∏ u, val u) ≠ 0 → ∃! p : Fields,
      (∀ block : Block (R+1), JointHeader.observed L ext block = p.bits) ∧
      ∀ u, let a := args u
        ∃ used bank mem, used ≤ jointBudget a.advice.count w+(G.transferFrame u a.header a.dst).readTicks+2 ∧
          (G.processorFields u pin ext a.ibase a.hbase a.starbase).ContainsInput mem ∧
          Frame (G.pinLayout u a.ibase a.hbase a.starbase) (readings (S.publicWords u)) (readings mem) ∧
          FlatAt mem a.dst p.bits ∧ PackedHistoryCircuit.profileRAM mem a.dst = p.profile ∧
          FlatAt mem (a.dst+1+reserve) (Cube.DeclarationBits.spelling p.cube) ∧
          DiagonalTallyBits.WordsAt mem (a.dst+1+reserve+Cube.DeclarationBits.length axes groups cap) p.tallyWords ∧
          val u = boundedValue eval (S.publicWords u) mac bank mem (S.limit.val-used) S.burst.val (n^25) := by
  intro P G val fitted time nonzero
  obtain ⟨common,tag,residual⟩ := positive_product_header physical eval mac S pack fit args pin ext L fixed hw width he
    fitted time nonzero
  let raw := JointHeader.observed L ext fixed
  obtain ⟨p,parse,unique⟩ := PositiveFields.unique_parse raw ((JointHeader.observed_length ..).trans exactWidth) tag
  refine ⟨p,⟨?_,?_⟩,?_⟩
  · intro block
    exact (congrArg List.ofFn ((common block).trans (JointHeader.observed_bits ..))).trans parse.symm
  · intro u a
    obtain ⟨used,bank,mem,cost,input,frame,copy,value⟩ := residual u
    have whole : FlatAt mem a.dst p.bits := parse.symm ▸ copy
    obtain ⟨profile,cube,tallies⟩ := p.copied hw whole
    exact ⟨used,bank,mem,cost,input,frame,whole,profile,cube,tallies,value⟩
  · intro q h
    exact unique q (h.1 fixed).symm

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSparseArgumentControls.lean
section

/-! # The sparse external-argument directory in the geometry output

The 28 existing control words are followed by nine physical controls for grouping
the live external fragments and preparing the compact cell arguments. The remaining
packet words begin at offset 37. All constant controls share the same two Boolean wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport

variable {S Z : Type*} [Fintype S] [Fintype Z]
variable {s m n C d k w W J A o : ℕ}

/-- Read the original controls and the nine sparse-argument words from the same
successful native geometry return. No fresh runtime initialization of the extensions
is required. -/
theorem sparse_argument_controls (F : CellAddressCircuit.Fields s m n C d k w (S ⊕ Bool)) (hk : k ≤ w)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : Frame (S ⊕ Bool) (Outputs o w))
    (source : Frame Z S) (controls : Fin 28 → Fin (2^w)) (extra : Fin 9 → Fin (2^w)) (input : Z → Bool)
    (origin : ℕ) (mem : Memory W) (width : w ≤ W) :
    let emit := controlEmitter F hk old ports (withControls extra rest) source controls
    (∀ i, readings mem (origin+i.val) = value (fun j => emit.eval input (i,j))) →
      (∀ i : Fin 28, readings mem (controlsBase origin m C J A+i.val) = (controls i).val) ∧
      (∀ i : Fin 9, readings mem (controlsBase origin m C J A+28+i.val) = (extra i).val) ∧
      ∀ i : Fin o, readings mem (controlsBase origin m C J A+37+i.val) =
        value (fun j => rest.eval ((withSewnFields source).eval input) (.inl (i,j))) := by
  intro emit out
  obtain ⟨_,raw,base⟩ := profile_controls F hk old ports (withControls extra rest) source controls input origin mem width out
  refine ⟨base,?_,?_⟩
  · intro i
    have part := raw (Fin.natAdd (C+(J+C)) (Fin.natAdd 28 (i.castAdd o)))
    simp only [withPrivateViews,GeometryOutput.prepend_rest,withControls_rest,withControls_first,
      Fin.val_natAdd,Fin.val_castAdd,control_value] at part
    have addr : controlsBase origin m C J A+28+i.val =
        origin+m*3+count m C J A+(C+(J+C)+(28+i.val)) := by dsimp [controlsBase,bases,count]; omega
    rw [addr]
    exact (congrArg Fin.val part).trans (word_val _ _ ((extra i).isLt.trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) width)))
  · intro i
    have part := raw (Fin.natAdd (C+(J+C)) (Fin.natAdd 28 (Fin.natAdd 9 i)))
    simp only [withPrivateViews,GeometryOutput.prepend_rest,withControls_rest,Fin.val_natAdd] at part
    have addr : controlsBase origin m C J A+37+i.val =
        origin+m*3+count m C J A+(C+(J+C)+(28+(9+i.val))) := by dsimp [controlsBase,bases,count]; omega
    rw [addr]
    exact (congrArg Fin.val part).trans (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) width)))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

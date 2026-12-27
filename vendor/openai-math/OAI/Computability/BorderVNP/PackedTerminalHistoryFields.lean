-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.CellPacketGeometryArrays
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.PackedCompleteBoundary
import OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve
import OAI.Computability.BorderVNP.PackedSelectedRecordRanges
import OAI.Computability.BorderVNP.PackedCompleteInnerHistory
import OAI.Computability.BorderVNP.PackedFieldBoundSites
import OAI.Computability.BorderVNP.PackedBottomSelectedReports
import OAI.Computability.BorderVNP.PackedInheritedWorkJointImage
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
import OAI.Computability.BorderVNP.PackedCompleteStageCharges
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.PackedInheritedWorkPortPath

-- OAI/Computability/BorderVNP/DiagonalFrozenPacketInputs.lean
section

/-! # Inputs of the signed packet at its selected physical degree and team count -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Cover.AddressCircuit Epoch Packing DeckGrid PackedHistoryCircuit
open Packing.Inherited FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet Shortening.PublicCapacity
open ExternalSew ExternalSew.RowTrace TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- The width and volume facts used by the literal signed packet for its own
starting format and original descriptor directory. The parameters permit a
proof transport when the selected level or volume is rewritten. -/
def SignedPacketInputBounds (S : SiteSchedule e) (start T cells live short native H E A hooks : ℕ)
    (seed : Format) (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ) : Prop :=
  let shape := boundaryShape S start T
  let rows := routingRows shape cells dir.entries live
  let cap := ProgramSchemas.signedTagCapacity (e:=e)
  let history := ProgramSchemas.epoch S start short seed T
  let source := history.schema.append (Sewn.schema (2*shape.edges+6*live) short)
  let lastTape := FinalTies.tieSchema (shape.edges+4*live) live native
  ∀ positive : 0<shape.sites,
    let boxes := scheduledBoxes dir count number positive
    let report := FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let priv := FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let volume := sourceVolume source lastTape boxes report
    volume ≤ A*rows*H^(max 2 (E+2)) ∧
    (256*volume+2*rows+1 < 2^native ∧ keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native ∧
      Nat.clog 2 rows ≤ native ∧ short ≤ native ∧ cells+1 < 2^short ∧ shape.sites ≤ 2^short) ∧
    (∀ j, source.width j ≤ native) ∧ (∀ j, lastTape.width j ≤ native) ∧
    ∃ sh : ∀ j, (source.tags j).length ≤ cap, ∃ th : ∀ j, (lastTape.tags j).length ≤ cap,
    let tpl := template source lastTape boxes sh th priv report
    let len := (roster shape.sites source lastTape).length
    shape.sites < 2^native ∧ cells < 2^native ∧ len < 2^native ∧
    tpl.publicDepth ≤ native ∧ tpl.chunkDepth ≤ native ∧ tpl.recordDepth ≤ native ∧
    Nat.clog 2 (len+(cells+1)) ≤ native ∧ Nat.clog 2 ((shape.sites+1)+len) ≤ native

/-- One constant chosen before the processor exponents applies to all input
wiring choices and original pointer directories. The proof uses the scheduled
number of teams, the actual source format with zero additional holes and the
true RAM word; there is no premise bounding the emitted source volume. -/
theorem EpochScales.exists_frozen_packet_bounds {a extra : ℕ} (scales : EpochScales S a extra) (g E : ℕ) :
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule scales (E+1) deg Q a₀ b₀ j),
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (dir : Directory.Layout) (number : e.Entry → ℕ),
        let physical := {dir with sites := tiles, entries := (fan S)^T*tiles}
        SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  obtain ⟨A,range⟩ := ProgramSchemas.eventually_signed_directory_bounds S scales 0 g E
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b
  filter_upwards [range,eventually_ge_atTop 1] with n inputs hn
  intro r d tiles T cells copies R teams time pins link inner Edge G order position dir number physical
  let start := CoverScale.initialDepth (Cube D) r n
  have level : d+1=start := by
    change start-1+1=start
    exact Nat.sub_add_cancel (Nat.succ_pos _)
  have card : tiles = CoverScale.sites (Cube D) start := (seedPortCount (D:=D) d).trans (congrArg _ level)
  have team : R+1 = TeamScales.teams scales.α scales.τ (fan S) n := (b.sizes hn).1
  have size : b.physical.word n = (logWidth r n)^(E+2) := rfl
  let orig := (groupedGridRows G axes d order position copies).edge
  let group := (Equiv.refl (Fin tiles)).toEmbedding
  have source := inputs r (stretch_one ..) order position orig group copies 0 (Nat.zero_le _) physical
    (show physical.sites=CoverScale.sites (Cube D) start from card) rfl number
  change SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
    ((R+1)*tiles) _ _ _ _ _ _ _ _ _ _
  rw [level,team,card,size]
  exact source

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSignedHeaderDepth.lean
section

/-! # Actual marked-sort dimensions of the resident original bundle banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Inherited.FrozenTape CellPacketGeometry.History CellSparse.Packet

/-- The six words of each original bundle are sorted between the initial
and final marker of each cell. Both RAM banks use this common power-of-two
rectangle. -/
def markedDepth (cells originals : ℕ) : ℕ := Nat.clog 2 (cells+6*originals+cells)

/-- The signed scalar volume already pays for every original descriptor and
every cell marker. Thus the real sort depth fits a native index, and both
padded banks together use at most 32 routing rows of words per row. -/
theorem signed_header_depth {Row B U V : Type} {sites cells J g digits native rows : ℕ}
    (S : Schema Row B) (T : Schema U V) (boxes : Fin sites → List (Source.Box (Fin J)))
    (one : 1 ≤ rows) (cs : cells ≤ rows) (js : J ≤ rows)
    (room : 256*sourceVolume S T boxes (FinalReports.Spare.reports (C:=cells) (g:=g)
      (digits:=digits) (E:=Fin J)) < 2^native) :
    let b := markedDepth cells J
    cells+6*J+cells ≤ 2^b ∧ b ≤ native ∧ 2^b ≤ 16*rows ∧ 2^b+2^b ≤ 32*rows := by
  intro b
  let len := cells+6*J+cells
  let volume := sourceVolume S T boxes (FinalReports.Spare.reports (C:=cells) (g:=g)
    (digits:=digits) (E:=Fin J))
  have counts : len ≤ 8*volume := by
    dsimp only [len,volume]; rw [FinalReports.Spare.sourceVolume_eq]
    simp only [Fintype.card_fin]
    omega
  have padded : 2^b ≤ 16*rows := by
    by_cases empty : len=0
    · change 2^Nat.clog 2 len ≤ _
      simp [empty]; omega
    · exact (TeamSorting.padding_lt_twice (Nat.pos_of_ne_zero empty)).le.trans (by dsimp only [len]; omega)
  have fits : len ≤ 2^native := counts.trans (by change 256*volume < 2^native at room; omega)
  exact ⟨Nat.le_pow_clog (by decide : 1<2) len,Nat.clog_le_of_le_pow fits,padded,by omega⟩

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryOpaqueTerminal.lean
section

/-! # Reading original description addresses from the shared terminal table

The retained raw site-owner pins identify the receiving cell. The marker pins in
the shared terminal address view supply the actual cell sizes. Neither field
requires a RAM read of the completed private placement.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing Packing.Inherited CellAddressCircuit CellAddresses CellSparse.Packet
open ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {J a m n C d k w : ℕ} {σ Orig : Type} [Fintype σ] (F : Fields a m n C d k w σ)

private def wire (entry : Fin J → Fin a) : Input J C k w → σ ⊕ TerminalTable.Outputs a m n C k w
  | .inl (i,j) => .inl (F.owner (entry i) j)
  | .inr (c,b,j) => .inr (.inl (.inr (.inr (if b then 2 else 1,c)),j))

/-- Pointer producer on the joint input and terminal geometry pins. A caller can
attach it to a shared terminal frame while retaining that frame's other outputs. -/
noncomputable def fromBank (entry : Fin J → Fin a) (arena stride gap desc : ℕ) :
    Frame (σ ⊕ TerminalTable.Outputs a m n C k w) (Fin J × Fin w) :=
  (frame F.cells (fun c => arena+stride*c.val+gap) desc).subst (Frame.initial (wire F entry))

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m)
variable (portID : P ↪ Fin n) {x : σ → Bool} (physical : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include physical fit in
/-- Each genuine original key returns its absolute supplied-bank address at the
real retained terminal host, in the native private-placement row order. -/
theorem fromBank_live (boxes : Fin a → List (Source.Box Orig)) (entry : Fin J → Fin a) (host : Fin J → N.Site)
    (sites : ∀ i, entry i=siteID (host i)) (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val)
    (arena stride gap desc : ℕ) (hd : desc < 2^w)
    (room : ∀ c : Fin C, (∑ i : Fin J, if cell (host i)=c then desc else 0) < 2^w)
    (i : Fin J)
    (limit : arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val < 2^w) :
    value (fun j => (fromBank F entry arena stride gap desc).eval ((TerminalTable.bank F boxes).withInput.eval x) (i,j)) =
      arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
        PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val := by
  let y := (Frame.initial (wire F entry)).eval ((TerminalTable.bank F boxes).withInput.eval x)
  have actual (j : Fin J) : value (fun b => y (.inl (j,b))) = (F.cells (cell (host j))).val := by
    simpa only [y,Frame.initial_eval,wire,Frame.withInput_eval_inl,sites,Function.comp_def] using physical.owner (host j)
  have width (c : Fin C) : extent y c = suppliedSize N cell c := by
    have supply := (SuppliedOffsets.size_value F x c).symm.trans
      (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F physical fit c)
    simpa only [extent,y,Frame.initial_eval,wire,Bool.true_eq,ite_true,Bool.false_eq_true,ite_false,
      Frame.withInput_eval_inr,TerminalTable.bank,parallelFrame_eval_inl] using supply
  let base := fun c : Fin C => arena+stride*c.val+gap
  have within : base (cell (host i))+extent y (cell (host i))+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val < 2^w := by rw [width]; dsimp [base]; omega
  have out := value_at F.cells base desc y (cell ∘ host) old owners actual hd room i within
  simp only [Function.comp_apply,base,width] at out
  rw [show arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap =
    arena+stride*(cell (host i)).val+gap+suppliedSize N cell (cell (host i)) by omega]
  simpa only [fromBank,Frame.subst_eval,y] using out

/-- Attaching the terminal pin selection costs no gates beyond the pointer frame. -/
theorem fromBank_cubic (entry : Fin J → Fin a) (arena stride gap desc R W : ℕ) (rows : C+J+1 ≤ R)
    (widths : k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (fromBank F entry arena stride gap desc).size ≤ 2500*R*(W+1)^3 := by
  simpa only [fromBank,Frame.subst_size,Frame.initial_size,zero_add] using
    frame_cubic (J:=J) (w:=w) F.cells (fun c => arena+stride*c.val+gap) desc R W rows widths

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySignedFields.lean
section

/-! # Physical private sizes, signed count addresses, and original one-copy source pointers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]
variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
variable (arena stride gap desc g digits : ℕ)

private noncomputable def view : Frame (σ ⊕ TerminalTable.Outputs a m n C k w) (CellAddressViews.View a m n C × Fin w) :=
  Frame.initial (Sum.inr ∘ Sum.inl)

/-- Both real report fields and source addresses read a single terminal
address bank. The finite-field variant can transpose the two report indices. -/
noncomputable def frame : Frame σ (Spare.Field C g digits (Fin entries) × Fin w) :=
  (Spare.fields view (OpaqueSlots.fromBank F entry arena stride gap desc)).subst (TerminalTable.bank F boxes).withInput

/-- The pointer column alone, useful for comparison with the actual returned
original site metadata. -/
noncomputable def pointers : Frame σ (Fin entries × Fin w) :=
  (OpaqueSlots.fromBank F entry arena stride gap desc).subst (TerminalTable.bank F boxes).withInput

/-- Sharing the terminal view preserves the real report generator and all
received-base pointer values, bit for bit. -/
theorem frame_eval (x : σ → Bool) :
    (frame F boxes entry arena stride gap desc g digits).eval x =
      (Spare.fields (g := g) (digits := digits) (CellAddressViews.frame F)
        (pointers F boxes entry arena stride gap desc)).eval x := by
  have views : (view (σ := σ) (k := k)).eval ((TerminalTable.bank F boxes).withInput.eval x) =
      (CellAddressViews.frame F).eval x := by
    funext p; simp [view,TerminalTable.bank]
  funext p
  rcases p with ⟨(_|f)|j,b⟩
  · simp [frame,Spare.fields_eval]
  · simp only [frame,Frame.subst_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_some,FinalReports.frame,Frame.step_eval,views]
  · simp [frame,Spare.fields_eval,pointers]

/-- Sparse public gate cost, charging the terminal address bank once. -/
theorem frame_size :
    (frame F boxes entry arena stride gap desc g digits).size ≤ (TerminalTable.bank F boxes).size +
      (C+C*g*digits)*w*(100*(w+1)) + (OpaqueSlots.fromBank F entry arena stride gap desc).size+2 := by
  have h := Spare.fields_size (g := g) (digits := digits) (view (σ := σ) (k := k)) (OpaqueSlots.fromBank F entry arena stride gap desc)
  simp only [view,Frame.initial_size,zero_add] at h
  simp only [frame,Frame.subst_size,Frame.withInput_size,view]
  omega

theorem frame_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C≤R)
    (originals : C+entries+1≤R) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (frame F boxes entry arena stride gap desc g digits).size ≤
      8000*R*(W+1)^3+(C+C*g*digits)*w*(100*(w+1))+2 := by
  have core := frame_size F boxes entry arena stride gap desc g digits
  have one := TerminalTable.bank_cubic F boxes R W rows widths
  have two := OpaqueSlots.fromBank_cubic F entry arena stride gap desc R W originals widths.2
  simp only [Nat.mul_assoc] at one two core ⊢
  omega

/-- The actual original site pointer stored at the packet's public operand pin. -/
theorem pointer_bits (x : σ → Bool) (i : Fin entries) (b : Fin w) :
    (frame F boxes entry arena stride gap desc g digits).eval x (.inr i,b) =
      (OpaqueSlots.fromBank F entry arena stride gap desc).eval ((TerminalTable.bank F boxes).withInput.eval x) (i,b) := by
  simp [frame,Spare.fields_eval]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (state : N.Site → Site) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
variable (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

include physical sizeFit in
/-- The public descriptor's payload pointer is the true supplied-bank address
of its retained original, including the address-only gap and earlier originals. -/
theorem pointer_read (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val) (hd : desc<2^w)
    (room : ∀ c : Fin C, (∑ i : Fin entries, if cell (host i)=c then desc else 0)<2^w)
    (i : Fin entries)
    (limit : arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      RoutingISA.PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val<2^w) :
    value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (.inr i,b)) =
      arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
        RoutingISA.PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val := by
  simp only [pointer_bits]
  exact OpaqueSlots.fromBank_live F N cell (fun v => (state v).size) sid edges ports physical sizeFit boxes
    entry host hosts old owners arena stride gap desc hd room i limit

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryRoutingFrame.lean
section

/-! # Routing and delivery operands after the native signed pack-history prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamContraction.ProcessorSlots GeometryAdvice
open Packing RoutingOutputs DiagonalResidueRAM
open private PinClear.read from OAI.Computability.BorderVNP.DiagonalPacketTallyBounds

variable {w d : ℕ} (arena : StartupArena) (team : Fin arena.teams) (slot : ℕ) (p : ReferencePacket w d)
local notation "B" => arena.operands team slot p
variable {f : BroadcastFrame} {A : AdviceLayout}
variable {bits : List Bool} {bank : Bank w} {saved after : Memory w}

/-- The actual ordinary and extended frame words survive every returning guessed pin
and profile evaluation. The needed address separation follows from the allocated arena. -/
theorem resident_frames {F : Pins.ProcessorFields (arena.operands team slot p).layout} {pub : Arg → Word w} (guess : ℕ → Bool) (base : (pub 0).val = arena.frame)
    (boot : JointHeader.BootHeaderState F f A p pub bits bank saved)
    (resident : ∀ j < arena.next, after j = Pins.preparedMemory (B).layout guess saved (B).layout.count j) :
    (∀ i : Fin 31, after ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
      (∀ i : Fin 81, after ((pub 0).val+31+i.val) = p.extension i) := by
  have clear := (arena_pin_clear arena team slot p).2.1
  have past : arena.frame+112 ≤ arena.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  have keep (i : ℕ) (hi : i < 112) : after ((pub 0).val+i) = saved ((pub 0).val+i) := by
    rw [base]
    exact (resident _ ((Nat.add_lt_add_left hi _).trans_le past)).trans (PinClear.read clear guess saved i hi)
  refine ⟨fun i => (keep i.val (by have := i.isLt; omega)).trans (boot.core i),fun i => ?_⟩
  simpa only [Nat.add_assoc] using (keep (31+i.val) (by have := i.isLt; omega)).trans
    (by simpa only [Nat.add_assoc] using boot.extension i)

/-- Install the actual delivery directory parameters in the five unclaimed extension
fields read by the directory setup. The code uses one plus the last of these fields. -/
def directoryFields (old : Fin 81 → Word w) (D : Directory.Layout) (i : Fin 81) : Word w :=
  match i.val+31 with
  | 66 => word w D.entries
  | 67 => word w D.sites
  | 68 => word w D.block
  | 69 => word w D.description
  | 70 => word w (D.fields-1)
  | _ => old i

/-- Exact routing operands and all unrelated extension values after the signed prefix. -/
structure RoutingFrame (head origin edges cells entries live : ℕ) (old : Fin 81 → Word w) (mem : Memory w) : Prop where
  header : Header head origin edges cells entries (readings mem)
  control : readings mem (head+92) = controlsBase origin edges cells entries live
  other (i : Fin 81) (free : i.val+31 ∉ [64,65,87,92,96,97,98,99,100,101,104,105,106,107,108]) :
    mem (head+31+i.val) = old i

/-- Recover the routing and secondary control pointers from the 112 returned words
of either native bootstrap. The seven-word delivery reserve may precede the geometry. -/
theorem routing_frame_of_words (ops : PacketOperands) (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin edges cells entries live fresh reserve gates outputs width off ell : ℕ) (after : Memory w)
    (room : controlsBase origin edges cells entries live < 2^w) :
    let args := core other origin edges cells
    let pub := ops.bank args
    (∀ i : Fin 31, after ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) →
    (∀ i : Fin 81, after ((pub 0).val+31+i.val) =
      Allocation.fields (controlsExtension old origin edges cells entries live) fresh reserve gates outputs width off ell i) →
    RoutingFrame (pub 0).val origin edges cells entries live old after := by
  intro args pub ordinary extended
  have c1 := (ordinary 6).trans (ops.bank_passthrough args 7 (by decide) (by decide))
  have c2 := (ordinary 7).trans (ops.bank_passthrough args 8 (by decide) (by decide))
  have c3 := (ordinary 11).trans (ops.bank_passthrough args 12 (by decide) (by decide))
  have ext (i : Fin 81) (skip : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108]) :
      after ((pub 0).val+(31+i.val)) = controlsExtension old origin edges cells entries live i := by
    rw [← Nat.add_assoc,extended,Allocation.fields_other _ _ _ _ _ _ _ _ i skip]
  have numeric := room
  dsimp [controlsBase,bases] at numeric
  constructor
  · constructor
    · exact (congrArg Fin.val c1).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c2).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c3).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val (ext 33 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 34 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 56 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
  · exact (congrArg Fin.val (ext 61 (by decide))).trans (word_val _ _ room)
  · intro i skip
    have geo : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    have ctl : i.val+31 ≠ 92 := fun eq => skip (by simp [eq])
    have routing : i.val+31 ∉ [64,65,87] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    rw [Nat.add_assoc,ext i geo,controlsExtension_other _ _ _ _ _ _ _ ctl,extension_other _ _ _ _ _ _ routing]

/-- The routing pointers in the real public bank and selected reader extension feed
the original, live and end-offset tables through the complete signed native prefix.
No physical frame slot needs to be supplied separately at its end. -/
theorem routing_header {F : Pins.ProcessorFields (arena.operands team slot p).layout} (other : Arg → Word w) (old : Fin 81 → Word w) (origin edges cells entries live : ℕ)
    (reserve gates outputs width off ell : ℕ) (guess : ℕ → Bool) (fits : (B).Fits w)
    (room : controlsBase origin edges cells entries live < 2^w)
    {fresh : ℕ} (packed : p.extension = Allocation.fields (controlsExtension old origin edges cells entries live)
      fresh reserve gates outputs width off ell) :
    let args := core other origin edges cells
    let pub := (B).bank args
    JointHeader.BootHeaderState F f A p pub bits bank saved →
    (∀ j < arena.next, after j = Pins.preparedMemory (B).layout guess saved (B).layout.count j) →
    RoutingFrame arena.frame origin edges cells entries live old after := by
  intro args pub boot resident
  have base : (pub 0).val = arena.frame := (B).frameBase_word args fits
  obtain ⟨ordinary,extended⟩ := resident_frames arena team slot p guess base boot resident
  rw [packed] at extended
  exact base ▸ routing_frame_of_words (B) other old origin edges cells entries live fresh reserve gates outputs width off ell
    after room ordinary extended

/-- The five scalar fields read by the public delivery directory at startup. -/
structure DirectoryHeader (D : Directory.Layout) (head : ℕ) (mem : Memory w) : Prop where
  entries : readings mem (head+66) = D.entries
  sites : readings mem (head+67) = D.sites
  block : readings mem (head+68) = D.block
  description : readings mem (head+69) = D.description
  fields : readings mem (head+70) = D.fields-1

/-- With the directory's length-only operands in the chosen extension, the real routing
header also supplies all five actual delivery dimensions. -/
theorem routing_directory {head origin edges cells live : ℕ} (old : Fin 81 → Word w) (D : Directory.Layout)
    (h : RoutingFrame head origin edges cells D.entries live (directoryFields old D) after)
    (room : D.entries < 2^w ∧ D.sites < 2^w ∧ D.block < 2^w ∧ D.description < 2^w ∧ D.fields-1 < 2^w) :
    Header head origin edges cells D.entries (readings after) ∧
      readings after (head+92) = controlsBase origin edges cells D.entries live ∧ DirectoryHeader D head after := by
  have atWord (i : Fin 81) (free : i.val+31 ∉ [64,65,87,92,96,97,98,99,100,101,104,105,106,107,108]) :
      (after (head+(31+i.val))).val = (directoryFields old D i).val := by
    simpa only [Nat.add_assoc] using congrArg Fin.val (h.other i free)
  refine ⟨h.header,h.control,?_,?_,?_,?_,?_⟩
  · exact (atWord 35 (by decide)).trans (word_val _ _ room.1)
  · exact (atWord 36 (by decide)).trans (word_val _ _ room.2.1)
  · exact (atWord 37 (by decide)).trans (word_val _ _ room.2.2.1)
  · exact (atWord 38 (by decide)).trans (word_val _ _ room.2.2.2.1)
  · exact (atWord 39 (by decide)).trans (word_val _ _ room.2.2.2.2)

/-- Populate the true ordinary routing operands in each team's signed site data before
the chosen reader replaces its packet-owned fields. -/
def routingSites {R r reg a : ℕ} (S : SiteData R r reg 32 w a) (origin edges cells : ℕ) :
    SiteData R r reg 32 w a :=
  {S with publicWords := fun u => core (S.publicWords u) origin edges cells}

/-- The postcondition exposed by every genuine returning chosen profile path. -/
def BootResidence {k : ℕ} {F : Pins.ProcessorFields (arena.operands team slot p).layout}
    (f : BroadcastFrame) (A : AdviceLayout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bits : List Bool) (initial : Memory w) (bank : Bank w) (guess : Fin k → Bool) (after : Memory w) : Prop :=
  ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
    JointHeader.BootHeaderState F f A p pub bits z saved ∧
    ∀ j < arena.next, after j = Pins.preparedMemory (arena.operands team slot p).layout
      (Pins.extendGuess guess) saved (arena.operands team slot p).layout.count j

/-- Attach the physical routing and directory frame to every returning path while
retaining its pin-specific low-memory assertion, sign, cost, and geometry outputs. -/
theorem ProfilePaths.with_routing_directory {k o time dest : ℕ} {mac : TeamOpcode.Macros w 8}
    {F : Pins.ProcessorFields (arena.operands team slot p).layout} {initial : Memory w} {body : Code}
    {words : Fin o → ℕ} {ok : Prop} (other : Arg → Word w) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells live reserve gates outputs width off ell : ℕ)
    (fits : (B).Fits w) (room : controlsBase origin edges cells D.entries live < 2^w)
    (directoryRoom : D.entries < 2^w ∧ D.sites < 2^w ∧ D.block < 2^w ∧ D.description < 2^w ∧ D.fields-1 < 2^w)
    {fresh : ℕ} (packed : p.extension = Allocation.fields (controlsExtension (directoryFields old D) origin edges cells D.entries live)
      fresh reserve gates outputs width off ell) :
    let pub := (B).bank (core other origin edges cells)
    let source := BootResidence (F := F) (k := k) arena team slot p f A pub mac bits initial bank
    ProfilePaths body k pub mac bank initial ok time dest words source →
    ProfilePaths body k pub mac bank initial ok time dest words (fun guess m => source guess m ∧
      Header arena.frame origin edges cells D.entries (readings m) ∧
      readings m (arena.frame+92) = controlsBase origin edges cells D.entries live ∧ DirectoryHeader D arena.frame m) := by
  intro pub source paths
  apply paths.map_memory
  intro guess mem path
  have original := path
  obtain ⟨trace,z,saved,_,post,resident⟩ := path
  have h := routing_header arena team slot p other (directoryFields old D) origin edges cells D.entries live
    reserve gates outputs width off ell (Pins.extendGuess guess) fits room packed post resident
  exact ⟨original,routing_directory old D h directoryRoom⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingDemandHeader.lean
section

/-! # The raw demand bank and its actual scalar layout in the startup header

Ordinary operand nine supplies frame word eight. The four processor dimensions come
from the existing packet operands, while the five private/site dimensions come from
the installed extension. These words are enough to decode the actual directory reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction.ProcessorSlots Packing Packing.RoutingOutputs DiagonalResidueRAM
open private read_claim from OAI.Computability.BorderVNP.TransmissionStartupArena

/-- Install the first free workspace address as the demand-table base in ordinary operand nine. -/
def withDemandBase {W : ℕ} (other : Arg → Word W) (base : ℕ) : Arg → Word W :=
  Function.update other 9 (word W base)

/-- The actual ordinary and extended startup frame decodes the intended directory layout.
The native program writes its seven-word rows at the beginning of the reserved workspace. -/
theorem decoded_demand_header {W : ℕ} (D : Directory.Layout) (B : PacketOperands)
    (other : Arg → Word W) (base origin edges cells : ℕ) (mem : Memory W)
    (dims : D.teams = B.layout.teams ∧ D.processors = B.layout.processors ∧
      D.literal = B.layout.literal ∧ D.link = B.layout.link)
    (fit : B.Fits W) (baseFit : base < 2^W) (fields : 0 < D.fields) :
    let args := core (withDemandBase other base) origin edges cells
    let pub := B.bank args
    (∀ i : Fin 31, mem ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) →
    DirectoryHeader D (pub 0).val mem →
    Directory.ISA.frameLayout (readings pub) (readings mem) = D ∧
      frameField (readings pub) (readings mem) 8 = base := by
  intro args pub stored ext
  have first (i : Fin 31) : frameField (readings pub) (readings mem) i.val =
      readings pub (Fin.ofNat 32 (i.val+1)) := congrArg Fin.val (stored i)
  have r1 : frameField (readings pub) (readings mem) 1 = D.teams :=
    (first 1).trans ((read_claim B args 2 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.1.symm)
  have r2 : frameField (readings pub) (readings mem) 2 = D.processors :=
    (first 2).trans ((read_claim B args 3 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.1.symm)
  have r3 : frameField (readings pub) (readings mem) 3 = D.literal :=
    (first 3).trans ((read_claim B args 4 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.2.1.symm)
  have r4 : frameField (readings pub) (readings mem) 4 = D.link :=
    (first 4).trans ((read_claim B args 5 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.2.2.symm)
  refine ⟨?_,?_⟩
  · dsimp only [Directory.ISA.frameLayout]
    rw [r1,r2,r3,r4]
    have high : frameField (readings pub) (readings mem) 70+1 = D.fields :=
      (congrArg (·+1) ext.fields).trans (Nat.sub_add_cancel fields)
    change ⟨D.teams,D.processors,D.literal,D.link,_,_,_,_,_⟩ = D
    rw [high]
    change ⟨D.teams,D.processors,D.literal,D.link,readings mem ((pub 0).val+67),
      readings mem ((pub 0).val+68),readings mem ((pub 0).val+69),readings mem ((pub 0).val+66),D.fields⟩ = D
    rw [ext.sites,ext.block,ext.description,ext.entries]
  · refine (first 8).trans ?_
    change (B.bank args 9).val = base
    rw [B.bank_passthrough args 9 (by decide) (by decide)]
    change (withDemandBase other base 9).val = base
    rw [withDemandBase, Function.update_self,word_val _ _ baseFit]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteProfileInputs.lean
section

/-! # Physical routing sources on the chosen profile return

The signed startup initializes the processor words, substitution bank and
broadcast operands. These three source regions lie below the true geometry
scratch and delivery directory. The private placement and publication stages
preserve them while writing the compact delivery count in field nine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots Packing
open private PinClear.read from OAI.Computability.BorderVNP.DiagonalPacketTallyBounds

variable {w d : ℕ} {P : Pins.Layout}

/-- Physical inputs for one team at the routing scheduler entry. -/
structure ProfileRouteInputs (F : Pins.ProcessorFields P) (f : BroadcastFrame)
    (pub : Arg → Word w) (guess : ℕ → Bool) (m : Memory w) : Prop where
  physical : F.ContainsInput m
  substituted : Pins.SubstitutionAt P guess m
  broadcast : f.At (readings pub) (readings m)

variable {f : BroadcastFrame} {pub : Arg → Word w} {guess : ℕ → Bool} {m after : Memory w}

/-- Agreement on the original input, frozen index and seven broadcast words suffices
to transfer the actual routing sources, independently of the other frame fields. -/
theorem ProfileRouteInputs.congr {F : Pins.ProcessorFields P} (src : ProfileRouteInputs F f pub guess m)
    (input : ∀ a < F.header.length, after a = m a)
    (pins : ∀ j < P.count, after (P.ibase+j) = m (P.ibase+j))
    (frame : ∀ k ∈ [0,1,2,3,4,5,25], after ((pub 0).val+k) = m ((pub 0).val+k)) :
    ProfileRouteInputs F f pub guess after := by
  refine ⟨fun a ha => (input a ha).trans (src.physical a ha),fun j hj => (pins j hj).trans (src.substituted j hj),?_⟩
  have eq (k : ℕ) (hk : k ∈ [0,1,2,3,4,5,25]) :
      frameField (readings pub) (readings after) k = frameField (readings pub) (readings m) k :=
    congrArg Fin.val (frame k hk)
  simpa only [BroadcastFrame.At,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),
    eq 3 (by decide),eq 4 (by decide),eq 5 (by decide),eq 25 (by decide)] using src.broadcast

/-- A prepared native memory retains the original input and seven broadcast operands
and has exactly the selected pin array. This form applies also to a finite profile
startup that reads the broadcast without installing a reference packet. -/
theorem profileRouteInputs_of_prepared {F : Pins.ProcessorFields P} {fresh : ℕ}
    (input : F.ContainsInput m) (frame : f.At (readings pub) (readings m)) (sep : Pins.Separated P)
    (inputClear : PinClear P 0 F.header.length) (frameClear : PinClear P (pub 0).val 112)
    (tapeRoom : F.header.length ≤ fresh) (frameRoom : (pub 0).val+112 ≤ fresh)
    (pinRoom : P.ibase+P.count ≤ fresh)
    (resident : ∀ j < fresh, after j = Pins.preparedMemory P guess m P.count j) :
    ProfileRouteInputs F f pub guess after := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have keep := PinClear.read inputClear guess m x hx
    rw [Nat.zero_add] at keep
    exact (resident x (hx.trans_le tapeRoom)).trans (keep.trans (input x hx))
  · intro j hj
    exact (resident _ (by omega)).trans (Pins.preparedMemory_substitute P guess m sep le_rfl hj)
  · have keep (k : ℕ) (hk : k < 112) :
        frameField (readings pub) (readings after) k = frameField (readings pub) (readings m) k :=
      congrArg Fin.val ((resident ((pub 0).val+k) (by omega)).trans (PinClear.read frameClear guess m k hk))
    simpa only [BroadcastFrame.At,keep 0 (by decide),keep 1 (by decide),keep 2 (by decide),
      keep 3 (by decide),keep 4 (by decide),keep 5 (by decide),keep 25 (by decide)] using frame

variable (a : StartupArena) (team : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
local notation "L" => PacketOperands.layout (a.operands team slot packet)

/-- The original processor tapes end exactly at the boot frame, and the entire
substitution bank and 112-word frame precede the first available scratch word. -/
theorem routeInput_room (F : Pins.ProcessorFields L) :
    F.header.length = a.frame ∧ a.frame+112 ≤ a.next ∧
      a.frame+112 ≤ (L).ibase ∧ (L).ibase+(L).count ≤ a.next := by
  have stride : (L).stride = a.stride := by
    change a.literal+(a.teams-1)*a.link+a.literal = 2*a.literal+(a.teams-1)*a.link
    omega
  refine ⟨by rw [F.header_length,stride]; rfl,?_⟩
  change a.frame+112 ≤ a.frame+112+a.copied+a.header+a.count+a.count ∧
    a.frame+112 ≤ a.frame+112+a.copied+a.header ∧
    a.ibase+a.count ≤ a.ibase+a.count+a.count
  omega

private theorem pinSeparated : Pins.Separated L := by
  have stride : (L).stride = a.stride := by
    change a.literal+(a.teams-1)*a.link+a.literal = 2*a.literal+(a.teams-1)*a.link
    omega
  apply Pins.Separated.of_intervals
  · rw [stride]
    change a.frame ≤ a.frame+112+a.copied+a.header
    omega
  · rw [stride]
    change a.frame ≤ a.frame+112+a.copied+a.header+a.count
    omega
  · exact .inl le_rfl

variable {F : Pins.ProcessorFields (a.operands team slot packet).layout}
variable {A : AdviceLayout} {bits : List Bool} {z : Bank w} {saved : Memory w}

/-- At any true geometry return, the signed boot and concrete prepared-memory
residence recover all three routing inputs for exactly that path's pin choices. -/
theorem profileRouteInputs_of_boot (base : (pub 0).val = a.frame)
    (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (resident : ∀ j < a.next, after j = Pins.preparedMemory L guess saved (L).count j) :
    ProfileRouteInputs F f pub guess after := by
  obtain ⟨input,fr,_,last⟩ := routeInput_room a team slot packet F
  have clear := arena_pin_clear a team slot packet
  exact profileRouteInputs_of_prepared boot.input boot.frame.broadcast (pinSeparated a team slot packet)
    (F.header_length ▸ clear.1) (base ▸ clear.2.1) (by omega) (base ▸ fr) last resident

/-- The low-memory part of the actual chosen-profile path certificate contains its
boot return and its own native substitution choices. -/
theorem BootResidence.routeInputs {k : ℕ} {mac : TeamOpcode.Macros w 8} {bank : Bank w}
    {initial : Memory w} {g : Fin k → Bool} (base : (pub 0).val = a.frame)
    (path : BootResidence (F := F) a team slot packet f A pub mac bits initial bank g after) :
    ProfileRouteInputs F f pub (Pins.extendGuess g) after := by
  obtain ⟨_,_,_,_,boot,resident⟩ := path
  exact profileRouteInputs_of_boot a team slot packet base boot resident

/-- The actual geometry interpreter supplies residence directly from its protected
prefix when run on the memory returned by native pin preparation. -/
theorem GeometryReturn.routeInputs {o fresh dest clock : ℕ} {output : Fin o → ℕ}
    {mac : TeamOpcode.Macros w 8} {s t : Bank w} {trace : List (TeamRAM.Event w)}
    (base : (pub 0).val = a.frame) (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (geo : GeometryReturn pub mac s (Pins.preparedMemory L guess saved (L).count) fresh dest clock output trace t after)
    (lower : a.next ≤ fresh) : ProfileRouteInputs F f pub guess after :=
  profileRouteInputs_of_boot a team slot packet base boot fun j hj => geo.preserved j (hj.trans_le lower)

/-- After the real private placement and directory publication, every word below
the first delivery record survives except the field where publication stores the count. -/
theorem directoryPublished_low {frame origin edges cells entries desc gap next : ℕ}
    {before placed : Memory w} (rows : List Directory.Row)
    (place : (RoutingOutputs.privateLayout frame origin edges cells entries desc gap).Image
      (readings before) entries (readings placed)) (room : next ≤ origin)
    (x : ℕ) (hx : x < next) (other : x ≠ frame+9) :
    Directory.ISA.publish placed frame next rows x = before x := by
  rw [CableTriples.published_outside placed frame next rows x other (Or.inl hx)]
  apply Fin.ext
  exact RoutingOutputs.private_before_ends place x (by dsimp [RoutingOutputs.bases]; omega)

/-- All physical source predicates hold on the memory from which the native
public group schedule starts. The delivery rows may have arbitrary contents. -/
theorem ProfileRouteInputs.atPublishedDirectory {origin edges cells entries desc gap : ℕ}
    {placed : Memory w} (src : ProfileRouteInputs F f pub guess m) (base : (pub 0).val = a.frame)
    (rows : List Directory.Row) (place : (RoutingOutputs.privateLayout a.frame origin edges cells entries desc gap).Image
      (readings m) entries (readings placed)) (room : a.next ≤ origin) :
    ProfileRouteInputs F f pub guess (Directory.ISA.publish placed a.frame a.next rows) := by
  obtain ⟨input,fr,ib,last⟩ := routeInput_room a team slot packet F
  apply src.congr
  · intro x hx
    rw [input] at hx
    exact directoryPublished_low rows place room x (by omega) (by omega)
  · intro j hj
    exact directoryPublished_low rows place room _ (by omega) (by omega)
  · intro k hk
    rw [base]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    exact directoryPublished_low rows place room _ (by omega) (by omega)

/-- The compact demand stream is compiled from the real placements at the end of the
private pass. This specializes the low-source proof to the exact pre-schedule state
published by the physical profile path. -/
theorem BootResidence.demandInputs {k origin edges cells gap : ℕ} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {initial placed : Memory w} {g : Fin k → Bool}
    (base : (pub 0).val = a.frame) (D : Directory.Layout)
    (path : BootResidence (F := F) a team slot packet f A pub mac bits initial bank g after)
    (place : (RoutingOutputs.privateLayout a.frame origin edges cells D.entries D.description gap).Image
      (readings after) D.entries (readings placed)) (reserve : a.next+7*D.candidates ≤ origin) :
    let tables := RoutingOutputs.bases origin edges cells D.entries
    let rows := D.directory (Directory.ISA.placement (readings placed) tables.privatePairs)
      (Directory.ISA.placement (readings placed) tables.livePairs)
    ProfileRouteInputs F f pub (Pins.extendGuess g) (Directory.ISA.publish placed a.frame a.next rows) := by
  intro tables rows
  exact (path.routeInputs a team slot packet base).atPublishedDirectory a team slot packet base rows place (by omega)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryPrivatePlacement.lean
section

/-! # The next native placement pass on each actual profile return

Use the physical return of the guarded history, its copied header and its 28 emitted
control words to run the private-placement instructions. The input consists of the real
cable triples, cell counts, private slots and live pairs from that return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing GeometryFrameEncoding
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport

variable {K s m n C d k b W a o guesses time origin : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {S Z : Type*} [Fintype S] [Fintype Z]

set_option maxRecDepth 3500 in
/-- Every actual accepted history prefix runs the following native private-slot pass with
its certified linear charge. The indirect gap is read from the geometry output's eighth
control and the other dimensions from the actual retained public frame. -/
theorem profile_private_placement (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : CellAddressCircuit.Fields s m n C d k b (S ⊕ Bool)) (source : VerifierNetwork.Frame Z S) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F ((withSewnFields source).eval input))
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (width : b ≤ W) (original : Fin D.entries → N.Site) (live : Fin a → P)
    (controls : Fin 28 → Fin (2^b)) (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o b))
    (body : Code) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W) (ok : Prop)
    (prior : (Fin guesses → Bool) → Memory W → Prop) :
    let head := (pub 0).val
    let words := fun i => ParseBatchSort.value (fun j => (controlEmitter F hk (siteID ∘ original) (portID ∘ live)
      rest source controls).eval input (i,j))
    let resident := fun guess after => prior guess after ∧ Header head origin m C D.entries (readings after) ∧
      readings after (head+92) = controlsBase origin m C D.entries a ∧ DirectoryHeader D head after
    let gap := (controls 8).val
    let l := privateLayout head origin m C D.entries D.description gap
    ProfilePaths body guesses pub mac bank mem ok time origin words resident →
    head+92 < 2^W → controlsBase origin m C D.entries a+8 < 2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+gap+D.entries*D.description < 2^W) →
    ∀ v : Returns body pub mac bank mem,
      BoundedRun pub mac PrivatePlacement.program v.val.2.1 v.val.2.2
        (PrivatePlacement.setup.slots+(D.entries*15+1)) (fun z => l.Image (readings v.val.2.2) D.entries z.mem) := by
  intro head words resident gap l paths frameRoom controlRoom bankRoom v
  obtain ⟨E,effects⟩ := paths.outputs (paths.passes.mp ⟨v⟩)
  obtain ⟨g,rfl⟩ := E.surjective v
  let h := E g
  obtain ⟨_,header,ptr,fields⟩ := paths.memory h g (effects g).1
  obtain ⟨img,_,controlWords⟩ := profile_controls F hk (siteID ∘ original) (portID ∘ live) rest source controls input
    origin h.val.2.2 width (effects g).2.2.2
  have address : (bases origin m C D.entries).livePairs < 2^W := by dsimp only [controlsBase] at controlRoom; omega
  have fits : readings h.val.2.2 (head+92)+8 < 2^W := ptr ▸ controlRoom
  have readGap : readings h.val.2.2 (readings h.val.2.2 (head+92)+8) = gap := ptr ▸ controlWords 8
  exact img.private_run N cell aux siteID edgeID portID F rep ids wireFit original live pub mac h.val.2.1 h.val.2.2
    origin D.description gap header fields.entries fields.description readGap frameRoom fits address bankRoom

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPublicBottom.lean
section

/-! # Bank and scalar bounds of the routed finite-field seed

The physical field directory stores one scalar gadget per fine site, followed by
the actual fine ties and padding checks. Its single box reference and grouped
equalities give the public charge independently of the field table entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing Inherited BottomGridBank BottomReports CellAddresses GridBoxes CellSparse
open scoped Classical
open private channelVolume bound_sum from OAI.Computability.BorderVNP.PackedBottomScalarWiring

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F] (table : N.Tables F) (copies capFine cap : ℕ)
local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "inc" => incoming G v

omit [Field F] in
private theorem finiteBody_length (fit : GridBoxes.stride N cell v ≤ capFine)
    (room : Fintype.card {u : N.Site // cell u = v} + (capFine+inc) ≤ cap) :
    (scalarFactors N cell v siteID edgeID portID table ++
      wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).length ≤ cap := by
  have padding := (GridPadding.factors_length_le pack v
    (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)).trans
    (channelVolume N cell position width owner channelID groupID v)
  simp only [wiring,scalarFactors,List.length_append,List.length_map,siteList_length,
    fineTies,List.length_ofFn,fineZeros,List.length_range]
  unfold GridBoxes.stride at fit ⊢
  omega

omit [Field F] in
/-- Resource bounds for an arbitrary finite-field fine table in its true birth program.
The scalar bound includes the published copy stride even when there are zero copies. -/
theorem finiteBorn_bankBounds (fit : GridBoxes.stride N cell v ≤ capFine)
    (room : Fintype.card {u : N.Site // cell u = v} + (capFine+inc) ≤ cap) :
    let s := finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      table copies capFine fit
    s.publicNodes ≤ 1036*(1+Fintype.card (BottomRepeat.Row G v)) ∧ s.expandedLoad ≤ copies*(2*cap) ∧
      s.ScalarBound (max (max 2 (max copies cap)) (max 1 s.size)) := by
  intro s
  let box := scalarFactors N cell v siteID edgeID portID table ++
    wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine
  have length := finiteBody_length N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
    table capFine cap fit room
  have slab : capFine+inc ≤ cap := (Nat.le_add_left ..).trans room
  refine ⟨BottomRepeat.bornWith_publicNodes G channelID groupID v copies capFine (capFine+inc) box,
    BottomRepeat.bornWith_expandedLoad G channelID groupID v copies capFine (capFine+inc) box cap slab length,?_⟩
  intro a ha
  have h := BottomRepeat.bornWith_scalarBound G channelID groupID v copies capFine (capFine+inc) box le_rfl a ha
  change a.2 ≤ max 2 (max copies (max (capFine+inc) s.size)) at h
  omega

omit [Field F] in
/-- Full one-copy cost of the trivalent finite-field seed, including the stored comparison
matrix for each gadget and the resolved factor sweep of the private box. -/
theorem finiteBorn_staticNodes (fit : GridBoxes.stride N cell v ≤ capFine)
    (room : Fintype.card {u : N.Site // cell u = v} + (capFine+inc) ≤ cap)
    (degree : ∀ u, Fintype.card (FieldDirectory.Lane N u) ≤ 3) :
    (finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      table copies capFine fit).staticNodes ≤ 1036*(1+Fintype.card (BottomRepeat.Row G v))+12+810487*cap := by
  let box := scalarFactors N cell v siteID edgeID portID table ++
    wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine
  have length : box.length ≤ cap := finiteBody_length N cell position pack width owner lane aligned siteID edgeID
    portID channelID groupID v table capFine cap fit room
  have mass (f : Factor) (mem : f ∈ box) : f.staticMass ≤ 81 := by
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      simp only [scalarFactor,Factor.staticMass,scalarAddresses,FieldDirectory.rowIds,List.length_ofFn]
      have w := degree u.val
      have size := Nat.pow_le_pow_right (by decide : 0 < 2) w
      exact (Nat.mul_le_mul (Nat.succ_le_succ w) (Nat.succ_le_succ size)).trans (by decide)
    · simp only [wiring,List.mem_append,fineTies,List.mem_ofFn,fineZeros,List.mem_map,GridPadding.factors] at h
      rcases h with ((⟨k,rfl⟩|⟨k,_,rfl⟩)|⟨k,_,rfl⟩) <;> simp [compareUse,GridPadding.zeroFactor,Factor.staticMass]
  have static := (bound_sum box Factor.staticMass 81 mass).trans (Nat.mul_le_mul_left _ length)
  have sweep := (bound_sum box (fun f => 10000*f.staticMass) 810000
    (fun f h => Nat.mul_le_mul_left _ (mass f h))).trans (Nat.mul_le_mul_left _ length)
  apply BottomRepeat.bornWith_static_charge G channelID groupID v copies capFine (capFine+inc) box cap
  · rw [BottomRepeat.bornWith_storedMass]
    omega
  · rw [BottomRepeat.bornWith_boxMass]
    omega

end Packing.FiniteBottom

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP Inherited BottomGridBank BottomReports
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] [Fintype K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {len : Fin n} {state : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (table : (W.routedFine position).Tables K) (copies : ℕ)

/-- Use the routed grid's equality instance in the public incidence directories. -/
noncomputable local instance finiteSeedDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "V₀" => GridHosts.tileCount axes d
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n axes d
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "degree" => Fintype.card (Direction axes)
local notation "H₀" => seedChannelWidth n r axes d
local notation "cap₀" => seedBoxCapacity n r axes d degree
local notation "fineCap" => 3*seedSiteCapacity n r axes d
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin V₀))

/-- The finite-field seed table on the schedule's published repeated grid. -/
noncomputable abbrev finiteSeedPack :=
  FiniteBottom.bottomPack K (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) table copies

/-- Actual finite-field bottom lineages with the seed frame's channel and group row names. -/
noncomputable abbrev finiteSeedPrograms :=
  FiniteBottom.bottomPrograms K (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channels groups table copies fineCap (W.seed_stride_le position)

local notation "pr" => finiteSeedPrograms W position siteID edgeID portID table copies
local notation "bottom" => finiteSeedPack W position table copies

set_option maxHeartbeats 1200000 in
/-- Both tile caps and the scalar invariant at the actual finite-field bottom. Each
physical tile uses the full cell's width and exactly the visits of its own repeated box. -/
theorem finiteSeedPrograms_bounds :
    let route := seedRoutes S G d order position copies (Pack.table bottom)
    SiteCap route (Site.Programs.bankFields pr) false (seedPublicBase degree) ∧
    SiteCap route (Site.Programs.bankFields pr) true
      (seedPublicBase degree + copies*(2*cap₀+(2*degree+1)*H₀)) ∧
    ∀ v, (pr v).program.ScalarBound (max (max 2 (max copies cap₀)) (max 1 (pr v).program.size)) := by
  intro route
  have metric (v) := FiniteBottom.finiteBorn_bankBounds (W.routedFine position) (cell position W.route) position pack₀
    width₀ order lane₀ (W.seedLane_aligned position) siteID edgeID portID channels groups v table copies fineCap cap₀
    (W.seed_stride_le position v) (show _ ≤ cap₀ from by
      change Fintype.card {u : (W.routedFine position).Site // cell position W.route u = v} +
        (fineCap + incoming (W.seedGrouped position) v) ≤ cap₀
      have h := W.seedBorn_room position v
      unfold bottomStride at h
      omega)
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  have test (tile) : (fun v => reduceMove (d+1) (route.origin v) = tile) = (fun v => v = coord.symm tile) := by
    funext v
    have origin : reduceMove (d+1) (route.origin v) = coord v :=
      seed_origin S G d order position copies (Pack.table bottom) v
    exact (congrArg (· = tile) origin).trans (propext coord.eq_symm_apply.symm)
  have cells (v) :
      (pr v).program.publicNodes ≤ 1036*(2*degree+2) ∧ (pr v).program.expandedLoad ≤ copies*(2*cap₀) := by
    have card : Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+1 :=
      seed_row_count G axes d order position copies v
    have row : 1+Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+2 := by omega
    exact ⟨(metric v).1.trans (Nat.mul_le_mul_left _ row),(metric v).2.1⟩
  refine ⟨?_,?_,fun v => (metric v).2.2⟩
  · intro tile
    rw [test tile]
    change 1 + localRecords (seedBundle G axes d order position copies) false
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (fun v => v = coord.symm tile) ≤ _
    refine (congrArg (1+·) (seed_localRecords G axes d order position copies false
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (coord.symm tile))).le.trans ?_
    have pub := (cells (coord.symm tile)).1
    simp only [Site.Programs.bankFields,Subdivision.publicProgramData,boxCost,recordCost,Bool.false_eq_true,ite_false,seedPublicBase]
    omega
  · intro tile
    rw [test tile]
    change 1 + localRecords (seedBundle G axes d order position copies) true
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (fun v => v = coord.symm tile) ≤ _
    refine (congrArg (1+·) (seed_localRecords G axes d order position copies true
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (coord.symm tile))).le.trans ?_
    obtain ⟨pub,work⟩ := cells (coord.symm tile)
    have input := Nat.mul_le_mul_left copies (seed_capacity_le n r axes d).1
    simp only [Site.Programs.bankFields,Subdivision.publicProgramData,boxCost,recordCost,ite_true,seedPublicBase]
    nlinarith only [pub,work,input]

open private seedDegree from OAI.Computability.BorderVNP.PackedBottomSelectedReports

set_option maxHeartbeats 1200000 in
/-- The complete one-copy directory and all private repeated visits fit the published expanded
base budget on the same native finite-field grid, for either choice of record mode. -/
theorem finiteSeedPrograms_full_within (ex : Bool) (dB : ℕ) :
    let route := seedRoutes S G d order position copies (Pack.table bottom)
    SiteCap route (Site.Programs.fullFields pr) ex (baseMass degree cap₀ H₀ copies dB) := by
  intro route tile
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  let v := coord.symm tile
  have address (u) : reduceMove (d+1) (route.origin u) = coord u :=
    seed_origin S G d order position copies (Pack.table bottom) u
  have test : (fun u => reduceMove (d+1) (route.origin u) = tile) = (fun u => u = v) := by
    funext u
    exact (congrArg (· = tile) (address u)).trans (propext coord.eq_symm_apply.symm)
  have room : Fintype.card {u : (W.routedFine position).Site // cell position W.route u = v} +
      (fineCap + incoming (W.seedGrouped position) v) ≤ cap₀ := by
    have h := W.seedBorn_room position v
    unfold bottomStride at h
    omega
  have h := FiniteBottom.finiteBorn_staticNodes (W.routedFine position) (cell position W.route) position pack₀
    width₀ order lane₀ (W.seedLane_aligned position) siteID edgeID portID channels groups v table copies fineCap cap₀
    (W.seed_stride_le position v) room (seedDegree W position)
  have card : Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+1 :=
    seed_row_count G axes d order position copies v
  have static : (pr v).program.staticNodes ≤ 1036*(2*degree+2)+12+810487*cap₀ :=
    h.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 1036
      (show 1+Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+2 by omega)) 12) _)
  have work : (pr v).program.expandedLoad ≤ copies*(2*cap₀) :=
    (FiniteBottom.finiteBorn_bankBounds (W.routedFine position) (cell position W.route) position pack₀
      width₀ order lane₀ (W.seedLane_aligned position) siteID edgeID portID channels groups v table copies fineCap cap₀
      (W.seed_stride_le position v) room).2.1
  rw [test]
  refine (congrArg (1+·) (seed_localRecords G axes d order position copies ex
    (Site.Programs.fullFields pr).prior (Site.Programs.fullFields pr).payload v)).le.trans ?_
  have input := Nat.mul_le_mul_left copies (seed_capacity_le n r axes d).1
  cases ex with
  | false =>
    simp only [Site.Programs.fullFields,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,baseMass,seedPublicBase]
    omega
  | true =>
    simp only [Site.Programs.fullFields,boxCost,recordCost,ite_true,baseMass,seedPublicBase]
    nlinarith only [static,work,input]

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankFiniteSeedState.lean
section

/-! # Initial bank caps on the saved seed state of the outer program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP Inherited BottomGridBank BottomReports
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] [Fintype K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {len : Fin n} {state : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (table : (W.routedFine position).Tables K) (copies : ℕ)

local notation "axes" => Fintype.card (Cube D)
local notation "V₀" => GridHosts.tileCount axes d
local notation "degree" => Fintype.card (Direction axes)
local notation "H₀" => seedChannelWidth n r axes d
local notation "cap₀" => seedBoxCapacity n r axes d degree
local notation "pr" => finiteSeedPrograms W position siteID edgeID portID table copies
local notation "bottom" => finiteSeedPack W position table copies

open BorderVNP.Epoch.Round
attribute [local instance] portFintype

variable {w : ℕ} (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)
local notation "state₀" => seedState S G d order position copies (Pack.table bottom) words

/-- Present the finite-field bottom programs on the actual normalized seed state,
whose layer-zero port enumeration is the one consumed by the outer machine. -/
noncomputable abbrev finiteSeedStatePrograms : Site.Programs ((state₀).pack.layout) :=
  changePrivateInstance _ pr

private theorem siteCap_instance {D lev : ℕ} {P I K : Type} [Fintype I]
    {bits : P → ℕ} {L : ℝ} {p : Pack D P bits K} (r : SiteRoutes p I lev L)
    {f g : Fintype P} (old : @Site.Programs D P f bits p.layout) (full ex : Bool) (B : ℕ)
    (h : @SiteCap D K P I f _ bits lev L p r
      (if full then @Site.Programs.fullFields D P f bits _ old else @Site.Programs.bankFields D P f bits _ old) ex B) :
    let next := changePrivateInstance (fin := f) (fin' := g) p.layout old
    @SiteCap D K P I g _ bits lev L p r
      (if full then @Site.Programs.fullFields D P g bits _ next else @Site.Programs.bankFields D P g bits _ next) ex B := by
  obtain rfl : f = g := Subsingleton.elim _ _
  cases full <;> exact h

set_option maxHeartbeats 1200000 in
/-- The public count, the full stored-and-expanded count and the scalar bound of the actual
seed lineage hold in the port enumeration consumed by the outer program at level zero. -/
theorem finiteSeedStatePrograms_bounds (dB : ℕ) :
    let programs := finiteSeedStatePrograms S W position siteID edgeID portID table copies words
    SiteCap (state₀).route programs.bankFields false (seedPublicBase degree) ∧
    (∀ ex, SiteCap (state₀).route programs.fullFields ex (baseMass degree cap₀ H₀ copies dB)) ∧
    ∀ v, (programs v).program.ScalarBound (max (max 2 (max copies cap₀)) (max 1 (programs v).program.size)) := by
  intro programs
  let route := seedRoutes S G d order position copies (Pack.table bottom)
  let outer := portFintype (P := Fin V₀) (k := fan S) (b := 0)
  obtain ⟨pub,_,scalar⟩ := finiteSeedPrograms_bounds S W position siteID edgeID portID table copies
  refine ⟨?_,?_,scalar⟩
  · have cap := siteCap_instance (f := Fin.fintype V₀) (g := outer) route pr false false (seedPublicBase degree) pub
    exact cap
  · intro ex
    have cap := siteCap_instance (f := Fin.fintype V₀) (g := outer) route pr true ex (baseMass degree cap₀ H₀ copies dB)
      (finiteSeedPrograms_full_within S W position siteID edgeID portID table copies ex dB)
    exact cap

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryLookup.lean
section

/-! # Shared sparse lookup of every active history piece's final site and two relocation offsets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchCounts PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a C k w d t q : ℕ} {R B U V E σ : Type} [Fintype σ]
variable (S : Schema R B) (L : Schema U V) (A₀ : Access R B U V E σ a d t k w)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)

private noncomputable def columnID (k w : ℕ) : Column k w ≃ Fin (k+2*w) :=
  Fintype.equivOfCardEq (by simp [Column])

private def siteID : Fin (a+1) ↪ Fin (2^q) := ⟨fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt room)⟩,fun _ _ h => Fin.ext (congrArg (fun z : Fin (2^q) => z.val) h)⟩

private noncomputable def table (i : Fin (a+1)) (j : Fin (k+2*w)) : Expr σ :=
  let col := (columnID k w).symm j
  if h : i.val<a then .input (A₀.table ⟨i.val,h⟩ col) else col.elim (fixed ⟨C,croom⟩) (fun _ => .const false)

/-- One query per physical roster slot, shared by both offset fields and the
cell key. The extra table address has the skipped cell key and zero offsets. -/
noncomputable def sites : Frame σ (Fin (roster a S L).length × Column k w) :=
  let f := PackedLookup.lookup (layout (Fin (a+1)) (Fin (roster a S L).length)) (siteID room)
    (table A₀ croom) (fun i => request A₀ hd ht room ((roster a S L).get i))
  f.select fun z => (z.1,columnID k w z.2)

/-- Packed numeric address of an enabled owner or the sentinel. -/
def siteKey (r : Option (Fin a)) : Fin (a+1) := r.elim (Fin.last a) Fin.castSucc

private theorem key_value (u : Option (Fin a)) :
    (siteKey u).val = (u.elim (holeSlot a S L) (anchorSlot S L)).val := by cases u <;> rfl

/-- Every lookup recovers the actual site pin, or the appropriate inactive
cell/zero bits. This result is bitwise even for widths smaller than a machine word. -/
theorem sites_bits (x : σ → Bool)
    (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
    (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)
    (i : Fin (roster a S L).length) (col : Column k w) :
    (sites S L A₀ hd ht room croom).eval x (i,col) =
      (siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i)).elim
        (col.elim ((numberWords k).symm ⟨C,croom⟩) (fun _ => false)) (fun j => x (A₀.table j col)) := by
  let opt := siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i)
  have h := request_value A₀ hd ht room S L x old last i
  have key : wordValue x (request A₀ hd ht room ((roster a S L).get i)) = (siteID room (siteKey opt)).val :=
    h.trans (key_value S L opt).symm
  have atCol := PackedLookup.lookup_bits (layout (Fin (a+1)) (Fin (roster a S L).length)) (siteID room)
    (table A₀ croom) (fun i => request A₀ hd ht room ((roster a S L).get i)) x i (siteKey opt) key (columnID k w col)
  refine (Frame.select_eval ..).trans (atCol.trans ?_)
  change (table A₀ croom (siteKey opt) (columnID k w col)).eval x = opt.elim _ _
  cases opt with
  | none => cases col <;> simp [siteKey,table,fixed,StatementCircuit.Expr.eval]
  | some j => simp [siteKey,table,j.isLt,StatementCircuit.Expr.eval]

/-- True finite gate cost of the sparse owner lookup; no scalar-field cap
or private description length enters this count. -/
def siteCost (a slots q k w : ℕ) :=
  let b := Nat.clog 2 ((a+1)+slots)
  let u := k+2*w
  2^b*((q+1+u)*8 + ((u+b)+1+q) + b^2*(24*((u+b)+1+q)+1) + u*(60*q+16*u+33) + b^2*(24*(u+b)+1))

theorem sites_size :
    (sites S L A₀ hd ht room croom).size ≤ siteCost a (roster a S L).length q k w := by
  have tabs (i : Fin (a+1)) (j : Fin (k+2*w)) : (table A₀ croom i j).size ≤ 8 := by
    unfold table
    split
    · simp [StatementCircuit.Expr.size]
    · cases (columnID k w).symm j <;> simp [fixed,StatementCircuit.Expr.size]
  have h := queries_size (layout (Fin (a+1)) (Fin (roster a S L).length)) (fun i => fixed (siteID room i))
    (table A₀ croom) (fun i => request A₀ hd ht room ((roster a S L).get i)) 8 (by decide)
    (fun _ _ => by simp [fixed,StatementCircuit.Expr.size]) tabs (fun i j => request_size A₀ hd ht room ((roster a S L).get i) j)
  simpa only [sites,Frame.select_size,PackedLookup.lookup,siteCost,Fintype.card_fin] using h

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistorySource.lean
section

/-! # Physical upstream inputs to the sorted sparse packet geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchLookup ParseBatchCounts PackedHistogram
open VPVNP.VerifierNetwork LiveWords
open private readScalar from OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
open private zero_value from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

variable {σ : Type}

private def extend {z s : ℕ} (h : s≤z) (zero : σ) (f : Fin s → σ) (j : Fin z) : σ :=
  prepend (fun _ : Fin (z-s) => zero) f (j.cast (by omega))

private theorem extend_value {z s : ℕ} (h : s≤z) (zero : σ) (f : Fin s → σ) (x : σ → Bool)
    (hz : x zero = false) : value (fun j => x (extend h zero f j)) = value (x ∘ f) := by
  have cast_value {n m : ℕ} (he : n=m) (v : Fin m → Bool) : value (v ∘ Fin.cast he)=value v := by
    cases he; rfl
  have e := prepend_map x (fun _ : Fin (z-s) => zero) f
  have hc := cast_value (show z=s+(z-s) by omega) (x ∘ prepend (fun _ : Fin (z-s) => zero) f)
  exact hc.trans ((congrArg value e).trans (by simp [value_prepend,Function.comp_def,hz,zero_value]))

variable {a C cap k w d t q : ℕ} {R B U V E : Type} [Fintype σ] [Fintype E]
variable (S : Schema R B) (L : Schema U V) (A₀ : Access R B U V E σ a d t k w)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)

private def oneScalar {T X : Type} {m : ℕ} (f : Pins T X m → σ) (zero : σ) (schema : Schema T X)
    (bound : ∀ r, schema.width r ≤ w) (r : T) (j : Fin cap) : Fin w → σ :=
  if h : j.val < (schema.tags r).length then extend (bound r) zero (fun b => f (.inr (schema.pin r ⟨j.val,h⟩ b)))
  else fun _ => zero

private def scalarPin (row : Slot a R U) (j : Fin cap) : Fin w → σ :=
  match row with
  | .inr (some (.inl r)) => oneScalar A₀.history A₀.zero S hs r j
  | .inr (some (.inr u)) => oneScalar A₀.binding A₀.zero L hl u j
  | _ => fun _ => A₀.zero

omit [Fintype σ] in
private theorem one_value {T X : Type} {m : ℕ} (f : Pins T X m → σ) (zero : σ) (schema : Schema T X)
    (bound : ∀ r, schema.width r ≤ w) (x : σ → Bool) (hz : x zero = false) (r : T) (j : Fin cap) :
    value (fun b => x (oneScalar f zero schema bound r j b)) = readScalar schema (x ∘ f) r j.val := by
  by_cases h : j.val < (schema.tags r).length
  · simp only [oneScalar,h,dite_true,extend_value _ _ _ _ hz,readScalar]
    rfl
  · simp [oneScalar,h,readScalar,hz,zero_value]

private def selectPin : Base (roster a S L).length k w E (Field cap) → σ ⊕ (Fin (roster a S L).length × Column k w)
  | .inl (.inl (i,j)) => .inr (i,.inl j)
  | .inl (.inr (.inl ej)) => .inl (A₀.field ej)
  | .inl (.inr (.inr ())) => .inl A₀.valid
  | .inr (i,.inl b,j) => .inr (i,.inr (b,j))
  | .inr (i,.inr f,j) => .inl (scalarPin S L A₀ hs hl ((roster a S L).get i) f j)

/-- Every frozen scalar, including zero extension and unused scalar pins, is
selected from existing wires. The one batched site lookup is the only gate cost. -/
noncomputable def source : Frame σ (Base (roster a S L).length k w E (Field cap)) :=
  (sites S L A₀ hd ht room croom).withInput.select (selectPin S L A₀ hs hl)

/-- The public anchor bus used by the stable site sort. -/
noncomputable def anchors : Frame σ (Fin (roster a S L).length × Fin q) :=
  (Frame.initial (id : σ → σ)).step fun z => request A₀ hd ht room ((roster a S L).get z.1) z.2

theorem source_size : (source (cap := cap) S L A₀ hd ht room croom hs hl).size ≤ siteCost a (roster a S L).length q k w := by
  simpa only [source,Frame.select_size,Frame.withInput_size] using sites_size S L A₀ hd ht room croom

omit [Fintype E] in
theorem anchors_size : (anchors S L A₀ hd ht room).size ≤ (roster a S L).length*q*8 := by
  simpa only [anchors,Frame.initial_size,Fintype.card_prod,Fintype.card_fin,zero_add] using
    Frame.step_size_le (Frame.initial (id : σ → σ)) (fun z : Fin (roster a S L).length × Fin q =>
      request A₀ hd ht room ((roster a S L).get z.1) z.2) 8 (fun z => request_size A₀ hd ht room _ _)

variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
variable (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)
local notation3 "F₀" => source (cap := cap) S L A₀ hd ht room croom hs hl

include old last in
omit [Fintype E] in
theorem anchors_value (i : Fin (roster a S L).length) : value (fun j => (anchors S L A₀ hd ht room).eval x (i,j)) =
    (anchor S L (x ∘ A₀.history) (x ∘ A₀.binding) i).val := by
  have e : (Frame.initial (id : σ → σ)).eval x = x := funext fun j => Frame.initial_eval ..
  simpa only [anchors,Frame.step_eval,e,wordValue] using request_value A₀ hd ht room S L x old last i

include old last in
theorem source_cell (values : ∀ s, value (fun j => x (A₀.table s (.inl j))) = (cells s).val)
    (i : Fin (roster a S L).length) : value (fun j => (F₀).eval x (.inl (.inl (i,j)))) =
      (cellOf S L (x ∘ A₀.history) (x ∘ A₀.binding) cells i).val := by
  simp only [source,selectPin,Frame.select_eval,Frame.withInput_eval_inr,sites_bits S L A₀ hd ht room croom x old last,Sum.elim_inl,cellOf]
  cases siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i) with
  | none => exact value_encode _
  | some s => exact values s

include old last in
theorem source_scalar (hz : x A₀.zero = false)
    (starts : ∀ s b, value (fun j => x (A₀.table s (.inr (b,j)))) = (if b then box else off) s)
    (i : Fin (roster a S L).length) (g : Field cap) :
    value (fun j => (F₀).eval x (.inr (i,g,j))) =
      scalarArgs S L (x ∘ A₀.history) (x ∘ A₀.binding) off box ((roster a S L).get i) g := by
  rcases g with b | field
  · simp only [source,selectPin,Frame.select_eval,Frame.withInput_eval_inr,sites_bits S L A₀ hd ht room croom x old last,Sum.elim_inr,scalarArgs]
    cases siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i) with
    | none => exact zero_value
    | some s => exact starts s b
  · simp only [source,selectPin,Frame.select_eval,Frame.withInput_eval_inl]
    rcases (roster a S L).get i with j | _ | r | u
    · simp [scalarArgs,scalarPin,hz,zero_value]
    · simp [scalarArgs,scalarPin,hz,zero_value]
    · exact one_value A₀.history A₀.zero S hs x hz r field
    · exact one_value A₀.binding A₀.zero L hl x hz u field

theorem source_field (e : E) (j : Fin w) : (F₀).eval x (.inl (.inr (.inl (e,j)))) = x (A₀.field (e,j)) := by
  simp [source,selectPin]

theorem source_valid : (F₀).eval x (.inl (.inr (.inr ()))) = x A₀.valid := by
  simp [source,selectPin]

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalHistoryFields.lean
section

/-! # Routing fields on the selected public profile of the enriched machine

The terminal geometry pass reads the verified history once. It appends the
finite cell-catalog lookup and the auxiliary-size pass on the same saved
word vector. Stable grouped exterior pointers are fixed by the original
bottom rows' rectangular offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing VPVNP.VerifierNetwork TerminalCells Packing.Inherited.WorkWords
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {tiles pw start T w C b : ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {iw : ℕ → ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start}

local notation "Bgood" => Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=fun _ : Fin tiles => pw) budget
local notation "G" => Guess S start iw
local notation "W" => Boundary.Pins S start shape w T
variable (M : Machine deep (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=fun _ : Fin tiles => pw) budget) V iw) (leaf : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=fun _ : Fin tiles => pw) budget) 0)
    {σ : Type} [Fintype σ] (bottom : Frame σ (Boundary.Pins S start shape w 0))
    (x : σ → Bool) (base : bottom.eval x = leaf.val.words)
local notation "leaves" => repeatLeaf (fan S) leaf T
local notation "tree" => repeatLeaf (fan S) bottom T
variable {τ : Type} [Fintype τ]
local notation "Γ" => τ ⊕ Boundary.Pins S start shape w T
local notation "routePins" => Frame.initial (Sum.inr : W → Γ)

include base in
/-- At every native accepted profile, this single fixed frame emits the true
pre-sewing physical fields on the history's own terminal layout. The two
side inputs describe the retained original names and the exact cumulative
staging widths in that same stored history. -/
theorem checked_fields (number : (Cube D → Deck (depth S start T+1)) ≃ Fin C)
    (vf : (shape T).sites ≤ 2^w) (cf : C ≤ 2^b) (width : pw < 2^w)
    (offset : Fin ((fan S)^T) → ℕ) (raw : τ → Bool) (aux : Frame Γ (Fin (shape T).sites × Fin w))
    (q : (M.system.histories T le_rfl leaves).Index) (g : Slot (fan S) G T → Bool)
    (selected : g = encode M.codec T le_rfl leaves q) :
    let s := (state (S:=M.system) T le_rfl leaves q).val
    let N := flattenPack T s.pack
    let y := Sum.elim raw (output M.steps T le_rfl tree x g)
    let F := TerminalCells.fields (Move:=allowedMoves (Cube D) S.budget) (q:=Fintype.card (Cube D))
      (d:=depth S start T) (E:=(shape T).edges) vf cf (groupRow (tiles:=tiles) offset) (fun _ => pw)
    let f := boundFrame (factorEnum D) number cf routePins aux
    (∀ z : Fin ((fan S)^T) × Fin tiles, offset z.1+z.2.val = (s.rows.site (N.layout.attach z)).val) →
    ∀ size : N.layout.Site → ℕ, Covers s.rows.site size aux y →
      flag M.steps T le_rfl tree x g = true ∧
      Packing.CellAddressPhysical.Represents N.layout (fun v => number (reduceMove (depth S start T) (s.route.origin v)))
        size s.rows.site s.rows.edge finProdFinEquiv.toEmbedding F (f.eval y) := by
  intro s N y F f host size covered
  have h := checked_routes M leaf bottom x base q g selected
  have eq : (routePins).eval y = output M.steps T le_rfl tree x g := by funext i; simp [y]
  refine ⟨h.1,route_represents (factorEnum D) number N s.route.flatten s.rows.flatten s.dummy
    finProdFinEquiv.toEmbedding vf cf (groupRow offset) (fun _ => pw)
    (fun z => (groupRow_pair offset z).trans (host z)) (fun _ => rfl) (fun _ => width) ?_
    routePins aux y (eq.symm ▸ h.2) size covered.live covered.hole⟩
  exact fun i hi => (hi ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

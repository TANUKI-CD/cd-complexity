-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeLabelNetworkRun
import OAI.Computability.BorderVNP.TransmissionStartupArena
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.TeamLocalClockStartupExact
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.CrossingJunctionCost
import OAI.Computability.BorderVNP.ResidueEntryReaderExtension
import OAI.Computability.BorderVNP.CubeGroupChargeBounds
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.CubeISARowAccumDecoder
import OAI.Computability.BorderVNP.ShortenPublicPopulationJoint
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
import OAI.Computability.BorderVNP.CubeTeamOwnedGeometryWords
import OAI.Computability.BorderVNP.CubeISAHeaderDecodeReadout
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.DiagonalPayloadBound
import OAI.Computability.BorderVNP.CrossingCellBox
import OAI.Computability.BorderVNP.BranchChartIndependent
import OAI.Computability.BorderVNP.DiagonalTallyOperandRead

-- OAI/Computability/BorderVNP/TransmissionJointHeaderBoot.lean
section

/-! # Copying the canonical common header after the complete physical packet startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Routing RoutingISA RoutingISA.Pins ProcessorSlots

/-- The installed packet and complete common header at the branch instruction. -/
structure BootHeaderState {w d : ℕ} {L : Pins.Layout} (F : ProcessorFields L) (f : BroadcastFrame)
    (A : AdviceLayout) (p : ReferencePacket w d) (pub : Arg → Word w) (bits : List Bool)
    (s : Bank w) (mem : Memory w) : Prop where
  /-- All words of the original signed processor inputs survive the copy. -/
  input : F.ContainsInput mem
  /-- The ordinary boot frame retains its scalar operands. -/
  frame : PacketFrame L f A p.entry.length w (readings pub) (readings mem)
  /-- All 31 ordinary frame values, including caller-supplied cable, slot and cell fields. -/
  core (i : Fin 31) : mem ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))
  /-- The packed decoder's 81 extended frame values survive. -/
  extension (i : Fin 81) : mem ((pub 0).val+31+i.val) = p.extension i
  /-- The residue entry certificate remains at its packed source. -/
  entry : DiagonalTallyBits.WordsAt mem A.dst (p.entry.map wordBits)
  /-- Every true reference bit is still available in the advised array. -/
  reference (i : Fin d) : mem (L.starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat
  /-- One physical word per bit of the actual canonical common header. -/
  header : FlatAt mem f.dst bits
  /-- Physical geometry and reference partner are available to the branch selector. -/
  registers : f.Stable (readings s)

/-- The actual executed instruction prefix before selecting either signed branch. -/
def bootHeader : Code := .seq Evaluator.unitStartup readBroadcast

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 3500 in
/-- Execute the packet startup on an arbitrary physical wire assignment carrying the common header. -/
theorem packet_header_runCommonWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (wire : Exterior R r link → Bool) (common : ∀ b, (L.exteriorEquiv wire).broadcast b = headerBits bits length)
    (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let ext := wire
    let loc := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u L.header dst
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame loc f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    (pub 0).val+112 ≤ dst → (A.dst+p.bits.length ≤ dst ∨ dst+L.header ≤ A.dst) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ BootHeaderState F f A p pub bits t mt := by
  intro G ext loc F f p initial scalar room advice extended off cap star frameBefore apart
  have hw : 0 < w := by
    by_contra! hz
    have h := extended.frameBound
    simp [show w = 0 by omega] at h
  obtain ⟨bs,b,mb,boot,bc,_,input,frame,extension,entry,ref,core⟩ :=
    jointPacket_run_coreWith physical P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A
      scalar room advice extended off cap star
  obtain ⟨cs,z,mz,copy,cc,stable,stored,values⟩ :=
    native_copy L G u pin ext bits length common
      ibase hbase starbase dst pub mac b mb hw input frame.broadcast room
  change readings mz = f.copied (readings mb) L.header at stored
  have kept (addr : ℕ) (away : addr < dst ∨ dst+L.header ≤ addr) : mz addr = mb addr := by
    apply Fin.ext
    have value := congrFun stored addr
    change readings mz addr = (if dst ≤ addr ∧ addr-dst < L.header then _ else readings mb addr) at value
    change readings mz addr = readings mb addr
    simpa only [ite_eq_right (show ¬ (dst ≤ addr ∧ addr-dst < L.header) by omega)] using value
  have packetWord (addr : ℕ) (lo : A.dst ≤ addr) (hi : addr < A.dst+p.bits.length) :
      mz addr = mb addr := kept addr (by omega)
  have inputRoom : F.header.length ≤ (pub 0).val := by
    rw [F.header_length, scalar.input_extent]
    exact room.input
  have run : Runs pub mac bootHeader s initial (bs++cs) z mz := boot.seq copy
  refine ⟨_,_,_,run,(RAMBuckets.cost_append ..).trans_le (Nat.add_le_add bc cc),
    run.unsigned_events (by decide),?_,?_,?_,?_,?_,?_,flatAt_of_values hw mz dst bits values,stable⟩
  · intro j hj
    exact (kept j (.inl (by omega))).trans (input j hj)
  · apply frame.congr
    intro i hi
    exact congrArg Fin.val (kept ((pub 0).val+i) (.inl (by omega)))
  · intro i
    exact (kept ((pub 0).val+i.val) (.inl (by have := i.isLt; omega))).trans (core i)
  · intro i
    exact (kept ((pub 0).val+31+i.val) (.inl (by omega))).trans (extension i)
  · apply DiagonalTallyBits.words_congr mb mz A.dst w _ entry
    · intro v hv
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
      exact length_wordBits x
    · intro addr lo hi
      have bound : p.entry.length*w ≤ p.bits.length := by
        rw [p.bits_length,ReferencePacket.offset,Nat.mul_comm w (p.entry.length+81),Nat.add_mul]
        omega
      rw [List.length_map] at hi
      exact packetWord addr lo (hi.trans_le (Nat.add_le_add_left bound _))
  · intro i
    change mz (starbase+i.val) = _
    rw [packetWord _ (by omega) (by rw [p.bits_length]; omega)]
    exact ref i

/-- The signed site starts from the genuine time-zero RAM of the canonical exterior
assignment, boots the scalar frame, gathers the advised packet, installs its extended
frame and reads the full broadcast from the real partner blocks. -/
theorem packet_header_runWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let ext := exterior L bits length payload
    let loc := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u L.header dst
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame loc f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    (pub 0).val+112 ≤ dst → (A.dst+p.bits.length ≤ dst ∨ dst+L.header ≤ A.dst) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ BootHeaderState F f A p pub bits t mt := by
  exact packet_header_runCommonWith physical P S pack link n e fit u pin L bits length
    (exterior L bits length payload) (exterior_header L bits length payload)
    ibase hbase starbase dst pub mac s A

/-- The ordinary signed processor instance of the physical packet header result. -/
theorem packet_header_run (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let ext := exterior L bits length payload
    let loc := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u L.header dst
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame loc f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    (pub 0).val+112 ≤ dst → (A.dst+p.bits.length ≤ dst ∨ dst+L.header ≤ A.dst) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ BootHeaderState F f A p pub bits t mt :=
  packet_header_runWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin L bits length payload
    ibase hbase starbase dst pub mac s A

-- The two unused allocated_packet_header variants are omitted from this import.

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryPreparedInput.lean
section

/-! # Geometry input survives the substituted-index choices at evaluation startup

The pin stage writes the substituted-index interval and the live copy on the lead team. The
geometry evaluator reads the original processor fields, the common copied header and the boot
frame. Separation of those three intervals preserves the geometry input for every guessed index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader

/-- The boot state words read by the geometry evaluator, independent of transient registers. -/
structure ProfileOperands {w d : ℕ} {L : Pins.Layout} (P : Pins.ProcessorFields L) (f : BroadcastFrame)
    (A : AdviceLayout) (rp : ReferencePacket w d) (pub : Arg → Word w) (bits : List Bool) (mem : Memory w) : Prop where
  /-- Original time-zero words on the physical processor tapes. -/
  input : P.ContainsInput mem
  /-- Ordinary scalar frame supplying the broadcast dimensions. -/
  frame : PacketFrame L f A rp.entry.length w (readings pub) (readings mem)
  /-- Extension fields decoded from the reader's actual reference packet. -/
  extension : ∀ i : Fin 81, mem ((pub 0).val+31+i.val) = rp.extension i
  /-- The common exterior header copied word by word. -/
  header : FlatAt mem f.dst bits

/-- The ordinary boot and broadcast-copy postcondition supplies exactly these inputs. -/
theorem ProfileOperands.from_boot {w d : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L} {f A rp pub bits bank mem}
    (h : BootHeaderState (w := w) (d := d) P f A rp pub bits bank mem) : ProfileOperands P f A rp pub bits mem :=
  ⟨h.input,h.frame,h.extension,h.header⟩

/-- A physical interval is disjoint from the two writable pin banks. The live-copy bank
needs only the number of genuine pin positions, even if a literal has unused positions. -/
def PinClear (L : Pins.Layout) (start count : ℕ) : Prop :=
  (start+count ≤ L.ibase ∨ L.ibase+L.count ≤ start) ∧
    (start+count ≤ L.hbase ∨ L.hbase+L.width ≤ start)

private theorem PinClear.read {w : ℕ} {L : Pins.Layout} {start count : ℕ} (clear : PinClear L start count)
    (guess : ℕ → Bool) (m : Memory w) (i : ℕ) (hi : i < count) :
    Pins.preparedMemory L guess m L.count (start+i) = m (start+i) := by
  apply Pins.preparedMemory_other
  · intro x hx; obtain ⟨ha,_⟩ := clear; omega
  · intro x _ active; have hwidth := active.2; obtain ⟨_,hb⟩ := clear; omega

/-- Every possible true pin assignment produces the same profile, advice and geometry
operands on the real post-preparation memory. -/
theorem ProfileOperands.prepared {w d : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L}
    {f A} {rp : ReferencePacket w d} {pub bits mem} (h : ProfileOperands P f A rp pub bits mem)
    (guess : ℕ → Bool) (input : PinClear L 0 P.header.length) (frame : PinClear L (pub 0).val 112)
    (header : PinClear L f.dst bits.length) : ProfileOperands P f A rp pub bits (Pins.preparedMemory L guess mem L.count) := by
  refine ⟨fun a ha => ?_,h.frame.congr (fun i hi => ?_),fun i => ?_,fun i => ?_⟩
  · have eq := input.read guess mem a ha
    rw [Nat.zero_add] at eq
    exact eq.trans (h.input a ha)
  · exact congrArg Fin.val (frame.read guess mem i (by omega))
  · simpa only [Nat.add_assoc] using (frame.read guess mem (31+i.val) (by have := i.isLt; omega)).trans
      (by simpa only [Nat.add_assoc] using h.extension i)
  · exact (header.read guess mem i i.isLt).trans (h.header i)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProfileArena.lean
section

/-! # Contiguous wide startup allocation for the finite-field history reader

The finite bootstrap copies the entire serialized preamble and its 81 extension words.
One processor can hold multiple copied bits. The pin banks follow the copied exterior
header and the guarded history interpreter starts above both banks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.ProfileArena

open VPVNP BurstRAM TeamContraction ProcessorSlots Routing RoutingISA RoutingISA.Pins
open GeometryAdvice PackedHistoryCircuit

variable {R r t d link inner n W : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)

/-- Physical layout of the input, scalar frame, wide dense copy, common header and pin banks. -/
def arena (pre : List (Word W)) : StartupArena :=
  ⟨R+1,r,G.program.length+t,link,L.header,(pre.length+81)*W⟩

/-- Bootstrap stripe descriptor pointing into the dense copy immediately after the frame. -/
def advice (A : StartupArena) (start : ℕ) : AdviceLayout := ⟨start,A.copied,A.dense⟩

variable (pre : List (Word W)) (ext : Fin 81 → Word W) (ref : Fin d → Bool)
local notation "A" => arena G L pre
local notation "lit" => G.program.length+t

/-- The exact scalar tuple read by the finite field program. The finite reference base
is the start of the preamble. -/
def operands (start : ℕ) (u : Fin (R+1)) : PacketOperands :=
  operandsAtSite G u (A).ibase (A).hbase (A).dense (A).frame L.header (A).broadcastBase
    (advice A start) (⟨pre,ext,ref⟩ : ReferencePacket W d)

/-- Static checks for the physical boot, copied profile, and pin sweep. -/
structure Placed (B : PacketOperands) (reserve stop : ℕ) : Prop where
  scalar : B.Fits W
  broadcast : B.broadcast.Fits W B.frameBase
  count : B.advice.count = (pre.length+81)*W
  bootRoom : B.advice.offset + FiniteBoot.width B.advice.count r ≤ B.layout.literal
  extension : ExtendedFrame.Fits W B.frameBase B.advice.dst pre.length
  frameEnd : B.frameBase+112 ≤ B.broadcastBase
  profileEnd : B.broadcastBase+1+reserve ≤ (A).next
  stopFits : stop < 2^W
  inputClear : PinClear B.layout 0 (B.layout.processors*B.layout.stride)
  frameClear : PinClear B.layout B.frameBase 112
  headerClear : PinClear B.layout B.broadcastBase B.header
  pinWidth : B.layout.width ≤ B.layout.count
  loopFit : LoopFits W B.layout

set_option maxRecDepth 3000 in
/-- All addresses and scalar operands follow from a single upper address ceiling.
The bound on the bootstrap copy is its rounded width in the real literal. -/
theorem placed (start reserve stop : ℕ) (u : Fin (R+1)) (header : 1+reserve ≤ L.header)
    (boot : start+FiniteBoot.width (A).copied r ≤ lit) (pins : d ≤ r*lit)
    (below : (A).next ≤ stop) (ceiling : stop < 2^W) :
    Placed G L pre (operands G L pre ext ref start u) reserve stop := by
  let B := operands G L pre ext ref start u
  have three := L.three
  let edge : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have blockFit : L.header ≤ link*r := by have := L.fits edge; rw [Nat.mul_comm]; omega
  have positive : 0<L.header := by omega
  have procs : 0<r := Nat.pos_of_mul_pos_left (positive.trans_le blockFit)
  have peers : 0<link := Nat.pos_of_mul_pos_right (positive.trans_le blockFit)
  have litPos : 0<lit := by have : 0 < FiniteBoot.width (A).copied r := Nat.zero_lt_succ _; omega
  have large : (A).frame+112+(A).copied+L.header+2*(A).count < 2^W := by
    have last := below.trans_lt ceiling
    change (A).frame+112+(A).copied+L.header+(A).count+(A).count < 2^W at last
    omega
  have wordPos : 0<W := by
    by_contra! hz
    have zero : W=0 := by omega
    have wall : 112 < 2^W := by omega
    rw [zero,pow_zero] at wall
    omega
  have copied : (A).copied = (pre.length+81)*W := rfl
  have entries : pre.length ≤ (A).copied := copied ▸ (Nat.le_add_right pre.length 81).trans (Nat.le_mul_of_pos_right _ wordPos)
  have stride : B.layout.stride = (A).stride := by change lit+R*link+lit = 2*lit+((R+1)-1)*link; simp; omega
  have frame : B.layout.processors*B.layout.stride = (A).frame := by rw [stride]; rfl
  have strideLe : (A).stride ≤ (A).frame := Nat.le_mul_of_pos_left _ procs
  have litLe : lit ≤ (A).stride := by change lit ≤ 2*lit+((R+1)-1)*link; omega
  have teamLe : R+1 ≤ (A).stride := by
    have := Nat.le_mul_of_pos_right R peers
    change R+1 ≤ 2*lit+((R+1)-1)*link; simp; omega
  have linkLe : link ≤ (A).stride := by
    have := Nat.le_mul_of_pos_left link (by omega : 0<R)
    change link ≤ 2*lit+((R+1)-1)*link; simp; omega
  have processors : r ≤ (A).count := Nat.le_mul_of_pos_right _ litPos
  have pin : d ≤ (A).count := pins
  have ib : (A).ibase = (A).frame+112+(A).copied+L.header := rfl
  have hb : (A).hbase = (A).ibase+(A).count := rfl
  have next : (A).next = (A).hbase+(A).count := rfl
  have broad : (A).broadcastBase = (A).frame+112+(A).copied := rfl
  change Placed G L pre B reserve stop
  refine ⟨?_,?_,rfl,boot,?_,?_,?_,ceiling,?_,?_,?_,pin,?_⟩
  · intro x hx
    change x ∈ [(A).frame,u.val,R+1,r,lit,link,L.header,(A).ibase,(A).hbase,d,(A).dense,(A).broadcastBase,
      start,(A).copied,(A).dense,pre.length,W] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have own := u.isLt
    have hw : W<2^W := Nat.lt_two_pow_self
    have dense : (A).dense=(A).frame+112 := rfl
    rcases hx with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst x <;> omega
  · exact ⟨three,u.isLt,procs,peers,positive,blockFit,le_rfl,
      by change (A).frame+31 ≤ (A).broadcastBase; omega,
      by change (A).broadcastBase+L.header < 2^W; omega⟩
  · refine ⟨by change (A).frame+112 < 2^W; omega,le_rfl,?_⟩
    change (A).frame+112+pre.length*W+81*W < 2^W
    have : pre.length*W+81*W=(A).copied := by rw [copied,Nat.add_mul]
    omega
  · change (A).frame+112 ≤ (A).broadcastBase; omega
  · change (A).broadcastBase+1+reserve ≤ (A).next; omega
  · unfold PinClear
    rw [frame]
    exact ⟨Or.inl (by change 0+(A).frame ≤ (A).ibase; omega),Or.inl (by change 0+(A).frame ≤ (A).hbase; omega)⟩
  · exact ⟨Or.inl (by change (A).frame+112 ≤ (A).ibase; omega),Or.inl (by change (A).frame+112 ≤ (A).hbase; omega)⟩
  · exact ⟨Or.inl (by change (A).broadcastBase+L.header ≤ (A).ibase; omega),
      Or.inl (by change (A).broadcastBase+L.header ≤ (A).hbase; omega)⟩
  · refine ⟨litPos,fun i hi => (livePinAddress_lt B.layout hi).trans_le ?_,?_,?_⟩
    · rw [frame]; omega
    · intro i hi; change i<(A).count at hi; change (A).ibase+i < 2^W; omega
    · intro i hi _; change i<(A).count at hi; change (A).hbase+i < 2^W; omega

/-- The two actual serialized stripes and the data half-tail occupy disjoint ranges in
the field literal. The geometry width uses the true packet bit count. -/
theorem stripes (D : Packing.Directory.Layout) (start free reserve k o b : ℕ) (u : Fin (R+1))
    (hr : 1≤r) (size : start+free=D.literal) (litEq : D.literal=lit)
    (boot : start+FiniteBoot.width (A).copied r ≤ lit/4)
    (geometry : lit/4+GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve k o b*W) r ≤ lit-lit/2) :
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve k o b*W) r
    let f := (operands G L pre ext ref start u).broadcast
    JointRoom D start free (FiniteBoot.bootStripe (advice A start) f (pre.length+81))
      (Allocation.stripe (A).next reserve k o b (lit/4) ell) ∧
      0<ell ∧ lit/4+ell≤lit ∧ GeometryOutput.packetCount reserve k o b*W ≤ r*ell := by
  intro ell f
  refine ⟨⟨size,le_rfl,boot,?_⟩,Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..),?_,
    GeometryAdviceRate.stripe_capacity _ hr⟩
  · rw [litEq]; exact geometry
  · exact geometry.trans (Nat.sub_le ..)

end FiniteDiagonal.ProfileArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderInstallExtension.lean
section

/-! # Pinned operands for the cube's secondary-header constructor

The additional three scalar words in the ordinary 81-word extension hold
the block count, the length of the geometry profile, and the physical
declaration cap. The cube uses its existing alphabet, dimension, block
width and header-pointer words. The geometry reader installs its own
disjoint fields on the same extension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM DiagonalResidueRAM TeamContraction.JointHeader
open TeamContraction.ProcessorSlots

/-- Scalar values used by the secondary header bootstrap, indexed by their
absolute primary frame field. -/
def operand (header d a bc blocks profile cap field : ℕ) : Option ℕ :=
  match field with
  | 59 => some d
  | 60 => some a
  | 61 => some bc
  | 63 => some header
  | 109 => some blocks
  | 110 => some profile
  | 111 => some cap
  | _ => none

/-- Fill the seven cube scalar fields, retaining all other physical operands
including the power table in field 62. -/
def pinFields {w : ℕ} (old : Fin 81 → Word w) (header d a bc blocks profile cap : ℕ)
    (j : Fin 81) : Word w :=
  match operand header d a bc blocks profile cap (j.val+31) with
  | some v => word w v
  | none => old j

/-- All other extension slots, including the power table and placement arrays,
retain the values supplied by the caller. -/
theorem pinFields_other {w : ℕ} (old : Fin 81 → Word w) (header d a bc blocks profile cap : ℕ)
    (j : Fin 81) (outside : j.val+31 ∉ [59,60,61,63,109,110,111]) :
    pinFields old header d a bc blocks profile cap j = old j := by
  have h : operand header d a bc blocks profile cap (j.val+31) = none := by
    unfold operand
    split <;> simp_all
  simp [pinFields,h]

/-- Put the secondary header immediately after the geometry allocation and
fill both parts of the actual processor's extended frame. -/
def jointFields {w : ℕ} (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (d n blocks b h s : ℕ) : Fin 81 → Word w :=
  GeometryAdvice.Allocation.fields
    (pinFields old (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s))
    fresh profile gates outputs width off ell

/-- Any resident copy of the chosen joint extension supplies the prescribed cube scalars. -/
theorem resident_operand_at {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    {field value : ℕ}
    (installed : ∀ j : Fin 81, 31+j.val=field → m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value := by
  have hfield : field ∈ [59,60,61,63,109,110,111] := by
    unfold operand at chosen
    split at chosen <;> simp_all
  have fieldBounds : 31 ≤ field ∧ field ≤ 111 := by simp at hfield; omega
  let j : Fin 81 := ⟨field-31,by omega⟩
  have e : j.val+31 = field := by dsimp [j]; omega
  have hgeo : j.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108] := by
    simp [e] at hfield ⊢
    omega
  have raw := installed j (by omega)
  unfold jointFields at raw
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ j hgeo] at raw
  simp only [pinFields,e,chosen] at raw
  have eqn : (pub 0).val+31+j.val = (pub 0).val+field := by omega
  rw [eqn] at raw
  exact (congrArg Fin.val raw).trans (word_val w value fit)

/-- Read from a complete freshly installed extension. -/
theorem resident_operand {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    {field value : ℕ} (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value :=
  resident_operand_at pub m old fresh profile gates outputs width off ell d n blocks b h s (fun j _ => installed j) chosen fit

/-- Readback of any pinned cube scalar from the real processor startup,
after the residue, reference and geometry extensions have been jointly installed. -/
theorem boot_operand {w D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {p : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {reg : Bank w} {m : Memory w}
    (boot : BootHeaderState F f A p pub bits reg m)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (pins : p.extension = jointFields old fresh profile gates outputs width off ell d n blocks b h s)
    {field value : ℕ} (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value := by
  exact resident_operand pub m old fresh profile gates outputs width off ell d n blocks b h s
    (fun j => (boot.extension j).trans (congrFun pins j)) chosen fit

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderInstallBoot.lean
section

/-! # Physical cube-header inputs at the end of the booted geometry allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM TeamContraction.JointHeader TeamContraction.ProcessorSlots

/-- Place the cube's secondary header after every geometry gate, gathered
output, deinterleaved bit, and packed program word. -/
def geometryInputs (fresh profile gates outputs width w d n blocks b h s : ℕ) : Inputs :=
  ⟨GeometryAdvice.Allocation.stop fresh profile gates outputs width w, d, n+1, blocks,
    profile, Cube.Physical.declarationCap n d blocks b h s⟩

/-- The loaded constructor state from the jointly placed 81-word extension. -/
theorem resident_inputs {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    {selectorBits : ℕ} (room : (geometryInputs fresh profile gates outputs width w d n blocks b h s).Fits
      w n selectorBits (pub 0).val)
    (profileFit : profile < 2^w) (blockFit : h*b < 2^w) :
    (geometryInputs fresh profile gates outputs width w d n blocks b h s).Loaded (readings pub) (readings m) ∧
    frameField (readings pub) (readings m) 61 = h*b := by
  let l := geometryInputs fresh profile gates outputs width w d n blocks b h s
  have h0 : l.header < 2^w := by have := room.bank; dsimp only [Inputs.packetBase] at this; exact (by dsimp [l]; omega)
  have hD : d < 2^w := by
    have hs : d*d < 2^w := room.square
    by_cases hd : d = 0
    · simp [hd]
    · exact (Nat.le_mul_of_pos_right d (Nat.zero_lt_of_ne_zero hd)).trans_lt hs
  have ha : n+1 < 2^w := by
    have ha := room.bank
    dsimp [Inputs.packetBase,geometryInputs] at ha
    omega
  have hb : blocks < 2^w := by
    have hh : 2*blocks*max 1 (d.choose 2^n) < 2^w := room.packets
    have := Nat.le_mul_of_pos_right (2*blocks) (show 0 < max 1 (d.choose 2^n) by omega)
    omega
  have hc : Cube.Physical.declarationCap n d blocks b h s < 2^w := Nat.lt_of_succ_lt room.cap
  have take (field value : ℕ) := resident_operand pub m old fresh profile gates outputs width off ell d n blocks b h s installed (field := field) (value := value)
  constructor
  · exact ⟨take 63 _ rfl h0, take 59 _ rfl hD,
      take 60 _ rfl ha,take 109 _ rfl hb,
      take 110 _ rfl profileFit,take 111 _ rfl hc⟩
  · exact take 61 _ rfl blockFit

/-- All six native constructor inputs, and the physical scalar-block width,
come from the actual pin-decoded processor extension. -/
theorem boot_inputs {w D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {p : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {reg : Bank w} {m : Memory w}
    (boot : BootHeaderState F f A p pub bits reg m)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (pins : p.extension = jointFields old fresh profile gates outputs width off ell d n blocks b h s)
    {selectorBits : ℕ} (room : (geometryInputs fresh profile gates outputs width w d n blocks b h s).Fits
      w n selectorBits (pub 0).val)
    (profileFit : profile < 2^w) (blockFit : h*b < 2^w) :
    (geometryInputs fresh profile gates outputs width w d n blocks b h s).Loaded (readings pub) (readings m) ∧
    frameField (readings pub) (readings m) 61 = h*b := by
  exact resident_inputs pub m old fresh profile gates outputs width off ell d n blocks b h s
    (fun j => (boot.extension j).trans (congrFun pins j)) room profileFit blockFit

/-- The initialized shared-list prefix is the exact physical selector count
for a distinct symbol row. -/
theorem geometry_selector_length (fresh profile gates outputs width w d n blocks b h s K : ℕ)
    (i : Fin (n+1)) (pair : Cube.Symbols d) :
    (geometryInputs fresh profile gates outputs width w d n blocks b h s).volume n
      (VPVNP.MotifWidths.selectorBits K (Fintype.card (Cube.Edge (n+1))) h) =
    Cube.Physical.rowSelectorBits n d blocks K h i (Sym2.mk pair.val.1 pair.val.2) :=
  (Cube.Physical.Owned.strict_rowSelectorBits K h i pair).symm

/-- The full packet bank and its end sentinel lie beyond both square row
arrays and the directional totals. -/
def bankStop (l : Inputs) (n bankWidth : ℕ) : ℕ :=
  l.packetBase + (l.d*l.d)^(n+1)*2*l.blocks*bankWidth

/-- All global packet-bank blocks use addresses in this one fixed allocation. -/
theorem bankAt_room (l : Inputs) {n w bankWidth : ℕ} (i : Fin (n+1)) (pair : Cube.Symbols l.d)
    (t : Fin (Cube.Physical.Owned.packetTrials n l.d l.blocks)) (positive : 0 < bankWidth)
    (room : bankStop l n bankWidth ≤ 2^w) :
    l.packetBase + Cube.Physical.Owned.trialPacketIndex l.d ((l.d*l.d)^i.val) l.blocks
      pair.val.1.val pair.val.2.val t.val * bankWidth < 2^w :=
  Cube.Physical.Owned.trialPacketBase_lt i pair t positive room

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryGeometryInput.lean
section

/-! # Geometry operands obtained from the booted site and the copied physical header

The public queries begin immediately after the mode bit. The circuit program comes from the
second literal stripe, and the remaining operand words come from the extension of the chosen
reader packet. This connects the actual startup memory to the multi-output circuit evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

/-- Physical word addresses of the varying public profile pins. -/
def profileSources (f : BroadcastFrame) {reserve : ℕ} (i : Fin reserve) := f.dst+1+i.val

private theorem installed_resident {w : ℕ} (m : Memory w) (base : ℕ) (fs : Fin 81 → Word w)
    (fields : ∀ i, m (base+31+i.val) = fs i) : ExtendedFrame.installed m base fs = m := by
  funext addr
  by_cases h : base+31 ≤ addr ∧ addr < base+112
  · let i : Fin 81 := ⟨addr-(base+31),by omega⟩
    have eq : base+31+i.val = addr := by dsimp [i]; omega
    rw [← eq,ExtendedFrame.installed_at,fields]
  · exact ExtendedFrame.installed_outside m base fs addr (by omega)

/-- The ordinary boot layout and the public stripe reader use the same physical processor
count, literal width, and distance between successive processors. -/
theorem packet_dimensions {L : Pins.Layout} {f : BroadcastFrame} {A : AdviceLayout} {k w : ℕ}
    {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : PacketFrame L f A k w pub mem) :
    L.processors = f.processors ∧ L.literal = f.literal ∧ L.stride = f.stride := by
  obtain ⟨_,teams,procs,literal,link,_,_⟩ := h.broadcast
  refine ⟨h.pins.processors.symm.trans procs,h.pins.literal.symm.trans literal,?_⟩
  rw [Pins.Layout.stride,Pins.Layout.offset,← h.pins.literal,literal,← h.pins.teams,teams,← h.pins.link,link,
    BroadcastFrame.stride]; omega

/-- The copied evaluation prefix and jointly programmed literal supply all the native
geometry inputs on their actual addresses. The geometry can use arbitrary initialized
or uninitialized values in all of its scratch regions. -/
theorem profile_geometry_input {w reserve o b d teams tallyDim : ℕ} {L : Pins.Layout}
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (m : Memory w) (word : Fin reserve → Bool)
    (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (t : Table (Fin reserve ⊕ Fin 0) o b)
    (fresh off ell : ℕ) (old : Fin 81 → Word w) (fit : f.Fits w (pub 0).val) :
    let st := Allocation.stripe fresh reserve t.size o b off ell
    let dest := Allocation.output fresh reserve t.size o b w
    let packed := Allocation.packed fresh reserve t.size o b w
    let src := profileSources (reserve := reserve) f
    let bits := serialized (packet (w := w) fresh packed t src)
    let fs := Allocation.fields old fresh reserve t.size o b off ell
    JointImage D head free boot st bootBits bits strings team P → rp.extension = fs →
    (pub 0).val+112 ≤ f.dst → f.dst+1+reserve ≤ fresh → b ≤ w → 0 < ell →
    off+ell ≤ f.literal → GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell →
    Allocation.stop fresh reserve t.size o b w < 2^w →
    st.Fits f w (pub 0).val ∧ GeometryOutput.Placement pub dest fresh packed st.dense src t ∧
      PhysicalInput pub m f st L P dest fresh packed src t word := by
  intro st dest packed src bits fs image ext past before width positive literal cap room
  have dims := packet_dimensions post.frame
  have clear (i : Fin reserve) : (pub 0).val+112 ≤ src i := by change _ ≤ f.dst+1+i.val; omega
  have srcBefore (i : Fin reserve) : src i < fresh := by have := i.isLt; change f.dst+1+i.val < _; omega
  have frame : (pub 0).val+112 ≤ fresh := by omega
  have stripe := Allocation.stripe_fits pub fresh off ell f t frame positive literal cap room
  have place := Allocation.placement pub fresh t src frame srcBefore width room
  have keep := image.stripe_install_eq false st bits (by simp) positive (by
    dsimp only [bits]; rw [serialized_length,packet_length,dims.1]; exact cap)
  have fields (i : Fin 81) : m ((pub 0).val+31+i.val) = fs i := (post.extension i).trans (congrFun ext i)
  have fixed := installed_resident m (pub 0).val fs fields
  have litword : f.literal < 2^w := post.frame.broadcast.2.2.2.1 ▸ (m ((pub 0).val+3)).isLt
  have read (i : Fin reserve) : m (src i) = wordBit w (word i) :=
    profile_word_at_padded word declarations claims post.header i
  have h := Allocation.physicalInput pub m old fresh off ell f L P src t word dims post.frame.broadcast fit
    srcBefore (fun i => Or.inr (clear i)) read (by omega) (by omega) room
  have input : (st.install P bits).ContainsInput m := keep.symm ▸ post.input
  exact ⟨stripe,place,fixed ▸ h input⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryGeometryExecute.lean
section

/-! # Executing the guarded history and its public row emitter on the real geometry table

The program's active inputs are the profile words delivered by the common header. A returning
trace produces the emitter's actual rows. Every unassigned profile suffix bit and the recursive
validity flag are checked by the gate interpreter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork DiagonalResidueRAM

/-- A successful geometry trace, with its address readback, full clock, untouched lower
memory, and unique sequence of physical choices. -/
structure GeometryReturn {w o : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (m : Memory w) (fresh dest clock : ℕ) (output : Fin o → ℕ)
    (trace : List (TeamRAM.Event w)) (after : Bank w) (result : Memory w) : Prop where
  /-- Full fixed native table execution. -/
  run : Runs pub mac reconstruct bank m trace after result
  /-- True ordinary ticks, including stripe delivery and output-word packing. -/
  time : traceCost trace ≤ clock
  /-- Each output address holds the integer value of the selected frame bits. -/
  words : ∀ i, readings result (dest+i.val) = output i
  /-- All earlier allocated words survive. -/
  preserved : ∀ a < fresh, result a = m a
  /-- Ordinary one-tick events with no local choices and total sign positive. -/
  effects : traceCost trace = trace.length ∧ signedWeight trace = 1 ∧ trace.flatMap TeamRAM.Event.choices = []
  /-- The interpreter's chronological trace and its per-event choice lists are unique. -/
  unique : ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ m bits = some fs ↔
    fs = trace ∧ bits = trace.map TeamRAM.Event.choices

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V]
variable {active reserve o b w : ℕ}

/-- The shared geometry input table, selected once before any profile word is received. -/
noncomputable def geometryTable (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) :=
  GeometryFrameEncoding.compile (exportRows history order fit emit) (profilePins x)

/-- Word array produced by the original row emitter on the true terminal state and all the
physical public pins. -/
noncomputable def emittedWords (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (word : Fin reserve → Bool) (i : Fin o) : ℕ :=
  ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x word)
    (fun v => history.eval (Sum.elim x (readProfile order fit word)) (.inl v))) (i,j))

set_option maxRecDepth 4000 in
/-- Actual public execution iff the active history is valid and all reserved tail words are
zero. The caller's inputs are exactly the boot result and the jointly assigned literal from
its chosen reader site. No populated circuit valuation or decoded table is supplied. -/
theorem checked_geometry_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w)
    (froom : f.Fits w (pub 0).val) :
    let t := geometryTable history order fit emit x
    let st := Allocation.stripe fresh reserve t.size o b off ell
    let packed := Allocation.packed fresh reserve t.size o b w
    let bits := serialized (packet (w := w) fresh packed t (profileSources f))
    let fs := Allocation.fields old fresh reserve t.size o b off ell
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    JointImage D head free boot st bootBits bits strings team P → rp.extension = fs →
    (pub 0).val+112 ≤ f.dst → f.dst+1+reserve ≤ fresh → b ≤ w → 0 < ell →
    off+ell ≤ f.literal → GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell →
    Allocation.stop fresh reserve t.size o b w < 2^w →
      ((∃ es guesses, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ m guesses = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac bank m fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (emittedWords history order fit emit x word) es after result) := by
  intro t st packed bits fs ok im ext hp hs bw hw lit cap room
  let l := Allocation.output fresh reserve t.size o b w
  let src := profileSources (reserve := reserve) f
  let g := exportRows history order fit emit
  let pins := profilePins (reserve := reserve) x
  let val := Sum.elim x word
  obtain ⟨space,place,input⟩ := profile_geometry_input P f A rp pub m word declarations tally extra claims post
    D head free team boot bootBits strings t fresh off ell old froom im ext hp hs bw hw lit cap room
  have result := frame_execute pub mac bank m f st L P l fresh packed src g pins word froom space place input
  rw [show (fun i => (pins i).elim (Sum.elim word Fin.elim0) id) = val from profilePins_eval x word] at result
  have guard := exportRows_valid history order fit emit x word
  refine ⟨result.1.trans guard,fun valid => ?_⟩
  have hv : g.eval val (.inr ()) = true := guard.mpr valid
  obtain ⟨es,after,out,run,time,words,uniq⟩ := result.2 hv
  have passing : GeometryOutput.validBit t (Sum.elim word Fin.elim0) = true :=
    (GeometryOutput.compiled_valid g pins _).trans ((profilePins_eval x word).symm ▸ hv)
  obtain ⟨ds,z,other,run',_,choices,image⟩ := reconstruct_runs pub mac bank m f st L P l fresh packed src t word
    froom space place input passing
  obtain rfl := ((uniq _ ds).mp run'.execute).1
  obtain ⟨_,rfl,rfl⟩ := run.eq_of_shared_events run' (tail := []) (tail' := []) rfl
  have plain := plain_return reconstruct (by decide) run
  refine ⟨_,_,_,run,time,?_,?_,⟨plain.1,plain.2,choices⟩,uniq⟩
  · intro i
    have eq : (fun j => g.eval val (.inl (i,j))) = _ := funext (fun j => exportRows_bit history order fit emit x word (i,j))
    change (out (l.dest+i.val)).val = _
    rw [words i,eq]
    exact word_val w _ ((ParseBatchSort.value_lt _).trans_le (Nat.pow_le_pow_right (by decide) bw))
  · intro addr h
    have below : addr < l.temp ∧ addr < l.dest ∧ addr < packed ∧ addr < st.dense := by
      dsimp [l,packed,st,Allocation.output,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp,Allocation.stripe]; omega
    exact (image.outside addr (Or.inl h) (Or.inl below.2.2.1) (Or.inl below.1) (Or.inl below.2.1)).trans
      (st.image_outside m (Or.inl below.2.2.2))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderInstallGeometry.lean
section

/-! # Installing the cube header after the actual public geometry program

Geometry preserves the primary scalar fields and ends before the secondary
header reservation. The native initializer writes the actual thirteen words
and supplies the exact frame read by the dynamic declaration decoder.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM PackedHistoryCircuit TeamContraction.ProcessorSlots

/-- Decoder layout read from the static cube header and the copied common broadcast. -/
def Inputs.decoder (l : Inputs) (broadcast : ℕ) : HeaderDecode.Layout :=
  ⟨l.header,broadcast+1+l.profile,l.d,l.a,Nat.clog 2 l.a,Nat.clog 2 (l.cap+1),l.cap,
    l.header+13+l.entries,l.header+13+2*l.entries⟩

/-- All addressed frame words for dynamic decoding after static installation.
The grouping coordinate still occupies the initial zero field. -/
theorem Inputs.decoder_at (l : Inputs) (n bits broadcast : ℕ) (p : Arg → ℕ) (mem : ℕ → ℕ)
    (load : l.Loaded p mem) (start : frameField p mem 25 = broadcast)
    (separate : p 0 + 112 ≤ l.header) :
    HeaderDecode.AtFrame (l.decoder broadcast) p (l.image n bits mem) := by
  have frame (k : ℕ) (hk : k < 112) :
      frameField p (l.image n bits mem) k = frameField p mem k := by
    simp [frameField,Inputs.image,show ¬(l.header ≤ p 0+k ∧ p 0+k < l.header+13) by omega]
  have cell (k : ℕ) (hk : k < 13) :
      l.image n bits mem (l.header+k) = l.value n bits k := by
    simp [Inputs.image,hk]
  exact ⟨(frame 63 (by decide)).trans load.header,(frame 59 (by decide)).trans load.d,
    by change frameField p (l.image n bits mem) 25 + 1 + l.image n bits mem (l.header+9) = broadcast+1+l.profile
       rw [frame 25 (by decide),start,cell 9 (by decide)]; rfl,
    cell 1 (by decide),cell 2 (by decide),cell 3 (by decide),cell 4 (by decide),
    cell 10 (by decide),cell 11 (by decide),cell 12 (by decide)⟩

/-- The static initializer follows any real accepted geometry execution. Its
inputs come from the original pinned extension, which the execution preserves.
The resulting memory is the exact header image and satisfies the native
decoder's addressed input contract. -/
theorem install_after_geometry {w D o : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {rp : ReferencePacket w D}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bits : List Bool}
    {original result : Memory w} {r after : Bank w} {fresh dest clock : ℕ}
    {out : Fin o → ℕ} {trace : List (TeamRAM.Event w)}
    (inputs : ProfileOperands P f A rp pub bits original)
    (geometry : GeometryReturn pub mac r original fresh dest clock out trace after result)
    (old : Fin 81 → Word w) (profile gates outputs width off ell d n blocks b h s : ℕ)
    (pins : rp.extension = jointFields old fresh profile gates outputs width off ell d n blocks b h s)
    (frameRoom : (pub 0).val+112 ≤ fresh) (profileFit : profile < 2^w) (blockFit : h*b < 2^w)
    (selectorBits : ℕ) :
    let l := geometryInputs fresh profile gates outputs width w d n blocks b h s
    l.Fits w n selectorBits (pub 0).val →
      BoundedRun pub mac (install n selectorBits) after result (l.cost n selectorBits) (fun z =>
        z.mem = l.image n selectorBits (readings result) ∧
        HeaderDecode.AtFrame (l.decoder f.dst) (readings pub) z.mem) := by
  intro l fit
  have installed (j : Fin 81) : result ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j :=
    (geometry.preserved _ (by have := j.isLt; omega)).trans ((inputs.extension j).trans (congrFun pins j))
  obtain ⟨loaded,_⟩ := resident_inputs pub result old fresh profile gates outputs width off ell d n blocks b h s
    installed fit profileFit blockFit
  have start : frameField (readings pub) (readings result) 25 = f.dst :=
    (congrArg Fin.val (geometry.preserved ((pub 0).val+25) (by omega))).trans inputs.frame.broadcast.2.2.2.2.2.2
  have apart : (pub 0).val+112 ≤ l.header := by
    dsimp [l,geometryInputs,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,
      GeometryAdvice.Allocation.dense,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]
    omega
  apply (install_run pub mac after result l loaded fit).mono le_rfl
  intro z hz
  exact ⟨hz,hz ▸ l.decoder_at n selectorBits f.dst (readings pub) (readings result) loaded start apart⟩

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryPinGeometry.lean
section

/-! # Every substituted pin choice reaches the geometry table with its real copied profile

The native evaluation branch performs its finite pin guess before interpreting the history.
All its returns are indexed by the actual guessed bits. The geometry trace following any such
return is unique if its public history is valid and is absent otherwise.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding VerifierNetwork

/-- The setup words and pointer bounds for the history circuit's actual physical installation.
These depend on the public circuit and fixed allocation, independently of the trial profile. -/
structure ProfileAllocation {reserve o b w d : ℕ} {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (f : BroadcastFrame) (rp : ReferencePacket w d) (pub : Arg → Word w)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (t : Table (Fin reserve ⊕ Fin 0) o b)
    (fresh off ell : ℕ) (old : Fin 81 → Word w) : Prop where
  /-- The input processors hold the actual serialized geometry packet and private site strings. -/
  image : JointImage D head free boot (Allocation.stripe fresh reserve t.size o b off ell) bootBits
    (serialized (packet (w := w) fresh (Allocation.packed fresh reserve t.size o b w) t (profileSources f))) strings team P
  /-- The chosen reference packet carries the physical geometry operands. -/
  extension : rp.extension = Allocation.fields old fresh reserve t.size o b off ell
  /-- Logical broadcast and processor input ranges fit the machine word. -/
  broadcast : f.Fits w (pub 0).val
  /-- The copied header follows all ordinary and extended frame fields. -/
  headerAfter : (pub 0).val+112 ≤ f.dst
  /-- The copied profile finishes before the five geometry working regions. -/
  profileEnd : f.dst+1+reserve ≤ fresh
  /-- An emitted word fits. -/
  width : b ≤ w
  /-- The deinterleaver uses positive width. -/
  positive : 0 < ell
  /-- The physical stripe fits each literal. -/
  literal : off+ell ≤ f.literal
  /-- The serialized geometry packet fits all stripes. -/
  capacity : GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell
  /-- The last allocated geometry word and its sentinel fit. -/
  stop : Allocation.stop fresh reserve t.size o b w < 2^w

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b w : ℕ}

/-- All the native index-guess returns, with the exact geometry acceptance criterion,
complete trace and public words after each one. -/
theorem pin_geometry_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let t := geometryTable history order fit emit x
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ∃ pins : (Fin L.guessWidth → Bool) ≃ Pins.Return pub mac bank m,
    (∀ g, (pins g).val.2.2 = Pins.preparedMemory L (Pins.extendGuess g) m L.count) ∧ ∀ g,
      let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinSetup.slots + 17*L.count+1 ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (emittedWords history order fit emit x word) es after result) := by
  intro t ok alloc ci cf ch width loops
  obtain ⟨dims,lit,stride⟩ := packet_dimensions post.frame
  have ff := alloc.broadcast
  have fs := ff.frame
  have fe := ff.out
  have fn := ff.input
  have nt := ff.three
  have hp := ff.procs
  have hstr : L.stride < 2^w := by rw [stride]; have := Nat.le_mul_of_pos_left f.stride hp; omega
  have ht : 0 < L.teams := by
    have he := post.frame.pins.teams.symm.trans post.frame.broadcast.2.1; omega
  have hc : L.count < 2^w := by
    change L.processors*L.literal < 2^w
    have lb : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
    rw [dims,lit]; exact (Nat.mul_le_mul_left _ lb).trans_lt (by omega)
  obtain ⟨pins,eff⟩ := Pins.preparePins_exact L pub mac m bank post.frame.pins (by change (pub 0).val+24 < _; omega)
    ht hstr hc width loops
  refine ⟨pins,fun g => (eff g).2.2.2.2,fun g => ?_⟩
  have h := eff g
  have copied := post.prepared (Pins.extendGuess g) ci cf ch
  rw [← h.2.2.2.2] at copied
  have run := checked_geometry_runs history order fit emit x P f A rp pub mac (pins g).val.2.1 (pins g).val.2.2
    word declarations tally extra claims copied D head free team boot bootBits strings fresh off ell old alloc.broadcast
    alloc.image alloc.extension alloc.headerAfter alloc.profileEnd alloc.width alloc.positive alloc.literal alloc.capacity alloc.stop
  exact ⟨h.1,h.2.1,run⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryGeometryPaths.lean
section

/-! # Chronological returns of the real pin and profile prefix

On an invalid broadcast the whole prefix has no return. For a valid broadcast every pin choice
has exactly one continuation through the geometry evaluator, with the stated words and time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA GeometryAdvice DiagonalResidueRAM
open RoutingISA.Evaluator

variable {w k o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w}

/-- The complete prefix on the evaluation branch after the common header is selected. -/
def pinGeometry : Code := .seq preparePins reconstruct

private theorem GeometryReturn.eq_return {fresh dest clock : ℕ} {out : Fin o → ℕ} {es after result}
    (h : GeometryReturn pub mac bank mem fresh dest clock out es after result)
    (y : Returns reconstruct pub mac bank mem) : y.val = (es,after,result) := by
  have he : y.val.1 = es := ((h.unique _ _).mp y.property.execute).1
  obtain ⟨_,hr,hm⟩ := y.property.eq_of_shared_events h.run (tail := []) (tail' := []) (by simpa using he)
  exact Prod.ext he (Prod.ext hr hm)

/-- Complete chronological equivalence through the pin-preparation and geometry stages, with
bit choices preserved and the unchanged-lower-memory property measured relative to the pin
memory for the same real private choice. -/
theorem pinGeometry_paths (pins : (Fin k → Bool) ≃ Pins.Return pub mac bank mem)
    (ok : Prop) (fresh dest pinTime clock : ℕ) (out : Fin o → ℕ)
    (steps : ∀ g, let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinTime ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh dest clock out es after result)) :
    (Nonempty (Returns pinGeometry pub mac bank mem) ↔ ok) ∧
      (ok → ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub mac bank mem, ∀ g,
        (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ pinTime+clock ∧
        signedWeight (E g).val.1 = 1 ∧ (∀ i, readings (E g).val.2.2 (dest+i.val) = out i) ∧
        ∀ a < fresh, (E g).val.2.2 a = (pins g).val.2.2 a) := by
  classical
  let split := seqReturnEquiv preparePins reconstruct pub mac bank mem
  have accepted (y : Returns pinGeometry pub mac bank mem) : ok := by
    let z := split.symm y
    let g := pins.symm z.1
    have eq : pins g = z.1 := pins.apply_symm_apply _
    have test := (steps g).2.2.1
    rw [eq] at test
    exact test.mp ⟨z.2.val.1,_,z.2.property.execute⟩
  have build (pass : ok) : ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub mac bank mem, ∀ g,
        (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ pinTime+clock ∧
        signedWeight (E g).val.1 = 1 ∧ (∀ i, readings (E g).val.2.2 (dest+i.val) = out i) ∧
        ∀ a < fresh, (E g).val.2.2 a = (pins g).val.2.2 a := by
    choose es b m h using fun g => (steps g).2.2.2 pass
    let extend (g : Fin k → Bool) : Returns pinGeometry pub mac bank mem :=
      split ⟨pins g,⟨(es g,b g,m g),(h g).run⟩⟩
    have inj : Function.Injective extend := by
      intro g j eq
      apply pins.injective
      exact congrArg Sigma.fst (split.injective eq)
    have sur : Function.Surjective extend := by
      intro y
      obtain ⟨⟨p,y'⟩,rfl⟩ := split.surjective y
      obtain ⟨g,rfl⟩ := pins.surjective p
      exact ⟨g,congrArg (fun u => split ⟨pins g,u⟩) (Subtype.ext ((h g).eq_return y').symm)⟩
    refine ⟨Equiv.ofBijective extend ⟨inj,sur⟩,fun g => ?_⟩
    have effect := (h g).effects
    have pp := Pins.preparePins_positive (pins g).property
    have plus : signedWeight (pins g).val.1 = 1 := by
      apply List.prod_eq_one
      simp only [List.mem_map]
      rintro _ ⟨a,ha,rfl⟩; simp [pp a ha,TeamRAM.Sign.value]
    change ((pins g).val.1++es g).flatMap TeamRAM.Event.choices = _ ∧ traceCost ((pins g).val.1++es g) ≤ _ ∧
      signedWeight ((pins g).val.1++es g) = 1 ∧ _
    rw [List.flatMap_append,(steps g).1,effect.2.2,List.append_nil,show traceCost ((pins g).val.1++es g) = _ from VPVNP.RAMBuckets.cost_append ..]
    refine ⟨rfl,Nat.add_le_add (steps g).2.1 (h g).time,?_,(h g).words,(h g).preserved⟩
    simpa only [signedWeight,List.map_append,List.prod_append,one_mul] using congrArg₂ (·*·) plus effect.2.1
  exact ⟨⟨fun ⟨y⟩ => accepted y,fun pass => ⟨(build pass).choose (fun _ => false)⟩⟩,build⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryGeometryBranch.lean
section

/-! # Native profile acceptance and output for each actual outer pack history

The bounded-state verifier checks the original dependent history index on its reachable
subsystem. The copied word is a bijective code for that index. For this word the native pin
and geometry prefix has exactly one path per substituted-index guess, and its outputs are
computed from a representation of the original terminal pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots JointHeader GeometryAdvice
open VerifierNetwork DiagonalResidueRAM Packing Shortening.Adaptive

/-- Accepted chronological paths and their precise physical geometry outputs. -/
structure ProfilePaths {w o : ℕ} (body : Code) (k : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (mem : Memory w) (ok : Prop) (time dest : ℕ) (words : Fin o → ℕ)
    (resident : (Fin k → Bool) → Memory w → Prop := fun _ _ => True) : Prop where
  /-- All malformed words reject, and all valid words have a returning execution. -/
  passes : Nonempty (Returns body pub mac bank mem) ↔ ok
  /-- For a valid word all histories are indexed by their actual fresh private pin bits. -/
  outputs : ok → ∃ E : (Fin k → Bool) ≃ Returns body pub mac bank mem, ∀ g,
    (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ time ∧
    signedWeight (E g).val.1 = 1 ∧ ∀ i, readings (E g).val.2.2 (dest+i.val) = words i

  /-- The actual terminal memory has the specified resident data for the very same private choice. -/
  memory (z : Returns body pub mac bank mem) (g : Fin k → Bool) :
    z.val.1.flatMap TeamRAM.Event.choices = List.ofFn g → resident g z.val.2.2

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b w : ℕ}

/-- Apply the concrete pin preparation, true joint-input reads and fixed native geometry
table to the actual copied profile word. -/
theorem profile_paths {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let t := geometryTable history order fit emit x
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ProfilePaths pinGeometry L.guessWidth pub mac bank m ok
      ((pinSetup.slots+17*L.count+1)+GeometryAdviceRate.ticks t.size reserve o b w)
      (Allocation.dest fresh reserve t.size o b) (emittedWords history order fit emit x word)
      (fun g after => ∀ i < fresh, after i = Pins.preparedMemory L (Pins.extendGuess g) m L.count i) := by
  intro t ok alloc ci cf ch width loops
  obtain ⟨pins,pinMem,run⟩ := pin_geometry_runs history order fit emit x P f A rp pub mac bank m word declarations tally extra
    claims post D head free team boot bootBits strings fresh off ell old alloc ci cf ch width loops
  obtain ⟨accept,paths⟩ := pinGeometry_paths pins ok fresh (Allocation.dest fresh reserve t.size o b)
    (pinSetup.slots+17*L.count+1) (GeometryAdviceRate.ticks t.size reserve o b w)
    (emittedWords history order fit emit x word) run
  refine ⟨accept,fun valid => ?_,fun z g zg => ?_⟩
  · obtain ⟨E,hE⟩ := paths valid
    exact ⟨E,fun g => ⟨(hE g).1,(hE g).2.1,(hE g).2.2.1,(hE g).2.2.2.1⟩⟩
  · obtain ⟨E,hE⟩ := paths (accept.mp ⟨z⟩)
    obtain ⟨b,rfl⟩ := E.surjective z
    obtain rfl : b = g := List.ofFn_injective ((hE b).1.symm.trans zg)
    exact fun i hi => ((hE b).2.2.2.2 i hi).trans (congrFun (pinMem b) i)

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- Genuine physical pack histories are exactly the public words on which the native table
returns. Its written rows are evaluated on a state representing that history's true pack
and integral routes. The correspondence separates choices even when two final packs agree. -/
theorem bounded_history_paths (epoch : ∀ j, (Fin K → A j) → ProfileSum (A (j+1)))
    (good : ∀ j, A j → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (leaf : {a // good 0 a}) (C : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (rep : Represents A W) (steps : Steps K T W G) (correct : LocalCorrect C (fun j z a => rep j z a.val) steps)
    (bottom : Frame σ (W 0)) (x : σ → Bool) (base : rep 0 (bottom.eval x) leaf.val)
    (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) (fit : broadcastWidth K width T ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ W T) (Fin o × Fin b))
    (body : Code) (k : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (time dest : ℕ) (word : Fin reserve → Bool) {resident : (Fin k → Bool) → Memory w → Prop} :
    let f := compile steps T le_rfl (repeatLeaf K bottom T)
    let ord := broadcastOrder K width order T
    let ok := validProfile ord fit (fun g => f.eval (Sum.elim x g) (.inr ()) = true) word
    let checked := acceptedOuterBounded epoch good closed leaf C rep steps correct bottom x base
    let E := acceptedBroadcastOfEquiv ord fit _ checked
    ProfilePaths body k pub mac bank mem ok time dest (emittedWords f ord fit emit x word) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (E q).val = word) ∧
    ∀ q, (E q).val = word → ∃ z : W T → Bool, rep T z ((packHistory leaf.val epoch T).term q) ∧
      ∃ R : (Fin k → Bool) ≃ Returns body pub mac bank mem, ∀ g,
        (R g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (R g).val.1 ≤ time ∧
        signedWeight (R g).val.1 = 1 ∧ ∀ i : Fin o, readings (R g).val.2.2 (dest+i.val) =
          ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x word) z) (i,j)) := by
  intro f ord ok checked E paths
  have iffWord : ok ↔ ∃! q, (E q).val = word := by
    constructor
    · intro h
      let q := E.symm ⟨word,h⟩
      have eq := congrArg Subtype.val (E.apply_symm_apply ⟨word,h⟩)
      exact ⟨q,eq,fun r hr => E.injective (Subtype.ext (hr.trans eq.symm))⟩
    · rintro ⟨q,h,_⟩
      dsimp only [ok]; rw [← h]; exact (E q).property
  refine ⟨paths.passes.trans iffWord,fun q eq => ?_⟩
  let y := readProfile ord fit word
  let z := output steps T le_rfl (repeatLeaf K bottom T) x y
  have rd : y = (checked q).val := by
    change readProfile ord fit word = _
    rw [← eq]
    exact readProfile_of_broadcast ord fit _ checked q
  have state : rep T z ((packHistory leaf.val epoch T).term q) := by
    dsimp only [z]; rw [rd]; exact acceptedOuterBounded_state epoch good closed leaf C rep steps correct bottom x base q
  have pass : ok := by dsimp only [ok]; rw [← eq]; exact (E q).property
  exact ⟨z,state,paths.outputs pass⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryGeometryRate.lean
section

/-! # The copied profile, its physical row outputs and all five scratch regions

The charged gate list includes the true history circuit, the sparse emitter and the test
of the unused broadcast bits. The same uniform polylogarithmic bound that pays for the
native reader pays for the complete address reservation above the chosen startup arena.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork TeamContraction TeamScales GeometryAdvice GeometryAdviceRate Filter

/-- When native words and output fields are nonempty, four copies of the literal packet bit
length pay for every scratch word from the first gate valuation to the final end sentinel. -/
theorem geometry_stop_packet (fresh u k o b w : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    Allocation.stop fresh u k o b w ≤ fresh + 4*(packetWords k u o b*w) := by
  have outputs : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have copies : packetWords k u o b ≤ packetWords k u o b*w := Nat.le_mul_of_pos_right _ hw
  unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp GeometryOutput.packetCount
  unfold packetWords at copies ⊢; omega

/-- A geometry charge below the rounded physical clock uses at most one further batch of
`r*n` memory addresses, uniformly in the public circuit and number of processors. -/
theorem eventually_geometry_addresses {γ : ℝ} (gap : γ < 1) : ∀ᶠ n : ℕ in atTop,
    ∀ (r fresh k u o b W : ℕ), 1 ≤ b → 1 ≤ W →
    ticks k u o b W+packetWords k u o b*W ≤ r*width n γ →
    Allocation.stop fresh u k o b W ≤ fresh+r*n := by
  filter_upwards [eventually_rpow_gap gap 4] with n bound
  intro r fresh k u o b W hb hw charged
  have floor : (width n γ : ℝ) ≤ (n : ℝ)^γ := Nat.floor_le (by positivity)
  have scale : 4*width n γ ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul,Nat.cast_ofNat,Real.rpow_one] at bound ⊢
    exact (mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ) ≤ 4)).trans bound
  calc
    _ ≤ fresh+4*(packetWords k u o b*W) := geometry_stop_packet fresh u k o b W hb hw
    _ ≤ fresh+4*(r*width n γ) := by omega
    _ = fresh+r*(4*width n γ) := by ring
    _ ≤ _ := by gcongr


/-- Reserve the demand directory before the first geometry valuation. Its half of the
`r*n` allowance and the rounded geometry packet fit in the same native address interval. -/
theorem eventually_reserved_geometry {γ : ℝ} (gap : γ < 1) : ∀ᶠ n : ℕ in atTop,
    ∀ (r base reserve k u o b W : ℕ), 2*reserve ≤ r*n → 1 ≤ b → 1 ≤ W →
    packetWords k u o b*W ≤ r*width n γ → Allocation.stop (base+reserve) u k o b W ≤ base+r*n := by
  filter_upwards [eventually_rpow_gap gap 8] with n bound
  intro r base reserve k u o b W reserved hb hw charge
  have floor : (width n γ : ℝ) ≤ (n : ℝ)^γ := Nat.floor_le (by positivity)
  have scale : 8*width n γ ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul,Nat.cast_ofNat,Real.rpow_one] at bound ⊢
    exact (mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ) ≤ 8)).trans bound
  have half : 8*(packetWords k u o b*W) ≤ r*n := calc
    _ ≤ 8*(r*width n γ) := Nat.mul_le_mul_left _ charge
    _ = r*(8*width n γ) := by ring
    _ ≤ _ := Nat.mul_le_mul_left r scale
  have stop := geometry_stop_packet (base+reserve) u k o b W hb hw
  omega

/-- The actual compiled profile table fits its public stripe and the free memory above
startup, while all interpreted gate, bit and output passes are charged at the 0.95 exponent.
The charge counts the concrete Boolean gates and all physical input and output bits. -/
theorem eventually_profile_geometry (D E : ℕ) {α : ℝ} (hα : (95/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V], ∀ {active reserve o b : ℕ} (r W fresh : ℕ)
      (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
      (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool),
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → 1 ≤ W →
      ((history.size+emit.size+3*(reserve-active)+3+reserve+o*b : ℕ):ℝ) ≤
        A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D → (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      let t := geometryTable history order fit emit x
      let bits := packetWords t.size reserve o b*W
      ticks t.size reserve o b W+bits ≤ r*width n (95/100:ℝ) ∧
      Allocation.stop fresh reserve t.size o b W ≤ fresh+r*n ∧
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
      bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
      literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 := by
  obtain ⟨ω,hω,budget⟩ := eventually_fits D E hα
  refine ⟨ω,hω,fun A B hA hB p args regs => ?_⟩
  filter_upwards [budget A B hA hB p args regs,eventually_geometry_addresses (by norm_num : (95/100:ℝ)<1)] with n pay room
  intro X Y V _ _ _ active reserve o b r W fresh history order fit emit x hr small hb hw size word t bits
  have charge := pay r (history.size+emit.size+3*(reserve-active)+3) t.size reserve o b W hr small hb
    (exportRows_size history order fit emit x) size word
  exact ⟨charge.1,room r fresh t.size reserve o b W hb hw charge.1,charge.2⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPacketTallyBounds.lean
section

/-! # Counting all scalar occurrences on an assigned packet path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped BigOperators Classical

set_option synthInstance.maxSize 1000

variable {n d blocks b h K s D B : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    [Fintype Cell] [DecidableEq Cell] {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {N : Network D P bits} {cell : N.Site → Cell}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (words : PowerWords Team Param Gadget B N tags) (label : Cell → Label (n+1) d)
    (team : Fin d → Team)

omit [Fintype Cell] [DecidableEq Cell] [Fintype Param] in
/-- On any actual path, a cube vertex selects exactly one local table
position. The public owner of this vertex can depend on the entire selector. -/
theorem pathExtra_count_le_one (a : Path N cell n d blocks b h K s)
    (v : Packet n d blocks × Vertex (n+1)) (g : Gadget) :
    (counters (pathExtra (Param := Param) pos a v)).2 g ≤ 1 := by
  let selected := pos v.1 (Cube.Tally.packetEntry D b s (a.2.2.2.1 v.1) v.2 (a.2.2.1 v.1) (a.2.2.2.2 v.1))
  change (Finsupp.single selected (1:ℕ)) g ≤ 1
  classical
  by_cases h : selected = g <;> simp [h]

omit [Fintype Cell] in
/-- Every global scalar multiplicity fits the total expanded host payload
plus one table use for each packet vertex, independent of owner and field. -/
theorem pathTally_count_le {payload : N.Site → ℕ} (ht : PayloadBound tags payload)
    (a : Path N cell n d blocks b h K s) (g : Gadget) :
    (∑ t, (pathTally slot tags x pos words label team a).counts t g) ≤
      (∑ v, payload v) + Fintype.card (Packet n d blocks × Vertex (n+1)) :=
  words.counts_le_payload (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a)
    (pathOwner label team a) ht (pathExtra_count_le_one pos a) g

end Cube.Physical

namespace Diagonal.Tally

open scoped BigOperators Classical

/-- Numbering teams and parameter labels for the entry reader preserves each
scalar's exact total multiplicity. -/
theorem sum_renumber_counts {T U P Q G : Type*} [Fintype T] [Fintype U]
    {b : ℕ} (teams : T ≃ U) (params : P ≃ Q) (t : Tally T P G b) (g : G) :
    (∑ u, (t.renumber teams params).counts u g) = ∑ v, t.counts v g :=
  Fintype.sum_equiv teams.symm _ _ (fun _ => rfl)

end Diagonal.Tally

end BorderVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.TransmissionStartupArena
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.PackedDirectoryLoop
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve
import OAI.Computability.BorderVNP.PrivatePlacementProof
import OAI.Computability.BorderVNP.CubeISAOwnedScan
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation

-- OAI/Computability/BorderVNP/RoutingISASignedReaderKeep.lean
section

/-! # Physical reader words protected across the signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM TeamContraction.ProcessorSlots

/-- The team selector and the four ordinary operands of the chosen matrix reader. -/
def readerControls : List ℕ := [0,19,28,29,30]

/-- The exact memory reads needed from before subtotal completion, excluding its newly
serialized tally. -/
def ReaderReads (A : StartupArena) (entryWords indexBits w a : ℕ) : Prop :=
  (∃ k ∈ readerControls, a=A.frame+k) ∨ (∃ i < entryWords*w, a=A.dense+i) ∨
  (∃ i < indexBits, a=A.ibase+i) ∨ (∃ i < indexBits, a=A.hbase+i)

/-- On the actual length allocation all four reader ranges end at or before the
first word reserved for subsequent directory and geometry computations. -/
theorem ReaderReads.below {A : StartupArena} {entries pins w x : ℕ}
    (h : ReaderReads A entries pins w x) (packet : entries*w ≤ A.copied) (pin : pins ≤ A.count) :
    x < A.next := by
  rcases h with ⟨k,hk,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  all_goals simp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,
    StartupArena.dense]
  · simp [readerControls] at hk; omega
  all_goals omega

/-- Every other primary field may be changed while these reader words are retained. -/
theorem ReaderReads.ne_field {A : StartupArena} {entries pins w x k : ℕ}
    (h : ReaderReads A entries pins w x) (small : k < 112) (other : k ∉ readerControls) : x ≠ A.frame+k := by
  rcases h with ⟨j,hj,rfl⟩ | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
  · intro eq; exact other ((Nat.add_left_cancel eq) ▸ hj)
  all_goals simp only [StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega

/-- The team selector, reader operands and packed gate advice survive from boot.
The two indexed inputs survive from the actual substituted and live pin snapshot. -/
structure ReaderKept {w : ℕ} (A : StartupArena) (entryWords indexBits : ℕ)
    (boot postPin final : Memory w) : Prop where
  control : ∀ k ∈ readerControls, final (A.frame+k)=boot (A.frame+k)
  dense : ∀ i < entryWords*w, final (A.dense+i)=boot (A.dense+i)
  row : ∀ i < indexBits, final (A.ibase+i)=postPin (A.ibase+i)
  col : ∀ i < indexBits, final (A.hbase+i)=postPin (A.hbase+i)

/-- The team selector tested by the final reader is the team installed by
the boot frame, for every team and every returning run. -/
theorem ReaderKept.teamAt {w entries pins : ℕ} {A : StartupArena} {l : Pins.Layout}
    {pub : Arg → Word w} {boot postPin final : Memory w}
    (kept : ReaderKept A entries pins boot postPin final)
    (head : (pub 0).val=A.frame) (frame : Pins.Frame l (readings pub) (readings boot)) :
    (final (pub 0).val).val=l.team := by
  have retained : final (pub 0).val=boot (pub 0).val := by
    simpa only [head,Nat.add_zero] using kept.control 0 (by decide)
  exact (congrArg Fin.val retained).trans frame.team

/-- A verified RAM update preserving the addressed reads advances the snapshot. -/
theorem ReaderKept.advance {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem before after : Memory w}
    (h : ReaderKept A entries pins boot pinMem before)
    (same : ∀ a, ReaderReads A entries pins w a → after a=before a) :
    ReaderKept A entries pins boot pinMem after := by
  refine ⟨fun k hk => (same _ (Or.inl ⟨k,hk,rfl⟩)).trans (h.control k hk),
    fun i hi => (same _ (Or.inr (Or.inl ⟨i,hi,rfl⟩))).trans (h.dense i hi),
    fun i hi => (same _ (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩)))).trans (h.row i hi),
    fun i hi => (same _ (Or.inr (Or.inr (Or.inr ⟨i,hi,rfl⟩)))).trans (h.col i hi)⟩

/-- The native pin loop stores only in the two high, disjoint input arrays. At its
actual exit both the original gate advice and the four ordinary boot words persist. -/
theorem ReaderKept.of_prepared {w : ℕ} (A : StartupArena) (p : Pins.Layout) (bits : ℕ → Bool)
    (boot : Memory w) (entries pins : ℕ) (packet : entries*w ≤ A.copied)
    (ibase : p.ibase=A.ibase) (hbase : p.hbase=A.hbase) :
    let m := Pins.preparedMemory p bits boot p.count
    ReaderKept A entries pins boot m m := by
  intro m
  have low (x : ℕ) (hx : x<A.ibase) : m x=boot x := by
    apply Pins.preparedMemory_other
    · intro i _; rw [ibase]; omega
    · intro i _ _; rw [hbase]; unfold StartupArena.hbase; omega
  refine ⟨?_,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  · intro k hk; apply low; simp [readerControls] at hk
    unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense; omega
  · intro i hi; apply low; unfold StartupArena.ibase StartupArena.broadcastBase; omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedReaderKeepFinish.lean
section

/-! # Reader fields survive the full aligned native subtotal calculation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize
open private total_outside scatter_outside from OAI.Computability.BorderVNP.PackedDirectoryLoop
open private serializeSetup_runs from OAI.Computability.BorderVNP.PackedDirectoryLoop
open private Arena.prepare_runs from OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun

variable {w : ℕ}

private theorem serialize_before (dst : ℕ) (bits : ℕ → Bool) (m : Memory w) (i n x : ℕ) (low : x<dst) :
    DiagonalTallyUnpack.writeSlice dst bits m i n x=m x := by
  induction n generalizing m i with
  | zero => rfl
  | succ n ih => rw [DiagonalTallyUnpack.writeSlice,ih,Function.update_of_ne (by omega)]

/-- Materialization and all four tally passes preserve the whole lower region
of the genuine dynamic tally allocation, even on an arbitrary accepting claim. -/
theorem evaluateTallies_before_fresh (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : a.Source pub m os xs p) {es t mt} (run : Runs pub mac evaluateTallies s m es t mt) {x : ℕ}
    (low : x<a.fresh) : mt x=m x := by
  obtain ⟨u,mu,_,_,_,prepared,comp⟩ := Runs.seq_iff.mp run
  obtain ⟨_,v,prep,_⟩ := Arena.prepare_runs a pub mac s m os xs p h
  obtain ⟨_,rfl,rfl⟩ := prepared.unique_of_deterministic (by decide) prep
  let initial := a.initialized m os
  let g := a.bitFrame w
  let rs := os.map Operand.pair
  have hi := a.input pub m os xs p h.fits h.directory h.operands h.count h.coords h.sums h.raw h.number h.lengths
  have matched := complete_sound pub mac u initial a.frame rs xs hi comp
  obtain ⟨_,v,st,_,_⟩ := stage_runs pub mac u initial a.frame rs xs hi matched
  obtain ⟨v',mv,_,_,_,first,rest⟩ := Runs.seq_iff.mp comp
  obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic (by decide) st
  let bank := resultBank a.frame rs xs initial
  have dir := a.finalFrame pub m os xs h.fits h.bitsDirectory hi
  have span := h.fits.dir
  have bound : (pub 0).val+43 < 2^w := by
    have z : a.fresh+2*a.count<2^w := h.fits.frameFit.2.2.1
    omega
  obtain ⟨_,q,load,_,hl,zero⟩ := serializeSetup_runs pub mac v' bank g a.dim dir h.fits.bitFit bound
  obtain ⟨_,z,unpacked,_,_,_⟩ := DiagonalTallyUnpack.unpack_runs pub mac g q bank 0 g.total h.fits.bitFit hl zero (Nat.zero_add _)
  obtain ⟨_,_,hm⟩ := rest.unique_of_deterministic (by decide) (load.seq unpacked)
  rw [hm,serialize_before]
  · change resultBank a.frame rs xs initial x = m x
    have l : x < a.frame.localBase := by change x < a.fresh+2*a.count; omega
    have c : x < a.frame.claims := by change x < a.fresh+2*a.count+a.dim; omega
    have t : x < a.frame.totals := by change x < a.fresh+2*a.count+a.dim+a.teams*a.dim+a.dim; omega
    rw [resultBank,total_outside _ _ _ _ _ _ (Or.inl (by simpa only [Nat.add_zero] using t)),
      DiagonalTallyBits.outputMemory_outside _ _ _ _ (Or.inl c),
      scatter_outside initial a.frame.localBase a.frame.dim x rs hi.coords (Or.inl l)]
    exact a.initialized_before m os x low
  · change x < a.fresh+2*a.count+a.dim+a.teams*a.dim+a.dim+a.dim+1; omega

/-- The dynamic aligner and allocator touch only their dedicated directory
words before the tally arena. The complete accepting suffix keeps every
other earlier word. -/
theorem aligned_before_fresh (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AlignedAllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt)
    {x : ℕ} (low : x<a.fresh) (away : outsidePointers (pub 0).val x) (ptr : x ≠ (pub 0).val+34) :
    mt x=m x := by
  obtain ⟨v,mv,_,_,_,align,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,u,mu,first,_,image,_⟩ := alignTallies_runs pub mac s m _ _ h.seed.2.1 h.seed.2.2.1
    (by have := h.frameFit; omega) (Nat.le_add_left _ _)
  obtain ⟨_,rfl,rfl⟩ := align.unique_of_deterministic (by decide) first
  change readings mv=Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  have src := h.after_align image
  obtain ⟨q,mq,_,_,_,alloc,rest⟩ := Runs.seq_iff.mp tail
  obtain ⟨_,_,_,install,_,mem,dir,out,op⟩ := allocateTallies_runs a pub mac v mv p src.seed src.fit src.frameFit
  obtain ⟨_,rfl,rfl⟩ := alloc.unique_of_deterministic (by decide) install
  have data := a.source_after_allocation pub mv mq os xs p src.fit mem dir out op src.operands src.operandsDisjoint
    src.broadcastDisjoint src.count src.coords src.sums src.raw src.number src.lengths
  rw [evaluateTallies_before_fresh a pub mac q mq os xs p data rest low]
  apply Fin.ext
  change readings mq x = readings m x
  rw [mem,a.installed_outside _ _ _ _ away,image,Function.update_of_ne ptr]

/-- The selected-ID producer preserves all earlier words except its dynamic count.
Combined with aligned allocation and serialization, the actual signed suffix
preserves each of the four reader regions. -/
theorem signedFinish_readerKept (A : TeamContraction.ProcessorSlots.StartupArena)
    (entries pins : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (a : Arena) (s u : Bank w) (boot pinMem m mu : Memory w) (earlier : List (TeamRAM.Event w))
    (os : List Operand) (xs : List (List Bool)) (p cut : ℕ)
    (first : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (selected : ∀ x < cut, x ≠ (pub 0).val+35 → mu x=m x)
    (input : AlignedAllocationInput a pub mu os xs p) {es t mt}
    (run : Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (safe : A.next ≤ cut ∧ A.next ≤ a.fresh) (before : ReaderKept A entries pins boot pinMem m) :
    ReaderKept A entries pins boot pinMem mt := by
  obtain ⟨q,mq,_,_,_,r,tail⟩ := Runs.seq_iff.mp (signedFinish_split.mp run)
  obtain ⟨_,rfl,rfl⟩ := r.unique_of_deterministic (by decide) first
  apply before.advance
  intro x hx
  have lo := hx.below packet index
  have ne (k : ℕ) (hk : k < 112) (other : k ∉ readerControls) : x ≠ (pub 0).val+k :=
    frame ▸ hx.ne_field hk other
  exact (aligned_before_fresh a pub mac q mq os xs p input tail (lo.trans_le safe.2)
    ⟨ne 32 (by decide) (by decide),ne 37 (by decide) (by decide),ne 41 (by decide) (by decide),
     ne 42 (by decide) (by decide),ne 43 (by decide) (by decide)⟩ (ne 34 (by decide) (by decide))).trans
    (selected _ (lo.trans_le safe.1) (ne 35 (by decide) (by decide)))

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedReaderImage.lean
section

/-! # The chosen chart reader on the real signed post-tally memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- Derive the complete reader receipt from the original loaded gate literal,
the actual chronological pin-preparation return, the protected source reads,
and the native serializer's column sums. Specializing `tally` to the routed
path tally gives the formal monomial and gadget multiplicities directly. -/
noncomputable def readerImageOfPacketTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) (boot out : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    (tally : Tally (Fin (T+1)) (Fin par) (Fin (Fintype.card J)) B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr bank boot →
    pub 20=word w start → (pub 0).val=A.frame → A.frame+30<2^w →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 out →
    A.ibase+bits ≤ l.tallyBits → A.hbase+bits ≤ l.tallyBits →
    A.dense+(6+3*reader.gates+u)*w ≤ l.tallyBits → l.endAddress w u v reader.gates < 2^w →
    (∀ c : Fin (par+Fintype.card J), ∀ j<w,
      out (l.tallyBits+(c.val*w+j)) = word w (((∑ a : Fin (T+1),DiagonalTallyRAM.tallyRow tally a c).testBit j).toNat)) →
      ReaderImage reader pub out row col tally.exponents (fun x ↦ ∑ a : Fin (T+1),tally.counts a (Fintype.equivFin J x)) := by
  intro u v start packet source pins loaded op frame fr stride total room fits sep kept rowRoom colRoom denseRoom endRoom sums
  have pklen : packet.entry.length = 6+3*reader.gates+u :=
    payload_length ..
  have small : readings pub 0+24<2^w := by change (pub 0).val+24<2^w; omega
  have pinSource := SignedTaskArena.lead_pin_words W col row ext A.ibase A.hbase star pub mac boot bank
    loaded.input loaded.frame.pins small stride total room fits sep selected tape
  have control := SignedTaskArena.reader_packet_after loaded op
    (fun k hk ↦ frame ▸ kept.control k (List.mem_cons_of_mem 0 hk)) (fun j hj ↦ kept.dense j hj)
  have addr := l.reader_layout (w:=w) (pin:=pin) (row:=A.ibase) (col:=A.hbase) (dense:=A.dense)
    (v:=v) (k:=reader.gates) gdim (by simpa only [pdim] using rowRoom) (by simpa only [pdim] using colRoom)
  rw [pdim] at addr
  refine ⟨l.valuation w,start,A.dense,A.ibase,A.hbase,l.tallyBits,extension,
    addr denseRoom endRoom,frame ▸ fr,pklen ▸ control.1,control.2,?_,?_,?_,?_⟩
  · intro j
    exact (kept.row j.val j.isLt).trans (pinSource.1 j)
  · intro j
    exact (kept.col j.val j.isLt).trans (pinSource.2 j)
  · intro i j
    have b := sums (Fin.castAdd (Fintype.card J) i) j.val j.isLt
    simpa only [Fin.val_castAdd,Nat.add_assoc,DiagonalTallyRAM.tallyRow_parameter,word,wordBit] using b
  · intro x j
    have b := sums (Fin.natAdd par (Fintype.equivFin J x)) j.val j.isLt
    simpa only [Fin.val_natAdd,Nat.add_assoc,DiagonalTallyRAM.tallyRow_gadget,word,wordBit] using b

/-- Specialization to the basic signed task extension. -/
noncomputable abbrev readerImageOfTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (raw team subt : ℕ) (old : Fin 81 → Word w) :=
  readerImageOfPacketTally (sites := sites) (t := t) (link := link) (inner := inner) (length := length)
    (B := B) (Edge := Edge) reader l A pdim gdim (l.extension raw team subt old)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedReaderRoom.lean
section

/-! # Uniform startup and continuation addresses for the actual lead reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamContraction.ProcessorSlots

/-- All four startup sources lie below the true serialized totals bank
whenever the true geometric workspace follows startup. -/
theorem Layout.reader_room (l : Layout) (A : StartupArena) {w u v gates pins : ℕ}
    (geometry : A.next ≤ l.cube.header.header) (indices : pins ≤ A.count)
    (packet : (6+3*gates+u)*w ≤ A.copied) (endFit : l.endAddress w u v gates < 2^w) :
    A.frame+30<2^w ∧ A.ibase+pins ≤ l.tallyBits ∧ A.hbase+pins ≤ l.tallyBits ∧
      A.dense+(6+3*gates+u)*w ≤ l.tallyBits := by
  have H : A.next ≤ l.cube.packetEnd := by
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase
    omega
  have start : A.next ≤ l.before.start := by
    have sep := l.cube.separated
    have upto : A.next ≤ l.cube.stop := by
      have pb : l.cube.pairBase ≤ l.cube.cellBank := by unfold CubeArena.Layout.cellBank; omega
      omega
    apply (upto.trans _).trans l.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have free : l.before.start ≤ l.after.fresh := by
    have before : l.before.start ≤ l.before.limit := by rw [l.before.footprint]; omega
    have between : l.before.limit ≤ l.after.start := by
      change l.before.limit ≤ l.before.limit+3*l.cube.cells+7*l.cube.cells+
        l.p.scratchStride*l.cube.cells+l.p.burstStride*l.cube.cells
      omega
    have after : l.after.start ≤ l.after.fresh := by rw [l.after.footprint]; omega
    exact before.trans (between.trans after)
  have next : A.next ≤ l.tallyBits := (start.trans free).trans (by
    unfold tallyBits DiagonalTallyAllocation.AfterTasks.localBase
    omega)
  have last : l.tallyBits < 2^w := by
    unfold endAddress entry valuation DiagonalResidueRAM.gateBase at endFit
    omega
  have dense : A.dense+A.copied ≤ A.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase
    omega
  have hI : A.ibase+pins ≤ A.next := by unfold StartupArena.next StartupArena.hbase; omega
  have hH : A.hbase+pins ≤ A.next := by unfold StartupArena.next; omega
  have f : A.frame+30 ≤ A.dense := by unfold StartupArena.dense; omega
  exact ⟨f.trans_lt ((Nat.le_add_right A.dense A.copied).trans dense |>.trans next |>.trans_lt last),
    hI.trans next,hH.trans next,((Nat.add_le_add_left packet A.dense).trans dense).trans next⟩

end RoutingISA.SignedTaskArena

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube

variable {dim b h K s n w : ℕ} {id : TableEntry dim b h K s → ℕ} {gen : Fragment IO}

/-- A positive team's actual selected completion reaches the same bank as
the chronological natural-column computation on its prepared input. -/
theorem finish_matches (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    {es t mt} (run : Runs S.pub (install gen n S.routines) (finishExpansion signedOccurrences)
      (cellBank S.pub (install gen n S.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 es t mt) :
    (S.finish p ok).val.1=es ∧ (S.finish p ok).val.2.1=t ∧ (S.finish p ok).val.2.2=mt :=
  (S.finish p ok).property.unique_of_deterministic (by decide) run

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTypedTallyReader.lean
section

/-! # Exact readback of the scalar coordinates in the typed path assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- The actual gate reader sees the typed scalar multiplicities after the
physical serializer has written the dense coordinate array. Its indexing
uses the same scalar enumeration for shortening and cube entries. -/
noncomputable def readerImageOfTypedPacketTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) (boot out : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    (tally : Tally (Fin (T+1)) (Fin par) J B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr bank boot →
    pub 20=word w start → (pub 0).val=A.frame → A.frame+30<2^w →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 out →
    A.ibase+bits ≤ l.tallyBits → A.hbase+bits ≤ l.tallyBits →
    A.dense+(6+3*reader.gates+u)*w ≤ l.tallyBits → l.endAddress w u v reader.gates < 2^w →
    (∀ c : Fin (par+Fintype.card J), ∀ j<w,
      out (l.tallyBits+(c.val*w+j)) = word w (((∑ a : Fin (T+1),DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) a c).testBit j).toNat)) →
      ReaderImage reader pub out row col tally.exponents (fun x ↦ ∑ a : Fin (T+1),tally.counts a x) := by
  intro u v start packet source pins loaded op frame fr stride total room fits sep kept rowRoom colRoom denseRoom endRoom sums
  let numeric := tally.numberScalars (Fintype.equivFin J)
  have image := readerImageOfPacketTally reader l A pdim gdim extension W star ext row col f off copied pub
    mac hdr bank boot out selected tape numeric loaded op frame fr stride total room fits sep kept
    rowRoom colRoom denseRoom endRoom sums
  have counts : (fun x : J => ∑ i : Fin (T+1), numeric.counts i (Fintype.equivFin J x)) =
      fun x => ∑ i : Fin (T+1), tally.counts i x := by
    funext x
    simp only [numeric, Tally.numberScalars, Equiv.symm_apply_apply]
  rw [counts] at image
  exact image

/-- Specialization to the basic signed task extension. -/
noncomputable abbrev readerImageOfTypedTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (raw team subt : ℕ) (old : Fin 81 → Word w) :=
  readerImageOfTypedPacketTally (sites := sites) (t := t) (link := link) (inner := inner) (length := length)
    (B := B) (Edge := Edge) reader l A pdim gdim (l.extension raw team subt old)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedFrame.lean
section

/-! # Ordinary length-only operands of the complete signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots TeamContraction.JointHeader

/-- The preselected ordinary words for the seven-word demand and routing
directories, private calls, and physical residue-entry bank. All remaining
ordinary operands are initialized by the existing signed site-data encoder. -/
noncomputable def Layout.ordinary {w : ℕ} (l : Layout) (A : StartupArena)
    (cable plan u v k : ℕ) (old : Arg → Word w) (j : Arg) : Word w :=
  let own := l.bootOperand A.frame j.val
  let value := own.orElse fun _ => match j.val with
    | 7 => some cable | 8 => some l.cube.cables | 9 => some A.next | 10 => some 0
    | 11 => some plan | 12 => some l.cube.cells | 20 => some (l.entry w u v k) | _ => none
  value.elim (old j) (TeamTapeInputEmit.word w)

/-- The ordinary entry source in the actual packet-operand bank is its
length-only absolute address, and all three geometric and call pointers
agree with the genuine allocated output arrays. -/
theorem Layout.ordinary_receipts {w : ℕ} (l : Layout) (A : StartupArena) (B : PacketOperands)
    (cable plan u v k : ℕ) (old : Arg → Word w) :
    let pub := B.bank (l.ordinary A cable plan u v k old)
    pub 7 = TeamTapeInputEmit.word w cable ∧ pub 9=TeamTapeInputEmit.word w A.next ∧
      pub 13=TeamTapeInputEmit.word w l.cube.records ∧ pub 15=TeamTapeInputEmit.word w l.before.limit ∧
      pub 16=TeamTapeInputEmit.word w l.cube.cells ∧ pub 20=TeamTapeInputEmit.word w (l.entry w u v k) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The allocations installed by the two overlays agree on each extended
word outside the report-specific fields. -/
theorem Layout.report_other (l : Layout) (raw team subt : ℕ) (old : ℕ → ℕ) (i : ℕ)
    (other : i ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.reportFields raw team subt old i = old i := by
  simp only [reportFields,DiagonalTallyAllocation.AfterTasks.frameFields]
  split
  all_goals first | exact (other (by decide)).elim | skip
  split <;> first | exact (other (by decide)).elim | rfl

/-- A report-unclaimed word comes directly from the geometric cube overlay. -/
theorem Layout.extension_cube {w : ℕ} (l : Layout) (raw team subt : ℕ) (old : Fin 81 → Word w)
    (i : Fin 81) (report : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.extension raw team subt old i = l.cube.extension old i := by
  let prev : ℕ → ℕ := fun k ↦ (l.cube.extension old ⟨min (k-31) 80,by omega⟩).val
  change TeamTapeInputEmit.word w (l.reportFields raw team subt prev (31+i.val)) = _
  rw [l.report_other raw team subt prev _ report]
  have idx : (⟨min (31+i.val-31) 80,by omega⟩ : Fin 81)=i := by
    apply Fin.ext
    have := i.isLt
    dsimp
    omega
  dsimp only [prev]
  rw [idx]
  exact Fin.ext (by simp [TeamTapeInputEmit.word])

/-- Physical words belonging to the geometry, header, or residue packet
survive both overlays. -/
theorem Layout.extension_other {w : ℕ} (l : Layout) (raw team subt : ℕ) (old : Fin 81 → Word w)
    (i : Fin 81) (cube : l.cube.operand (31+i.val)=none)
    (report : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.extension raw team subt old i = old i :=
  (l.extension_cube raw team subt old i report).trans (l.cube.extension_other old i cube)

/-- Every genuine static cube operand surviving the report overlay has the
announced physical value on the installed 81-word startup. -/
theorem Layout.read_cube_operand {w : ℕ} (l : Layout) (raw team subt : ℕ) (old : Fin 81 → Word w)
    (m : ℕ → ℕ) (frame : ℕ)
    (resident : ∀ j : Fin 81,m (frame+31+j.val) = (l.extension raw team subt old j).val)
    {k x : ℕ} (bounds : 31 ≤ k ∧ k ≤ 111) (operand : l.cube.operand k=some x)
    (report : k ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) (fit : x<2^w) :
    m (frame+k)=x := by
  let i : Fin 81 := ⟨k-31,by omega⟩
  have eq : 31+i.val=k := by dsimp [i]; omega
  have hr := resident i
  rw [Nat.add_assoc,eq,l.extension_cube raw team subt old i (eq ▸ report)] at hr
  simpa [CubeArena.Layout.extension,eq,operand,TeamTapeInputEmit.word,Nat.mod_eq_of_lt fit] using hr

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedStartupExtension.lean
section

/-! # The same 81 startup words for the signed tasks, geometric packet and cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots GeometryAdvice

variable {w : ℕ} (l : Layout) (raw team subtotal : ℕ) (old : Fin 81 → Word w)

/-- Every statically selected cube word is already installed in the signed task
frame. The other positions retain their actual signed and residue operands. -/
theorem Layout.cube_extension_signed :
    l.cube.extension (l.extension raw team subtotal old) = l.extension raw team subtotal old := by
  funext i
  by_cases selected : l.cube.operand (31+i.val) = none
  · exact l.cube.extension_other _ i selected
  · have separate : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ) := by
      intro h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> exact selected (by rw [h]; rfl)
    rw [l.extension_cube raw team subtotal old i separate]
    simp only [CubeArena.Layout.extension]
    cases h : l.cube.operand (31+i.val) with
    | none => exact (selected h).elim
    | some _ => rfl

private theorem sameWord (v : Word w) : TeamTapeInputEmit.word w v.val = v :=
  Fin.ext (Nat.mod_eq_of_lt v.isLt)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
/-- Writing the seven bootstrap scalars and eleven geometry words before or
after the signed task operands gives the identical literal read by the processor. -/
theorem Layout.extension_joint (fresh profile gates outputs width off ell d n blocks b h s : ℕ) :
    CubeHeaderInstall.jointFields (l.extension raw team subtotal old) fresh profile gates outputs width off ell d n blocks b h s =
      l.extension raw team subtotal (CubeHeaderInstall.jointFields old fresh profile gates outputs width off ell d n blocks b h s) := by
  funext i
  fin_cases i <;> first | rfl | exact (sameWord _).symm

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedSiteOperands.lean
section

/-! # Placing the shared frame and fixed Fourier-entry pointer in actual signed site literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots

variable {R r reg w a d : ℕ}

/-- Initialize the non-startup public operand positions of every actual
processor, retaining its independently chosen program and starting state. -/
noncomputable def withOrdinary (S : SiteData R r reg 32 w a) (l : Fin (R+1) → Layout)
    (A : StartupArena) (cable plan u v gates : Fin (R+1) → ℕ) : SiteData R r reg 32 w a :=
  { S with publicWords := fun t ↦ (l t).ordinary A (cable t) (plan t) (u t) (v t) (gates t) (S.publicWords t) }

/-- In the real combined site installation the public bank still contains the
entry address chosen by the reader allocation and the complete routing and call
pointers. Installing private literals and the two separate advice stripes cannot
change any of these six public words. -/
theorem joint_ordinary (S : SiteData R r reg 32 w a) (l : Fin (R+1) → Layout)
    (A : StartupArena) (cable plan u v gates : Fin (R+1) → ℕ)
    (B : Fin (R+1) → PacketOperands) (D : Packing.Directory.Layout) (start : ℕ)
    (p : Fin (R+1) → ReferencePacket w d) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)
    (t : Fin (R+1)) :
    let trueSites := ((withOrdinary S l A cable plan u v gates).withOperands B).joint D start p boot geom bootBits geomBits strings
    let pub := trueSites.publicWords t
    pub 7=TeamTapeInputEmit.word w (cable t) ∧ pub 9=TeamTapeInputEmit.word w A.next ∧
      pub 13=TeamTapeInputEmit.word w (l t).cube.records ∧ pub 15=TeamTapeInputEmit.word w (l t).before.limit ∧
      pub 16=TeamTapeInputEmit.word w (l t).cube.cells ∧ pub 20=TeamTapeInputEmit.word w ((l t).entry w (u t) (v t) (gates t)) :=
  (l t).ordinary_receipts A (B t) (cable t) (plan t) (u t) (v t) (gates t) (S.publicWords t)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedGeometryPacket.lean
section

/-! # One extension for the signed geometry, routing directory and cube cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA CubeHeaderInstall Packing RoutingOutputs GeometryAdvice

variable {w : ℕ}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2200000 in
/-- Installing the directory in the supplied old words before building a signed
task gives the same 81-word array as the physical directory and cube overlays.
Every surviving old word is preserved at its original address. -/
theorem signed_routing_extension (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells raw team subtotalWidth : ℕ) :
    task.extension raw team subtotalWidth (routingExtension old D origin edges cells) =
      task.cube.extension (routingExtension (task.extension raw team subtotalWidth old) D origin edges cells) := by
  have repack (v : Word w) : TeamTapeInputEmit.word w v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  funext i
  fin_cases i <;> first | rfl | exact repack _

/-- The geometry packet's pinned input vector, including the routing words,
is exactly the signed extension read by native demand publication. -/
theorem signed_geometry_packet (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells raw team subtotal fresh profile gates outputs width off ell : ℕ) :
    Allocation.fields
      (pinFields (task.extension raw team subtotal (routingExtension old D origin edges cells))
        (Allocation.stop fresh profile gates outputs width w) task.cube.header.d (task.cube.n+1)
        (task.cube.h*task.cube.b) task.cube.header.blocks profile
        (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s))
      fresh profile gates outputs width off ell =
      signedProfileExtension task old D origin edges cells raw team subtotal fresh profile gates outputs width off ell := by
  rw [signed_routing_extension]
  rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedDeploymentBase.lean
section

/-! # The signed processor's initial ordinary operands before any public profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM Crossing TeamScales TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamSite Packing.RoutingOutputs
open PackedHistoryCircuit
open FieldProcessor (Scale freeWidth)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

variable {D m : ℕ} {F K : Type} [Field F] [Field K] (paid : PaidIdentity F D m) (cube : FixedCube K)
    {n R r w ec : ℕ} {α ξ : ℝ}
    (geo : Scale (cube.signedSiteProgram paid) ((withStartup (signedBody (cube.cubeID paid))).slots+1)
      64 32 α ξ r n R w ec)
    (A : StartupArena) (task : SignedTaskArena.Layout) (origin inputs guesses gates : ℕ)
local notation "siteProgram" => Code.program (signedProgram (cube.cubeID paid))
local notation "lib" => siteLibrary SparseExterior.driver
local notation "clockMark" => fun _ : Fin 8 => some false

/-- Every team starts with the original fixed timed program, its true input
and gate ranges, empty registers, and the same reserved geometry output.
The startup literal subsequently supplies each team's field and reference packet. -/
noncomputable def FixedCube.signedTaskData :
    SiteData R r 64 32 w (freeWidth (cube.signedSiteProgram paid) α 32 64 r w n) :=
  TimedProcessor.scaleData siteProgram lib clockMark geo
    (fun _ => task.ordinary A origin 0 inputs guesses gates (fun _ => 0))
    (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

local notation "data" => cube.signedTaskData paid geo A task origin inputs guesses gates
local notation "blank" => TimedProcessor.scaleData siteProgram lib clockMark geo
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

/-- This is the signed task overlay used by the lead reader and private calls.
The time and private burst limits are the selected physical integers. -/
theorem FixedCube.signedTaskData_actual :
    data = SignedTaskArena.withOrdinary blank (fun _ => task) A (fun _ => origin) (fun _ => 0)
      (fun _ => inputs) (fun _ => guesses) (fun _ => gates) ∧
    (data).limit.val = ticks ξ r n ∧ (data).burst.val = TeamScales.width n (1/2:ℝ) :=
  ⟨rfl,rfl,rfl⟩

/-- The same ordinary boot operands select the actual geometry's cable array
and its demand stream, as well as the residue circuit's entry word. -/
theorem FixedCube.signedTaskData_publication (u : Fin (R+1)) :
    (data).publicWords u = core (withDemandBase
      (task.routeBank A.frame (fun j : Arg => if j = 20 then TeamTapeInputEmit.word w (task.entry w inputs guesses gates) else 0)) A.next)
      origin task.cube.cables task.cube.cells := by
  funext j
  fin_cases j <;> rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentTaskPublishedRanks.lean
section

/-! # Physical inverse descriptor ranks at the two task markers

The second sort writes a permutation of the descriptor rows. A task reads
the inverse permutation at its two raw marker ordinals, including for an
empty cell. The report tape can change the data in the receiving banks and
the number in the frame, while these inverse words lie in the earlier
geometry output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena.GeometryDirectories

/-- The ordinal and readback conditions for the two marker columns used by
the actual task builder. -/
structure MarkerBounds (g : GeometryDirectories) (cells : ℕ) (mem : ℕ → ℕ) : Prop where
  markers : cells ≤ g.stops ∧ g.stops+cells ≤ g.padded
  ranks : ∀ c < cells, mem (g.sorted+g.padded+c) < g.padded ∧
    mem (g.sorted+g.padded+(g.stops+c)) < g.padded

/-- Readback of just the inverse array transports the physical bounds.
The consuming bank may use a prefix of the geometry's cells. -/
theorem MarkerBounds.retained {g : GeometryDirectories} {cells count : ℕ} {src dst : ℕ → ℕ}
    (b : g.MarkerBounds cells src) (size : count ≤ cells)
    (keep : ∀ a, g.sorted+g.padded ≤ a → a < g.sorted+2*g.padded → dst a=src a) :
    g.MarkerBounds count dst := by
  obtain ⟨lo,hi⟩ := b.markers
  refine ⟨⟨by omega,by omega⟩,fun c hc => ?_⟩
  rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
  exact b.ranks c (hc.trans_le size)

end RoutingISA.SignedTaskArena.GeometryDirectories

namespace CellPacketGeometry

open ParseBatchSort VPVNP.VerifierNetwork RoutingISA.SignedTaskArena
variable {σ E : Type} [Fintype σ] [Fintype E] {k w : ℕ}

namespace LiveWords

variable {s C q : ℕ} {I Orig : Type} [Fintype I]

/-- The canonical site-major template supplies the marker caps and both
inverse rank bounds of the published physical directory. -/
theorem Template.publishedTaskRanks (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H control preceding bundleBits : ℕ) (x : σ → Bool)
    (wide : 2^T.chunkDepth ≤ 2^w) (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val) =
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    (GeometryDirectories.published dest T.publicDepth T.chunkDepth C T.chunkLabels.length
      control preceding bundleBits).MarkerBounds C mem := by
  obtain ⟨caps,ranks⟩ := T.descriptorMarkerRanks up anchors baseOwner pin pad dest H x wide mem output
  exact ⟨caps,ranks⟩

end LiveWords
end CellPacketGeometry

namespace DiagonalTallyCellReports

open RoutingISA RoutingISA.SignedTaskArena DiagonalTallyAllocation VPVNP.BurstRAM

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {l : ReportLayout}
    {cs : List (ReportCell l)} {q : ReportCursor}

/-- Every word in the inverse descriptor range below the receiving arena
survives the literal list of report writes. -/
theorem ReportAllocation.prepare_geometry_word (alloc : ReportAllocation pre post banks l cs q)
    (mem : ℕ → ℕ) (a : ℕ) (low : a < banks.bankStart) (frame : a ≠ l.frame+35) :
    applyWrites mem (prepareWrites cs q) a = mem a := by
  rw [←prepareWrites_image,Function.update_of_ne frame,cellWrites_image]
  exact writes_outside _ _ _ fun z hz => .inl (low.trans_le (alloc.aboveBankStart z hz))

/-- Every actual report return, with its own decoded tape and initial RAM,
keeps the two geometry marker bounds for all cells visited by the task builder. -/
theorem ReportAllocation.reportReturn_markerBounds {w description cells count : ℕ}
    {pub : Arg → Word w} {mem : Memory w} (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub mem cs q description) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (tape : ReportTape cs) (g : GeometryDirectories)
    (ranks : g.MarkerBounds cells (readings mem)) (size : count ≤ cells)
    (frame : l.frame+35 < g.sorted+g.padded) (below : g.sorted+2*g.padded ≤ banks.bankStart) :
    g.MarkerBounds count (readings (reportReturnEquiv seed mac s tape).val.2.2) := by
  have out := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [prepareWrites_image] at out
  apply ranks.retained size
  intro a lo hi
  rw [out]
  exact (alloc.tape _ _).prepare_geometry_word _ a (hi.trans_le below) (by omega)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedPostWindows.lean
section

/-! # The three capacities of a returning signed subtotal in the common clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open TeamScales CellPacketGeometry
open private nat_le_ceiling nat_le_multiple_ceiling from OAI.Computability.BorderVNP.PackedHistoryRoutingControls

/-- The published source bits fit the public window, and the original powers
and actual square group scan fit the local window of this same length. -/
theorem post_window_capacities {n r R a D p d gates inputs outputs field w powers packetBits : ℕ} {α ξ : ℝ}
    (hn : 1≤n) (hr : 1≤r) (hR : 1≤R) (hξ : ξ≤1) (hw : 1≤w) (hb : 1≤field)
    (emitted : Total p d ≤ outputs)
    (geometry : GeometryAdviceRate.ticks gates inputs outputs field w+packetBits ≤ r*width n (95/100:ℝ))
    (slots : powers ≤ r) :
    let P := ⌈publicWork a α r n R⌉₊
    let L := ⌈localWork a D α ξ r n R⌉₊
    2^p+2^d ≤ P ∧ powers ≤ L ∧ (Routing.labelCount a α n)^2+exterior ξ r n+1 ≤ 2*L := by
  intro P L
  have sorted := (geometrySubarrays_le (k:=gates) (u:=inputs) hw hb emitted).1
  have words := (Nat.le_mul_of_pos_left (2^p+2^d) (Nat.succ_pos w)).trans sorted
  have positive : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have rx : r≤exterior ξ r n := Nat.le_mul_of_pos_right _
    (Nat.le_floor (by simpa using Real.one_le_rpow positive (sub_nonneg.mpr hξ)))
  have fit : (exterior ξ r n : ℝ) ≤ localWork a D α ξ r n R := by
    have factor : (1 : ℝ) ≤ (logWidth r n : ℝ)^D := one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1)
    unfold localWork
    exact (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_right (by positivity) factor)
  have paid := ((Nat.le_add_right _ packetBits).trans geometry)
  have pubBase : (r:ℝ)*(n:ℝ)^(19/20:ℝ) ≤ publicWork a α r n R := by
    unfold publicWork
    exact le_add_of_nonneg_right (by positivity)
  have column : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
    rw [show (95/100:ℝ)=19/20 by norm_num]
    exact Nat.floor_le (by positivity)
  have ticks : (GeometryAdviceRate.ticks gates inputs outputs field w:ℝ) ≤ publicWork a α r n R :=
    (Nat.cast_le.mpr paid).trans (by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left column (Nat.cast_nonneg _)).trans pubBase)
  refine ⟨nat_le_ceiling ((Nat.cast_le.mpr words).trans ticks),slots.trans (rx.trans (nat_le_ceiling fit)),?_⟩
  apply nat_le_multiple_ceiling
  push_cast
  exact cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR

end RoutingISA.Evaluator.ScheduleClock

namespace RoutingISA.SignedTaskArena

/-- Uniform bounds for the actual local accumulator, native power slots, two
projected output sorts and square scan in this frozen evaluator. -/
structure Layout.FinishWindows (task : Layout) (r w p d expBits exterior P L reader : ℕ) : Prop where
  slots : task.cube.teams*(task.p.parameters*expBits) ≤ r
  rectangle : 512*(task.cube.teams+1)*(task.dim+1)*(w+1)+(7+reader) ≤ r
  sorts : 2^p+2^d ≤ P
  powers : task.cube.teams*(task.p.parameters*expBits) ≤ L
  units : (task.cube.header.d^(task.cube.n+1))^2+exterior+1 ≤ 2*L

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingMetadata.lean
section

/-! # Preserving the actual width, owner and three-word directory images

The native scheduler writes its weights, team totals and owners after the width
array. Cell-bank setup writes at or above the host directory. The three packet
fields sit between the owner array and that directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA Tally

/-- Exactly the three ranges read by the metadata stages of the native padding guard. -/
def Pointers.Metadata (P : Pointers) (n d a : ℕ) : Prop :=
  (P.owners ≤ a ∧ a < P.owners+d) ∨
  (P.widths ≤ a ∧ a < P.widths+d^(n+1)*d^(n+1)) ∨
  (P.triples ≤ a ∧ a < P.triples+3*(d^(n+1)*d^(n+1)))

/-- Transfer the three actual native producer readouts through an arbitrary later pass
that leaves these addresses intact. -/
theorem TableReadback.transfer {P : Pointers} {d n : ℕ} {before after sched widths triples : ℕ → ℕ}
    {teams : TeamNative.Layout} {interval : NativeIntervals.Layout} {pair : PairDirectory.Layout}
    (initial : TableReadback P d n before teams sched interval widths pair triples)
    (preserved : ∀ a, P.Metadata n d a → after a = before a) :
    TableReadback P d n after teams sched interval widths pair triples := by
  constructor
  · intro g
    exact (preserved _ (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left g.isLt _⟩)).trans (initial.owner g)
  · intro k hk
    exact (preserved _ (Or.inr (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hk _⟩))).trans (initial.width k hk)
  · intro k hk f hf
    exact (preserved _ (Or.inr (Or.inr ⟨by omega,by omega⟩))).trans (initial.fields k hk f hf)

/-- Every addressed padding metadata word precedes the true transmission directory
and lies outside both packet and singleton output reservations. -/
theorem arena_metadata_range (L : CubeArena.Layout) (a : ℕ)
    (hit : (arenaPointers L).Metadata L.n L.header.d a) :
    L.vertexBase ≤ a ∧ a < L.records := by
  have cut : L.vertexBase ≤ L.widthBase := by
    unfold CubeArena.Layout.widthBase CubeArena.Layout.dataMean CubeArena.Layout.cableMean
      CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads CubeArena.Layout.publicBase
    omega
  rcases hit with h | h | h
  all_goals
    dsimp only [arenaPointers,CubeArena.Layout.records,CubeArena.Layout.hostDirectory,CubeArena.Layout.pairDirectory,
      CubeArena.Layout.ownerBase,CubeArena.Layout.teamTotals,CubeArena.Layout.groupWeights,
      CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.alphabet] at h ⊢
    simp only [pow_two] at h ⊢
    omega

/-- After real group-weight scheduling, cell-bank installation and packet-directory
construction, all three original readouts coexist at the actual arena addresses. -/
theorem tableReadback_after_pair (L : CubeArena.Layout) {weights : GroupWeights.Layout} {teams : TeamNative.Layout}
    {interval : NativeIntervals.Layout} {pair : PairDirectory.Layout} {cellBanks : CellBanks.Layout}
    {before scheduled directed table : ℕ → ℕ} (count : ℕ)
    (aligned : weights.groups = L.header.d ∧ weights.weights = L.groupWeights ∧ teams.totals = L.teamTotals ∧
      teams.owners = L.ownerBase ∧ interval.widths = L.widthBase ∧ cellBanks.dest = L.hostDirectory ∧ pair.table = L.pairDirectory)
    (widthsKept : ∀ k < L.alphabet^2, before (L.widthBase+k) = directed (interval.widths+k))
    (schedule : GroupWeights.ScheduleResult weights teams before scheduled)
    (image : PairDirectory.Image pair (cellBanks.written scheduled count) pair.count table) :
    TableReadback (arenaPointers L) L.header.d L.n table teams scheduled interval directed pair table := by
  obtain ⟨groups,ws,totals,os,_,cs,ps⟩ := aligned
  have widthsEnd : L.widthBase+L.alphabet^2 ≤ L.groupWeights := by
    unfold CubeArena.Layout.groupWeights CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase; omega
  have mid : L.groupWeights ≤ L.teamTotals ∧ L.teamTotals ≤ L.ownerBase := by
    dsimp only [CubeArena.Layout.teamTotals,CubeArena.Layout.ownerBase]; omega
  have oh : L.ownerBase+L.header.d ≤ L.pairDirectory := le_rfl
  have ph : L.pairDirectory ≤ L.hostDirectory := Nat.le_add_right ..
  have kept (a : ℕ) (low : a < L.pairDirectory) : table a = scheduled a :=
    (image.outside a (Or.inl (ps ▸ low))).trans
      (cellBanks.written_outside scheduled count a (Or.inl (cs ▸ low.trans_le ph)))
  constructor
  · intro g
    change table (L.ownerBase+g.val) = _
    rw [os]
    exact kept _ ((Nat.add_lt_add_left g.isLt _).trans_le oh)
  · intro k hk
    change table (L.widthBase+k) = _
    change k < L.alphabet*L.alphabet at hk
    rw [← pow_two] at hk
    have low := (Nat.add_lt_add_left hk L.widthBase).trans_le widthsEnd
    rw [kept _ (low.trans_le (mid.1.trans (mid.2.trans ((Nat.le_add_right _ _).trans oh))))]
    apply (schedule.other _ ?_ ?_ ?_).trans (widthsKept k hk)
    · intro u _; rw [ws]; omega
    · intro j; rw [totals]; omega
    · intro u _; rw [os]; omega
  · intro k _ f _
    rw [ps]; rfl

/-- Between the native directed-interval return and the greedy scheduler, the powers
install and both declaration stages leave all occupied-width words intact. -/
theorem widths_after_prepare (L : CubeArena.Layout) (directed : ℕ → ℕ) (broadcast k : ℕ)
    (hk : k < L.alphabet^2) :
    (L.header.decoder broadcast).finalImage
      (L.header.image L.n (selectorWidth L.n L.K L.h)
        (CubePowers.image L.header.d L.powerBase (L.n+1) directed)) (L.widthBase+k) = directed (L.widthBase+k) := by
  have start : L.header.packetBase ≤ L.widthBase := by
    have packet : L.header.packetBase ≤ L.packetEnd := Nat.le_add_right ..
    have single : L.packetEnd ≤ L.singleBank := by unfold CubeArena.Layout.singleBank; omega
    have pub : L.vertexBase ≤ L.widthBase := by
      unfold CubeArena.Layout.widthBase CubeArena.Layout.dataMean CubeArena.Layout.cableMean
        CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads CubeArena.Layout.publicBase
      omega
    exact packet.trans (single.trans (L.separated.2.1.trans pub))
  change L.header.header+13+2*L.header.entries+L.header.a ≤ L.widthBase at start
  rw [HeaderDecode.Layout.finalOutside _ _ (by change _ ≠ L.header.header+5; omega)
    (Or.inr (by change L.header.header+13+L.header.entries+(L.header.decoder broadcast).entries ≤ _;
                 have eq : (L.header.decoder broadcast).entries=L.header.entries := rfl; rw [eq]; omega))
    (Or.inr (by change L.header.header+13+2*L.header.entries+L.header.a ≤ _; omega))]
  have upper : L.widthBase+k < L.powerBase := by unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase; omega
  simp [CubeHeaderInstall.Inputs.image,CubePowers.image,show ¬L.widthBase+k < L.header.header+13 by omega,upper.not_ge]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACubeArenaPreserveGroups.lean
section

/-! # Public words surviving the complete native grouping schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube

/-- All public group tables start after the secondary header, packet and vertex banks. -/
theorem Layout.group_order (a : Layout) :
    a.header.header ≤ a.publicBase ∧ a.publicBase ≤ a.heads ∧ a.publicBase ≤ a.cableMean ∧
    a.publicBase ≤ a.dataMean ∧ a.publicBase ≤ a.widthBase ∧ a.publicBase ≤ a.ordinalBase ∧
    a.publicBase ≤ a.powerBase ∧ a.powerBase+(a.n+1) ≤ a.groupWeights ∧
    a.groupWeights ≤ a.teamTotals ∧ a.teamTotals ≤ a.ownerBase ∧
    a.ownerBase ≤ a.pairDirectory ∧ a.pairDirectory ≤ a.hostDirectory ∧ a.hostDirectory ≤ a.records := by
  dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,
    CubeHeaderInstall.bankStop,CubeHeaderInstall.Inputs.packetBase,Layout.heads,Layout.nodes,Layout.demands,
    Layout.cableMean,Layout.dataMean,Layout.widthBase,Layout.ordinalBase,Layout.powerBase,Layout.groupWeights,
    Layout.teamTotals,Layout.ownerBase,Layout.pairDirectory,Layout.hostDirectory,Layout.records]
  omega

/-- Label initialization and every assignment preserve the whole region below
the label output, including both the raw demand directory and pin array. -/
theorem label_before (L : Layout) (l : LabelIndex.Layout) (p : LabelTrial.Frame)
    (before : ℕ → ℕ) (z c : ℕ) (rows : ℕ → List LabelTrial.Incident)
    (alloc : LabelIndex.Allocated l) (endpoints : LabelIndex.Endpoints l before)
    (heads : l.heads=L.heads) (labels : p.labels=L.publicBase) (bins : p.cables=L.cableMean ∧ p.data=L.dataMean)
    {x : ℕ} (hx : x < L.publicBase) :
    p.prefix z rows (LabelIndex.image l before).mem c x = before x := by
  obtain ⟨_,hh,hc,hd,_⟩ := L.group_order
  rw [p.prefix_off z rows _ c x]
  · exact (LabelIndex.image_view l before alloc endpoints).input x (heads ▸ hx.trans_le hh)
  · intro i _ eq
    unfold LabelTrial.Frame.cacheAddr at eq
    split at eq <;> omega
  · intro j _; rw [labels]; omega

/-- The directed-interval pass, positional powers, static declaration, dynamic
declaration and read-only minimum check all preserve the old low input. -/
theorem declaration_before (L : Layout) {l : NativeIntervals.Layout} {old directed : ℕ → ℕ}
    (image : l.Image old l.count directed) (wi : l.widths=L.widthBase) (oi : l.ordinals=L.ordinalBase)
    (bits broadcast : ℕ) {x : ℕ} (hx : x < L.header.header) :
    (L.header.decoder broadcast).finalImage (L.header.image L.n bits
      (CubePowers.image L.header.d L.powerBase (L.n+1) directed)) x = old x := by
  obtain ⟨low,_,_,_,hw,ho,hp,_⟩ := L.group_order
  rw [(L.header.decoder broadcast).finalOutside]
  · simp only [CubeHeaderInstall.Inputs.image,ite_eq_right (show ¬(L.header.header ≤ x ∧ x < L.header.header+13) by omega),
      CubePowers.image,ite_eq_right (show ¬(L.powerBase ≤ x ∧ x - L.powerBase < L.n+1) by omega)]
    apply image.outside <;> omega
  · change x ≠ L.header.header+5; omega
  · left; change x < L.header.header+13+L.header.entries; omega
  · left; change x < L.header.header+13+2*L.header.entries; omega

/-- Greedy scheduling, the two-word cell-bank installer and the pair-directory
traversal retain all earlier arrays, including the complete power table. -/
theorem scheduled_before (L : Layout) {g : GroupWeights.Layout} {team : TeamNative.Layout}
    {c : CellBanks.Layout} {p : PairDirectory.Layout} {old scheduled table : ℕ → ℕ}
    (weights : GroupWeights.ScheduleResult g team old scheduled)
    (pairs : PairDirectory.Image p (c.written scheduled c.cells) p.count table)
    (fields : g.weights=L.groupWeights ∧ team.totals=L.teamTotals ∧ team.owners=L.ownerBase ∧
      c.dest=L.hostDirectory ∧ p.table=L.pairDirectory) {x : ℕ} (hx : x < L.groupWeights) :
    table x = old x := by
  obtain ⟨_,_,_,_,_,_,_,_,tot,own,pair,cell,_⟩ := L.group_order
  obtain ⟨ws,ts,os,cs,ps⟩ := fields
  rw [pairs.outside x (.inl (by omega)),c.written_outside scheduled c.cells x (.inl (by omega))]
  exact weights.other x (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega)

/-- A word below the secondary header survives every native stage from
entry of the label chooser through the published pair directory, immediately
before the transmission data writer. -/
theorem before_data (L : Layout) (lab : LabelIndex.Layout) (choice : LabelTrial.Frame)
    (orig : ℕ → ℕ) (z : ℕ) (rows : ℕ → List LabelTrial.Incident)
    (alloc : LabelIndex.Allocated lab) (endpoints : LabelIndex.Endpoints lab orig)
    (heads : lab.heads=L.heads) (labels : choice.labels=L.publicBase)
    (bins : choice.cables=L.cableMean ∧ choice.data=L.dataMean)
    {interval : NativeIntervals.Layout} {directed : ℕ → ℕ}
    (image : interval.Image (choice.prefix z rows (LabelIndex.image lab orig).mem lab.cells) interval.count directed)
    (wi : interval.widths=L.widthBase) (oi : interval.ordinals=L.ordinalBase) (bits broadcast : ℕ)
    {g : GroupWeights.Layout} {team : TeamNative.Layout} {c : CellBanks.Layout} {p : PairDirectory.Layout}
    {scheduled table : ℕ → ℕ}
    (weights : GroupWeights.ScheduleResult g team ((L.header.decoder broadcast).finalImage
      (L.header.image L.n bits (CubePowers.image L.header.d L.powerBase (L.n+1) directed))) scheduled)
    (pairs : PairDirectory.Image p (c.written scheduled c.cells) p.count table)
    (fields : g.weights=L.groupWeights ∧ team.totals=L.teamTotals ∧ team.owners=L.ownerBase ∧
      c.dest=L.hostDirectory ∧ p.table=L.pairDirectory) {x : ℕ} (hx : x < L.header.header) :
    table x = orig x := by
  obtain ⟨low,_,_,_,_,_,power,group,_⟩ := L.group_order
  rw [scheduled_before L weights pairs fields (by omega),declaration_before L image wi oi bits broadcast hx]
  exact label_before L lab choice orig z lab.cells rows alloc endpoints heads labels bins (hx.trans_le low)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteDataLayouts.lean
section

/-! # Physical layouts of the two directories preceding the data writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube VPVNP.BurstRAM

/-- Cell receiving addresses, using the actual declared coordinate and its positional divisor. -/
def Layout.cellWriter (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) : CellBanks.Layout :=
  ⟨frame,a.cells,a.header.d,a.publicBase,a.ownerBase,a.hostDirectory,a.cellBank,a.cellStride,
    a.powerBase,a.header.header,controls,axis.val,a.header.d^axis.val⟩

/-- Three words per ordered pair of product labels in the public pair directory. -/
def Layout.pairWriter (a : Layout) (frame : ℕ) : PairDirectory.Layout :=
  ⟨frame,a.header.header,a.header.d,a.n+1,a.header.blocks,a.pairDirectory⟩

/-- Address ordering around the two native output directories. -/
theorem Layout.writer_order (a : Layout) :
    a.header.header+13 ≤ a.publicBase ∧ a.publicBase+a.cells ≤ a.groupWeights ∧
    a.groupWeights ≤ a.ownerBase ∧ a.ownerBase+a.header.d = a.pairDirectory ∧
    a.pairDirectory+3*a.alphabet^2 = a.hostDirectory ∧ a.hostDirectory+2*a.cells = a.records ∧
    a.records+7*a.maxRows ≤ a.pairBase ∧ a.pairBase ≤ a.stop := by
  obtain ⟨_,heads,_,_,_,_,power,_,_,_,_,_⟩ := a.group_order
  have hp : a.header.packetBase ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,CubeHeaderInstall.bankStop]
    omega
  dsimp only [CubeHeaderInstall.Inputs.packetBase] at hp
  refine ⟨by omega,?_,?_,rfl,rfl,rfl,?_,?_⟩
  · dsimp only [Layout.groupWeights,Layout.powerBase,Layout.ordinalBase,Layout.widthBase,Layout.dataMean,
      Layout.cableMean,Layout.demands,Layout.nodes,Layout.heads]; omega
  · dsimp only [Layout.ownerBase,Layout.teamTotals]; omega
  · dsimp only [Layout.pairBase,TableLayout.reserveEnd]; omega
  · dsimp only [Layout.stop,Layout.cellBank]; omega

/-- All field arithmetic of the cell-bank installer fits into the one physical arena. -/
theorem Layout.cellWriter_fits (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) {w : ℕ}
    (positive : 0 < a.header.d) (low : frame+112 ≤ a.header.header)
    (ctl : controls+10 < a.header.header) (room : a.stop < 2^w) :
    (a.cellWriter frame controls axis).Fits w := by
  obtain ⟨hh,lab,gw,own,pair,host,rec,stop⟩ := a.writer_order
  have hp : a.powerBase+(a.n+1) = a.groupWeights := rfl
  have ha := axis.isLt
  constructor <;> dsimp only [cellWriter] <;> first | exact positive | exact pow_pos positive _ | exact room | omega

/-- The same allocator also covers unscaled pair ranks, binary vertex numbers, and
all scaled packet ordinals, even if no physical blocks are required. -/
theorem Layout.pairWriter_fits (a : Layout) (frame : ℕ) {w : ℕ}
    (two : 2 ≤ a.header.d) (bank : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s)
    (low : frame+112 ≤ a.header.header) (room : a.stop < 2^w) : (a.pairWriter frame).Fits w := by
  obtain ⟨hh,lab,gw,own,pair,host,rec,stop⟩ := a.writer_order
  have group : a.powerBase+(a.n+1) = a.groupWeights := rfl
  have positive : 0 < a.header.d := by omega
  have sym : a.header.d ≤ a.alphabet := by
    exact (pow_one a.header.d ▸ Nat.pow_le_pow_right positive (by omega : 1 ≤ a.n+1))
  have binary : 2^(a.n+1) ≤ a.alphabet := Nat.pow_le_pow_left two _
  have alph : 0 < a.alphabet := pow_pos positive _
  have small := Nat.le_mul_of_pos_right a.alphabet alph
  have square := Nat.mul_le_mul sym sym
  have pkt : a.packetEnd ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank]; omega
  have used := Nat.le_mul_of_pos_right ((a.alphabet*a.alphabet)*2*a.header.blocks) bank
  have exactEnd : a.packetEnd = a.header.packetBase + (a.alphabet*a.alphabet)*2*a.header.blocks*
      Cube.Tally.bankWidth a.n a.b a.h a.K a.s := by simp [Layout.packetEnd,CubeHeaderInstall.bankStop,mul_pow,Layout.alphabet]
  have count : (a.pairWriter frame).count = a.alphabet*a.alphabet := rfl
  rw [pow_two] at pair
  refine ⟨positive,?_,?_,?_,?_,?_,?_,?_⟩
  · change a.n+1 < _; omega
  · change a.header.d*a.header.d < _; omega
  · change 2^(a.n+1) < _; omega
  · change 2*((a.pairWriter frame).count)*(a.header.blocks+1) < _
    rw [count,Nat.mul_add,Nat.mul_one,Nat.mul_comm 2 (a.alphabet*a.alphabet)]
    omega
  · change a.pairDirectory+3*((a.pairWriter frame).count) < _
    rw [count]; omega
  · change frame+91 < _; omega
  · change a.header.header+7 < _; omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportDirectoryAllocation.lean
section

/-! # Allocating the true compact owner rows of the native report directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open DiagonalTallyAllocation RoutingISA TypedTaskBuilder Packing.BundleDirectory

/-- The address column produced by the receiving-bank installer is indexed by the
same global cell number used by the compact owner scan. -/
theorem writtenBankAddresses (banks : CellBanks.Layout) (rows : CellControlRows.Layout) (raw : ℕ → ℕ)
    (C : ℕ) (base : rows.banks=banks.dest) (cells : C ≤ banks.cells) (c : Fin C) :
    banks.written raw banks.cells (rows.banks+2*c.val+1)=banks.bank c.val := by
  rw [base]
  exact (banks.written_at raw (c.isLt.trans_le cells)).2

/-- The actual six-word owner directory, including its original supplied-width
column and stable bottom rows, meets all persistent report allocation bounds. -/
theorem allocation_le (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (frame control h H body zeroAddr : ℕ)
    (bind : Bindings pre d rows (reportLayout pre post frame control h H body zeroAddr))
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (raw : ℕ → ℕ) (counts : ℕ → Fin post.bound.gadgets → Fin post.bound.countWidth → Bool)
    (physical : d.cells ≤ banks.cells) (bankCells : banks.cells ≤ pre.bound.cells) (postCells : post.bound.cells=pre.bound.cells)
    (frameBefore : frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (preBefore : pre.limit ≤ post.start) (bankTable : rows.banks+2*d.cells ≤ pre.start)
    (offsetTable : rows.offsets+2*rows.cables+d.cells ≤ pre.start)
    (bankWords : ∀ c : Fin d.cells, raw (rows.banks+2*c.val+1)=banks.bank c.val)
    (receiveRoom : ∀ c : Fin d.cells, raw (rows.offsets+2*rows.cables+c.val)+
      (post.bound.gadgets*post.bound.countWidth+weightedCopies ((sourceRows owner c.val).map source)) ≤ banks.stride)
    (supp : ∀ c : Fin d.cells, supplementWords ((sourceRows owner c.val).map source) ≤ pre.bound.supplementStride)
    (bundleLimit : d.bundles ≤ post.bound.bundles) (marks : ∀ r, (source r).positions.length ≤ post.bound.marked)
    (copies : (∑ r, (source r).useCount) ≤ post.bound.uses) :
    let l := reportLayout pre post frame control h H body zeroAddr
    let mem := grouped d owner source raw
    ReportAllocation pre post banks l (directoryCells d rows l owner source mem counts) post.reportCursor := by
  intro l mem
  let cs := directoryCells d rows l owner source mem counts
  let team (i : Fin d.cells) := rows.owner mem i.val
  have len : cs.length=rows.before mem rows.cells := List.length_ofFn
  let e := (finCongr len).trans ((ownedOrder rows.toLayout mem).symm.trans
    (Equiv.subtypeEquiv (p := fun c : Fin rows.cells => rows.owner mem c.val=rows.team)
      (q := fun c : Fin d.cells => team c=rows.team) (finCongr bind.cells) (fun _ => Iff.rfl)))
  have cell (i : Fin cs.length) :
      cs[i]=directoryCell d rows l owner source mem counts (e i).val.val := by
    have hi : i.val < rows.before mem rows.cells := len ▸ i.isLt
    change (directoryCells d rows l owner source mem counts)[i.val] = _
    simp only [directoryCells,List.getElem_ofFn,globalCell,dite_eq_left hi]
    rfl
  have low (a : ℕ) (ha : a<pre.start) : mem a=raw a := by
    have rl : pre.start ≤ pre.ranges := by
      simp only [BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,
        BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
      omega
    have ol : pre.ranges ≤ pre.bundleTable := Nat.le_add_right ..
    exact d.image_outside _ _ _ _ (Or.inl (ha.trans_le (rl.trans bind.ranges.ge)))
      (Or.inl (ha.trans_le (rl.trans (ol.trans bind.output.ge))))
  apply ReportAllocation.of_sourceRows_le pre post banks frame control h H body zeroAddr cs owner team
    rows.team e source (fun i => congrArg ReportCell.number (cell i))
    (fun i => congrArg ReportCell.bundles (cell i)) physical bankCells postCells frameBefore bankBefore preBefore
    _ supp bundleLimit marks copies
  intro c hc
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
  let i : Fin cs.length := ⟨j,hj⟩
  change cs[i].external=banks.bank cs[i].number ∧ cs[i].supplied+cs[i].tailWidth ≤ banks.stride
  rw [cell i]
  let n := (e i).val
  have hn := n.isLt
  have bank := low (rows.banks+2*n.val+1) (by omega)
  have offset := low (rows.offsets+2*rows.cables+n.val) (by omega)
  exact ⟨bank.trans (bankWords n),by
    change mem (rows.offsets+2*rows.cables+n.val)+
      (post.bound.gadgets*post.bound.countWidth+weightedCopies ((sourceRows owner n.val).map source)) ≤ banks.stride
    rw [offset]
    exact receiveRoom n⟩

/-- The equal-capacity report directory is a specialization of the physical allocation. -/
theorem allocation (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (frame control h H body zeroAddr : ℕ)
    (bind : Bindings pre d rows (reportLayout pre post frame control h H body zeroAddr))
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (raw : ℕ → ℕ) (counts : ℕ → Fin post.bound.gadgets → Fin post.bound.countWidth → Bool)
    (bankCells : banks.cells=pre.bound.cells) (postCells : post.bound.cells=pre.bound.cells)
    (frameBefore : frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (preBefore : pre.limit ≤ post.start) (bankTable : rows.banks+2*d.cells ≤ pre.start)
    (offsetTable : rows.offsets+2*rows.cables+d.cells ≤ pre.start)
    (bankWords : ∀ c : Fin d.cells, raw (rows.banks+2*c.val+1)=banks.bank c.val)
    (receiveRoom : ∀ c : Fin d.cells, raw (rows.offsets+2*rows.cables+c.val)+
      (post.bound.gadgets*post.bound.countWidth+weightedCopies ((sourceRows owner c.val).map source)) ≤ banks.stride)
    (supp : ∀ c : Fin d.cells, supplementWords ((sourceRows owner c.val).map source) ≤ pre.bound.supplementStride)
    (bundleLimit : d.bundles ≤ post.bound.bundles) (marks : ∀ r, (source r).positions.length ≤ post.bound.marked)
    (copies : (∑ r, (source r).useCount) ≤ post.bound.uses) :
    let l := reportLayout pre post frame control h H body zeroAddr
    let mem := grouped d owner source raw
    ReportAllocation pre post banks l (directoryCells d rows l owner source mem counts) post.reportCursor :=
  allocation_le pre post banks d rows frame control h H body zeroAddr bind owner source raw counts
    (bankCells ▸ bind.cellLimit) bankCells.le postCells frameBefore bankBefore preBefore bankTable offsetTable
    bankWords receiveRoom supp bundleLimit marks copies

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepReportDirectory.lean
section

/-! # Seeding the native report tape from the two physical owner directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA DiagonalTallyAllocation VPVNP.BurstRAM
open private published_read data_banks from OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

variable {w description : ℕ} {pub : Arg → Word w} {m : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {l : ReportLayout} {q : ReportCursor}
    (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (raw : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)

private theorem publishedSeed (bind : Bindings pre d rows l) (seed : l.seed q (raw (l.frame+90)) raw)
    (controlBefore : l.control+28 ≤ banks.bankStart) (controlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (frameBefore : l.frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart ≤ pre.start) :
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    l.seed q cs.length (rows.published middle) := by
  intro middle cs
  have cuts := data_banks d rows l bind
  have keep (a : ℕ) (ha : a<pre.start) (ne : a≠l.frame+90) : rows.published middle a=raw a := by
    rw [published_read _ _ _ (by simp only [CellControlRows.Layout.outputs,bind.frame]; omega)]
    exact d.image_outside _ raw d.cells a (.inl (by omega)) (.inl (by omega))
  have fr (j : ℕ) (hj : j<96) (hn : j≠90) := keep (l.frame+j) (by omega) (by omega)
  have ct (j : ℕ) (hj : j<28) := keep (l.control+j) (by omega) (by omega)
  obtain ⟨p92,_,p95,p81,p44,c17,c19,c22,c23,c24,c25,c26,c27⟩ := seed
  refine ⟨(fr 92 (by decide) (by decide)).trans p92,?_,(fr 95 (by decide) (by decide)).trans p95,
    (fr 81 (by decide) (by decide)).trans p81,(fr 44 (by decide) (by decide)).trans p44,
    (ct 17 (by decide)).trans c17,(ct 19 (by decide)).trans c19,(ct 22 (by decide)).trans c22,
    (ct 23 (by decide)).trans c23,(ct 24 (by decide)).trans c24,(ct 25 (by decide)).trans c25,
    (ct 26 (by decide)).trans c26,(ct 27 (by decide)).trans c27⟩
  simp [CellControlRows.Layout.published,bind.frame,cs,directoryCells]

/-- The original frame pointers and private site receipts give the native tape
bijection at the end of stable bundle grouping and compact owned-row publication.
Slot 90 is obtained from the actual number of owned cells at this return. -/
theorem preparedInput_owned (bind : Bindings pre d rows l) (fp : (pub 0).val=l.frame)
    (seed : l.seed q (raw (l.frame+90)) raw) (rowRoom : rows.Room w) (ctl : l.ScannerControls raw)
    (controlBefore : l.control+28 ≤ banks.bankStart) (controlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (∃ c∈directoryCells d rows l owner source (grouped d owner source raw) counts, (owner j).val=c.number) →
      (source j).delivered l description raw ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w)
    (rawRoom : l.fieldWidth+l.bodyCap<2^w) (space : post.fresh<2^w) :
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w) →
      readings m=rows.published middle → PreparedReportInput pub m cs q description := by
  intro middle cs alloc slots privateEnd image
  have data := physicalInput_owned d rows l owner source bind w description raw counts rowRoom ctl controlBefore
    controlFrame receipt alloc slots
  have ready := publishedSeed d rows owner source raw counts bind seed controlBefore controlFrame alloc.frameBefore
    (Nat.le_trans (Nat.le_add_right ..) alloc.bankBefore)
  exact alloc.preparedInput fp (image ▸ ready) (image ▸ data) slots controlBefore privateEnd width coords rawRoom space

/-- The seed also applies to a memory carrying the full site catalog. -/
theorem preparedInput (bind : Bindings pre d rows l) (fp : (pub 0).val=l.frame)
    (seed : l.seed q (raw (l.frame+90)) raw) (rowRoom : rows.Room w) (ctl : l.ScannerControls raw)
    (controlBefore : l.control+28 ≤ banks.bankStart) (controlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description raw ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w)
    (rawRoom : l.fieldWidth+l.bodyCap<2^w) (space : post.fresh<2^w) :
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w) →
      readings m=rows.published middle → PreparedReportInput pub m cs q description :=
  preparedInput_owned d rows owner source raw counts bind fp seed rowRoom ctl controlBefore controlFrame
    (fun j _ => receipt j) width coords rawRoom space

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

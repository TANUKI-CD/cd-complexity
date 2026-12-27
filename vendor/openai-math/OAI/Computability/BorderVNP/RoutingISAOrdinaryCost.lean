-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.TransmissionExteriorWire
import OAI.Computability.BorderVNP.RoutingISACallInversion
import OAI.Computability.BorderVNP.TeamBurstCallbackReplay
import OAI.Computability.BorderVNP.TransmissionISA
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.RoutingISAAddress
import OAI.Computability.BorderVNP.DiagonalResidueRAM
import Mathlib.Data.List.OfFn

-- OAI/Computability/BorderVNP/RoutingISAAdviceInput.lean
section

/-! # The advice array contains bits of the actual initialized processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {f : BroadcastFrame} {a : AdviceLayout} {L : Pins.Layout}
  {pub : Arg → Word w} {m : Memory w}

private theorem same_geometry (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) :
    f.processors = L.processors ∧ f.literal = L.literal ∧ f.stride = L.stride := by
  obtain ⟨_,teams,proc,lit,link,_,_⟩ := broadcast
  refine ⟨proc.symm.trans pins.processors,lit.symm.trans pins.literal,?_⟩
  rw [BroadcastFrame.stride,Pins.Layout.stride,Pins.Layout.offset,teams.symm.trans pins.teams,
    lit.symm.trans pins.literal,link.symm.trans pins.link]
  omega

/-- A physical advice word is the actual specified bit of the specified
processor's original literal field, including program-prefix bits. -/
theorem AdviceLayout.src_literal {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (i : Fin L.processors)
    (j : Fin L.literal) (off : j.val = a.offset) :
    m (a.src f i) = TeamTapeInputEmit.headerWord w (r.literal i) j := by
  have h := (same_geometry broadcast pins).2.2
  simpa only [src,h,← off] using input.literal i j

private theorem headerWord_lt_two (bits : List Bool) (i : ℕ) :
    (TeamTapeInputEmit.headerWord w bits i).val < 2 := by
  have hb : (bits[i]?.getD false).toNat ≤ 1 := by cases (bits[i]?.getD false) <;> decide
  change (bits[i]?.getD false).toNat % 2^w < 2
  exact (Nat.mod_le ..).trans_lt (by omega)

/-- Every source word of the fitted copy is Boolean by the initialized tape
layout; no separate advice-bit premise is needed. -/
theorem AdviceLayout.source_bits {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (room : a.Fits f w (pub 0).val) :
    ∀ i < a.count, readings m (a.src f i) < 2 := by
  intro i hi
  obtain ⟨procs,lit,_⟩ := same_geometry broadcast pins
  let k : Fin L.processors := ⟨i,procs ▸ hi.trans_le room.count⟩
  let j : Fin L.literal := ⟨a.offset,lit ▸ room.literal⟩
  change (m (a.src f k)).val < 2
  rw [AdviceLayout.src_literal broadcast pins input k j rfl]
  exact headerWord_lt_two (r.literal k) j

/-- The accepted startup execution copies bits from the actual parser fields
to consecutive destination addresses and preserves every other physical word. -/
theorem readLiteralAdvice_processorFields (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (r : Pins.ProcessorFields L) (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) (input : r.ContainsInput m)
    (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧
        (∀ j : Reg, j.val < 30 → z.reg j = (s j).val) ∧
        ∀ i : Fin L.processors, i.val < a.count → ∀ j : Fin L.literal, j.val = a.offset →
          z.mem (a.dst+i) = (TeamTapeInputEmit.headerWord w (r.literal i) j).val) := by
  apply (readLiteralAdvice_test f a pub macros s m broadcast fields fit room
    (AdviceLayout.source_bits broadcast pins input room)).mono le_rfl Iff.rfl
  rintro z ⟨hm,hr⟩
  refine ⟨hm,hr,?_⟩
  intro i hi j off
  rw [hm,a.copied_at f (readings m) hi]
  exact congrArg Fin.val (AdviceLayout.src_literal broadcast pins input i j off)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSiteAdvice.lean
section

/-! # Reading the distributed reference index from the physical signed processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins

variable {p reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- Absolute literal offset of the distributed advice bit on every processor, after its
program prefix, four compact startup parameters, and padded control metadata. -/
noncomputable def adviceOffset (r w n : ℕ) : ℕ :=
  (programPrefix (TeamSite.Processor.machine P lib)).length + cutWidth n + setupWidth (w+1) n +
    prefixCapacity r k reg w n

/-- Absolute advice-bit offset of an arbitrary physically installed interpreter. -/
noncomputable def adviceOffsetWith (r k reg w n : ℕ) : ℕ :=
  (programPrefix physical).length + cutWidth n + setupWidth (w+1) n + prefixCapacity r k reg w n

/-- The actual word loaded from the common literal offset encodes this processor's chosen
advice bit, including at the first owner and at sites with a second virtual block. -/
theorem literal_adviceWith (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    TeamTapeInputEmit.headerWord w (F.literal j) (adviceOffsetWith physical r k reg w n) =
      TeamTapeInputEmit.word w (S.advice u j).toNat := by
  intro G F
  let pr := physical
  let stride := entryStride pr (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let first := programPrefix pr ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let last := payload (S.publicWords u) S.block S.limit S.burst
    (S.start P u) j e n (S.advice u j) (S.free u j)
  have split : F.literal j = first ++ last := by
    change programPrefix pr ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,last,List.append_assoc]
  have length : adviceOffsetWith physical r k reg w n = first.length + prefixCapacity r k reg w n := by
    simp [first,adviceOffsetWith,pr,cutWidth,length_setupBits,TeamTapeInput.length_parameters,Nat.add_assoc]
  have bit : last[prefixCapacity r k reg w n]? = some (S.advice u j) := payload_advice ..
  simp only [TeamTapeInputEmit.headerWord, split, length, List.getElem?_append_right (by omega :
    first.length ≤ first.length+prefixCapacity r k reg w n), Nat.add_sub_cancel_left,bit,Option.getD_some]

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem literal_advice (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    TeamTapeInputEmit.headerWord w (F.literal j) (adviceOffset P lib r w n) =
      TeamTapeInputEmit.word w (S.advice u j).toNat :=
  literal_adviceWith (TeamSite.Processor.machine P lib) P S d link n e fit u j pin ext ibase hbase starbase

/-- After the real native gather, all addressed words of the copied packet have the
actual assigned literal bits; outside the packet the original memory is retained. -/
theorem gather_adviceWith (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P S d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    f.At (readings pub) (readings mem) → Frame L (readings pub) (readings mem) → F.ContainsInput mem →
    A.At (readings pub) (readings mem) → f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    A.offset = adviceOffsetWith physical r k reg w n →
    TestRun pub mac readLiteralAdvice s mem (literalAdviceSetup.slots+A.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = A.copied f (readings mem) A.count ∧
        ∀ i : Fin r, i.val < A.count → z.mem (A.dst+i.val) = (TeamTapeInputEmit.word w (S.advice u i).toNat).val) := by
  intro G L F broadcast pins input fields frameRoom room off
  have lit : f.literal = L.literal := broadcast.2.2.2.1.symm.trans pins.literal
  have literal : A.offset < L.literal := lit ▸ room.literal
  have result := readLiteralAdvice_processorFields mac s F broadcast pins input fields frameRoom room
  apply result.mono le_rfl Iff.rfl
  rintro z ⟨image,_,copied⟩
  refine ⟨image, fun i hi => ?_⟩
  let j : Fin L.literal := ⟨A.offset,literal⟩
  have loaded := copied i hi j rfl
  have bit := literal_adviceWith physical P S d link n e fit u i pin ext ibase hbase starbase
  change z.mem (A.dst+i.val) = (TeamTapeInputEmit.headerWord w (F.literal i) A.offset).val at loaded
  rw [off] at loaded
  exact loaded.trans (congrArg Fin.val bit)

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem gather_advice (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiring P lib S d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    f.At (readings pub) (readings mem) → Frame L (readings pub) (readings mem) → F.ContainsInput mem →
    A.At (readings pub) (readings mem) → f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    A.offset = adviceOffset P lib r w n →
    TestRun pub mac readLiteralAdvice s mem (literalAdviceSetup.slots+A.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = A.copied f (readings mem) A.count ∧
        ∀ i : Fin r, i.val < A.count → z.mem (A.dst+i.val) = (TeamTapeInputEmit.word w (S.advice u i).toNat).val) :=
  gather_adviceWith (TeamSite.Processor.machine P lib) P S d link n e fit u pin ext ibase hbase starbase pub mac s mem f A

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionReferencePacket.lean
section

/-! # The advised reference index in the literal packet of §11 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins
open private wordData_length from OAI.Computability.BorderVNP.DiagonalRemainingRequest

/-- The three consecutive parts of the physical advice packet. The frame extension
has one word for each field from 31 through 111 inclusive. -/
structure ReferencePacket (w d : ℕ) where
  /-- Header, gates and input addresses of the signed residue-entry routine. -/
  entry : List (Word w)
  /-- The 81 scalar words installed after the fixed boot frame. -/
  extension : Fin 81 → Word w
  /-- The chosen matrix-index coordinate H*. -/
  reference : Fin d → Bool

variable {w d : ℕ}

/-- Number of packed bits preceding the reference index. -/
def ReferencePacket.offset (p : ReferencePacket w d) : ℕ := w * (p.entry.length+81)

/-- The entry data and extension words precede the unmodified reference-index bits. -/
def ReferencePacket.bits (p : ReferencePacket w d) : List Bool :=
  (p.entry ++ List.ofFn p.extension).flatMap wordBits ++ List.ofFn p.reference

private theorem packetPrefix_length (p : ReferencePacket w d) :
    ((p.entry ++ List.ofFn p.extension).flatMap wordBits).length = p.offset := by
  rw [wordData_length, List.length_append, List.length_ofFn, ReferencePacket.offset, Nat.mul_comm]

/-- The reference field occupies exactly the last `d` bits. -/
theorem ReferencePacket.bits_length (p : ReferencePacket w d) : p.bits.length = p.offset+d := by
  rw [ReferencePacket.bits,List.length_append,packetPrefix_length,List.length_ofFn]

/-- Reading the addressed advice bit in the reference field returns its genuine index bit. -/
theorem ReferencePacket.reference_at (p : ReferencePacket w d) (i : Fin d) :
    p.bits[p.offset+i.val]? = some (p.reference i) := by
  rw [ReferencePacket.bits,List.getElem?_append_right (by rw [packetPrefix_length]; omega),
    packetPrefix_length,Nat.add_sub_cancel_left]
  simp

variable {pc reg k routines m g R r a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- Pin one real literal bit per processor to the corresponding packet position.
Outside the packet the designated position is canonically zero. -/
def SiteData.withPacket (pack : Fin (R+1) → ReferencePacket w d) : SiteData R r reg k w a :=
  { S with advice := fun u j => (pack u).bits[j.val]?.getD false }

/-- The native gather installs every reference bit of H* at the frame's starbase.
The reference contents are derived from the actual pinned literal assignments. -/
theorem gather_reference (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    f.At (readings pub) (readings mem) → Frame L (readings pub) (readings mem) → F.ContainsInput mem →
    A.At (readings pub) (readings mem) → f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    A.offset = adviceOffset P lib r w n → (pack u).offset+d ≤ A.count →
    starbase = A.dst + (pack u).offset →
    TestRun pub mac readLiteralAdvice s mem (literalAdviceSetup.slots+A.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = A.copied f (readings mem) A.count ∧
        ∀ i : Fin d, z.mem (starbase+i.val) = (TeamTapeInputEmit.word w ((pack u).reference i).toNat).val) := by
  intro G L F broadcast pins physical fields room fits off count star
  have installed := gather_advice P lib (S.withPacket pack) d link n e fit u pin ext ibase hbase starbase
    pub mac s mem f A broadcast pins physical fields room fits off
  have procs : f.processors = r := broadcast.2.2.1.symm.trans pins.processors
  have enough : A.count ≤ r := procs ▸ fits.count
  apply installed.mono le_rfl Iff.rfl
  rintro z ⟨image, allBits⟩
  refine ⟨image, fun i => ?_⟩
  have hval := i.isLt
  have hi : (pack u).offset+i.val < A.count := by omega
  let j : Fin r := ⟨(pack u).offset+i.val, hi.trans_le enough⟩
  have atSite := allBits j hi
  rw [star,Nat.add_assoc]
  change z.mem (A.dst+j.val) = _
  rw [atSite]
  change (TeamTapeInputEmit.word w ((pack u).bits[(pack u).offset+i.val]?.getD false).toNat).val = _
  rw [(pack u).reference_at, Option.getD_some]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedDispatch.lean
section

/-! # The trusted native macro call inside the actual signed site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape UniversalMachine TeamPrivateFragment TeamPrivateTape

variable {p reg k routines m g : ℕ} {Q Γ : Type}

/-- The ordinary site control and stack bank are widened by the timer's one symbol tape.
Its initial bits are installed only by the private call's trusted reset code. -/
noncomputable def extend (M : Macro Q Γ m g) (mark : Γ) : Macro Q Γ (m+1) g :=
  ⟨M.alphabet,M.digit,M.inputTape.succ,TeamPrivateTimeout.table M.alphabet.blank mark M.table,M.start⟩

/-- The outer site states and the private call's real finite control have distinct labels.
The return state remembers exactly the signed continuation and the post-probe program counter. -/
inductive Label (P : TeamOpcode.Program p reg k routines) (Q : Type) (m g : ℕ) where
  | site (q : Processor.Label P Q (m+1) g)
  | call (last : Bool) (sign : Option Bool) (routine : Fin routines) (pc : Fin p)
      (q : TeamPrivateMeterCall.Control Q m g)

noncomputable instance (P : TeamOpcode.Program p reg k routines) [Fintype Q] : Fintype (Label P Q m g) :=
  derive_fintype% _

variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (mark : Fin routines → Γ)

/-- Actual call-site program. The burst callback has already populated its physical input
stack when it reaches `.load .start`. All private returns pass through the original signed
resume code, including timeout and zero-weight results. -/
noncomputable def code : StackCode (TeamClocked.Port (Layout.Port reg k ((m+1)*g))) (Label P Q m g)
  | .site (.block (.loop last (.privateCall sg j pc (.load .start)))) =>
    .goto (.call last sg j pc (.load .start))
  | .site q => (Processor.code P (fun j => extend (lib j) (mark j)) q).rename TeamClocked.Port.user Label.site
  | .call last sg j pc (.result out) => .goto (.site (.block (.loop last (.privateCall sg j pc (.result out)))))
  | .call last sg j pc q => (TeamPrivateMeterCall.code (lib j) (mark j) q).rename
      (TeamPrivateMeterCall.wired reg k m g) (.call last sg j pc)

/-- The finite sign of a completed timed processor, inherited from its real sorter. -/
def negative : Label P Q m g → Bool
  | .site q => Processor.negative q
  | .call .. => false

/-- The fixed universal-machine description actually placed before the processor input.
Its clock preparation reads the word containing this very description. -/
noncomputable def machine [Fintype Q] : Program :=
  TrustedClock.machine Layout.input (code P lib mark) (negative P) (.site Processor.start)

/-- Every ordinary site instruction except entry to a private macro retains its original
continuations and stack actions in the larger physical bank. -/
theorem site_row (q : Processor.Label P Q (m+1) g)
    (ordinary : ∀ last sg j pc, q ≠ .block (.loop last (.privateCall sg j pc (.load .start)))) :
    code P lib mark (.site q) =
      (Processor.code P (fun j => extend (lib j) (mark j)) q).rename TeamClocked.Port.user Label.site := by
  cases q <;> try rfl
  rename_i q
  cases q <;> try rfl
  rename_i last q
  cases q <;> try rfl
  rename_i sg j pc q
  cases q <;> try rfl
  rename_i q
  cases q <;> first | rfl | exact False.elim (ordinary last sg j pc rfl)

/-- At the actual burst continuation the timed dispatcher, loader, native reset,
clocked symbol-table execution and signed return are one replay, including the
private choice suffix and restored unary template. -/
theorem run_call (last : Bool) (sg : Option Bool) (j : Fin routines) (pc : Fin p)
    (bs : List Bool) (N : ℕ) {steps choices out tracks}
    (native : Run (trackTable (lib j).alphabet (TeamPrivateTimeout.table (lib j).alphabet.blank (mark j) (lib j).table))
      steps (lib j).start (TeamPrivateMeterCall.timedInput (lib j) (mark j) bs N) choices out tracks)
    (suffix : List Bool) (base : Stacks (TeamClocked.Port (Layout.Port reg k ((m+1)*g))))
    (ready : ∀ a, base (TeamPrivateMeterCall.wired reg k m g a) = TeamPrivateMeterCall.initial bs N a) :
    StackRuns (replay (code P lib mark)) (TeamPrivateMeterCall.steps bs N steps tracks + 2)
      (.site (.block (.loop last (.privateCall sg j pc (.load .start)))),choices++suffix) base
      (.site (.block (.loop last (.privateCall sg j pc (.result out)))),suffix)
      (installStacks (TeamPrivateMeterCall.wired reg k m g) base (TeamPrivateMeterCall.finished N)) := by
  let label := Label.call (P := P) (Q := Q) (m := m) (g := g) last sg j pc
  have call := TeamPrivateMeterCall.run_wired (lib j) (mark j) bs N native suffix (code P lib mark) label base ready
    (fun q h => by cases q <;> first | rfl | simp [TeamPrivateMeterCall.code] at h)
  have enter : StackStep (replay (code P lib mark))
      (.site (.block (.loop last (.privateCall sg j pc (.load .start)))),choices++suffix) base
      (label (.load .start),choices++suffix) base := .goto rfl
  let endBank := installStacks (TeamPrivateMeterCall.wired reg k m g) base (TeamPrivateMeterCall.finished N)
  have leave : StackStep (replay (code P lib mark)) (label (.result out),suffix) endBank
      (.site (.block (.loop last (.privateCall sg j pc (.result out)))),suffix) endBank := .goto rfl
  exact .cons enter (call.trans (.cons leave (.nil ..)))

/-- All pre-loop physical site steps can be replayed after the native n^25 startup.
The old stack bank is embedded without modifying the trusted template. -/
theorem prelude_run {t q bank} (raw : List Bool)
    (old : StackRuns (Processor.code P (fun j => extend (lib j) (mark j))) t Processor.start
      (StackCompiler.labeledInput Layout.input raw) q bank) (early : ¬ TrustedClock.afterStartup P q) :
    let installed := TrustedClock.installed (Layout.input (r := reg) (k := k) (d := (m+1)*g)) raw
    StackRuns (code P lib mark) t (.site Processor.start) installed (.site q)
      (installStacks TeamClocked.Port.user installed bank) := by
  intro installed
  have run := TrustedClock.lift_prelude P _ (code P lib mark) TeamClocked.Port.user
    (fun _ _ => TeamClocked.Port.user.inj) Label.site installed (fun z hz =>
      site_row P lib mark z fun last sg j pc eq => hz (eq ▸ (by trivial))) old early
  have init := (TrustedClock.installed_fields (Layout.input (r := reg) (k := k) (d := (m+1)*g)) raw).1
  have same := installStacks_eq (ports := TeamClocked.Port.user) (fun _ _ => TeamClocked.Port.user.inj) installed _ (congrFun init)
  rwa [same] at run

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedBoundary.lean
section

/-! # The physical private-call input and signed return on the site's ordinary stacks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape TeamPrivateFragment
variable {p reg k routines m g : ℕ} {Q Γ : Type}
local notation "Bank" => Stacks (TeamClocked.Port (Layout.Port reg k ((m+1)*g)))

/-- The only additional state needed when a real burst has placed its probe values on
the usual private input stack. The private-template stack is the output of the trusted
site initialization and the three extra scratch stacks start empty. -/
def MeterReady (b : Bank) (N : ℕ) : Prop :=
  b (.tally .fuel) = List.replicate N true ∧ b (.reader .tmp) = [] ∧
    b (.reader .input) = [] ∧ b (.reader .size) = []

/-- Installing ordinary site stacks preserves the clock template and every reset
scratch word. -/
theorem MeterReady.install {b : Bank} {N : ℕ} (ready : MeterReady b N)
    (ordinary : Stacks (Layout.Port reg k ((m+1)*g))) :
    MeterReady (installStacks TeamClocked.Port.user b ordinary) N := by
  simpa [MeterReady,installStacks] using ready

/-- The template and reset scratch are supplied by measuring the entire actual raw word. -/
theorem installed_ready (raw : List Bool) :
    MeterReady (TrustedClock.installed (Layout.input (r := reg) (k := k) (d := (m+1)*g)) raw) (raw.length^25) := by
  have h := TrustedClock.installed_fields (Layout.input (r := reg) (k := k) (d := (m+1)*g)) raw
  exact ⟨h.2.2.1,h.2.2.2 _,h.2.2.2 _,h.2.2.2 _⟩

/-- At the callback, the ordinary burst words and trusted auxiliary state give the
whole input required by the private finite table, even for malformed probe data. -/
theorem ready_of_site {b : Bank} {N : ℕ} (bs : List Bool) (meter : MeterReady b N)
    (native : b ∘ TeamClocked.Port.user ∘ Layout.site ∘ privateTape = TeamPrivateInput.initial bs) :
    ∀ x, b (TeamPrivateMeterCall.wired reg k m g x) = TeamPrivateMeterCall.initial bs N x := by
  rintro (_ | _ | _ | _ | i)
  · exact meter.1
  · exact meter.2.1
  · exact meter.2.2.1
  · exact meter.2.2.2
  · exact congrFun native i

/-- Each actual native return leaves the true per-site template ready for the next
burst and empties the three reset scratch stacks. -/
theorem returned_ready (b : Bank) (N : ℕ) :
    MeterReady (installStacks (TeamPrivateMeterCall.wired reg k m g) b (TeamPrivateMeterCall.finished N)) N := by
  have read := installStacks_at (TeamPrivateMeterCall.wired_injective reg k m g) b (TeamPrivateMeterCall.finished N)
  exact ⟨read .template,read .copyScratch,read .meterRaw,read .meterScratch⟩

/-- All ordinary caller stacks equal the old bank with exactly its private workspace
cleared. This includes the data bit lanes and the timer's symbol lanes. -/
theorem return_user (b : Bank) (N : ℕ) :
    (installStacks (TeamPrivateMeterCall.wired reg k m g) b (TeamPrivateMeterCall.finished N)) ∘
        TeamClocked.Port.user =
      installStacks (Layout.site ∘ privateTape) (b ∘ TeamClocked.Port.user)
        (fun _ : TeamPrivateInput.NativePort (m+1) g => []) := by
  funext p
  by_cases h : ∃ i : TeamPrivateInput.NativePort (m+1) g, Layout.site (privateTape i) = p
  · obtain ⟨i,rfl⟩ := h
    exact (installStacks_at (TeamPrivateMeterCall.wired_injective reg k m g) b (TeamPrivateMeterCall.finished N)
      (.native i)).trans (installStacks_at (Layout.site_injective.comp privateTape_injective)
        (b ∘ TeamClocked.Port.user) (fun _ => []) i).symm
  · have absent : ∀ x, TeamPrivateMeterCall.wired reg k m g x ≠ .user p := by
      rintro (_|_|_|_|i) eq <;> first | exact h ⟨i,TeamClocked.Port.user.inj eq⟩ | cases eq
    have absent' : ∀ i : TeamPrivateInput.NativePort (m+1) g, (Layout.site ∘ privateTape) i ≠ p :=
      fun i eq => h ⟨i,eq⟩
    exact (installStacks_outside b (TeamPrivateMeterCall.finished N) absent).trans
      (installStacks_outside (b ∘ TeamClocked.Port.user) (fun _ => []) absent').symm

/-- A fixed native callback on any actual burst, including malformed words, consumes
a prefix of the supplied private choices, returns within the metered transition count,
and restores the physical clock for subsequent bursts. -/
theorem run_any (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
    (mark : Fin routines → Γ) (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j)
    (last : Bool) (sg : Option Bool) (j : Fin routines) (pc : Fin p) {w : ℕ} (vs : List (Word w))
    (N : ℕ) (supply : TeamSiteChoices.Supply) (suffix : List Bool) (b : Bank) (meter : MeterReady b N)
    (burst : b ∘ TeamClocked.Port.user ∘ Layout.site ∘ privateTape =
      TeamPrivateInput.initial (TeamPrivateCall.inputBits vs)) :
    ∃ used steps, used ≤ steps ∧ steps < N+1 ∧ ∃ (out : Option Bool) (tracks : Fin ((m+1)*g) → TeamPrivateTape.Track),
      (lib j).timedEval (mark j) N vs (TeamSiteChoices.takeBits supply used) = some (TeamPrivateCall.sign out) ∧
      let endBank := installStacks (TeamPrivateMeterCall.wired reg k m g) b (TeamPrivateMeterCall.finished N)
      StackRuns (replay (code P lib mark)) (TeamPrivateMeterCall.steps (m := m) (g := g) (TeamPrivateCall.inputBits vs) N steps tracks+2)
        (.site (.block (.loop last (.privateCall sg j pc (.load .start)))),TeamSiteChoices.takeBits supply used++suffix) b
        (.site (.block (.loop last (.privateCall sg j pc (.result out)))),suffix) endBank ∧ MeterReady endBank N := by
  obtain ⟨u,n,hu,hn,out,tr,run,eval⟩ := (lib j).timed_prefix_run (mark j) (distinct j) N vs supply
  exact ⟨u,n,hu,hn,out,tr,eval,run_call P lib mark last sg j pc (TeamPrivateCall.inputBits vs) N run suffix b
    (ready_of_site _ meter burst), returned_ready b N⟩

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPinsPositive.lean
section

/-! # Signs of the physical pin-handling branches -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Assembly whose returning instructions always contribute sign plus, even along private bit choices. -/
def Code.positive : Code → Bool
  | .call .. | .sign true => false
  | .seq a b | .choose a b | .ifEq _ _ a b | .ifLt _ _ a b => a.positive && b.positive
  | .whileLt _ _ a => a.positive
  | _ => true

private theorem positive_atom {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t : Bank w} {c : Code} {sgn : TeamRAM.Sign} {bs : List Bool} {old : List (Word w)}
    (hn : c.positive = true) (hc : c.isAtom = true)
    (ha : (c.atom pub macros s).advance bs old = some (t,sgn)) : sgn = .plus := by
  cases c <;> simp only [Code.positive, Code.isAtom, Bool.false_eq_true] at hc hn <;> try contradiction
  all_goals simp only [Code.atom] at ha
  case' binary => split at ha
  case' sign b => cases b <;> simp only [Code.positive, Bool.false_eq_true] at hn
  all_goals
    cases bs <;> cases old with
    | nil => simp_all [TeamRAM.Instr.advance]
    | cons a as => cases as <;> simp_all [TeamRAM.Instr.advance]

/-- Every recorded event of positive assembly contributes the multiplicative unit to its path weight. -/
theorem Runs.positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt c} (r : Runs pub macros c s m es t mt) (hn : c.positive = true) :
    ∀ e ∈ es, e.sign = .plus := by
  induction r with
  | atom hc _ ha => simpa using positive_atom hn hc ha
  | seq _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hn
    exact fun e he => (List.mem_append.mp he).elim (a ha e) (b hb e)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hn
    have h := ih (by split <;> assumption)
    simp_all [tick, choiceTick]
  | whileDone => simp [tick]
  | whileStep _ _ _ a b =>
    have h := a hn
    have j := b hn
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact (List.mem_append.mp he).elim (h e) (j e)

namespace Pins

/-- All chronological events in the preparation branch have positive sign. The fresh
guess for each index bit contributes unit weight. -/
theorem preparePins_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros preparePins s m es t mt) : ∀ e ∈ es, e.sign = .plus :=
  r.positive (by decide)

/-- All chronological events in the live-index equality test contribute unit weight. -/
theorem identityPins_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros checkIdentityPins s m es t mt) : ∀ e ∈ es, e.sign = .plus :=
  r.positive (by decide)

end Pins

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMAdvice.lean
section

/-!
# Semantics of the three-word gate records

A gate appended at the next fresh address preserves all preceding inputs and
wires. The initial memory may carry unrelated data outside the valuation bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w u v : ℕ}

/-- Word encoding of a bit on the external RAM. -/
def wordBit (w : ℕ) (b : Bool) : Word w := Fin.ofNat _ b.toNat

/-- A canonical bit has its own natural representative at every positive width. -/
theorem wordBit_val (hw : 1 < 2^w) (b : Bool) : (wordBit w b).val = b.toNat := by
  cases b <;> simp [wordBit, Nat.mod_eq_of_lt hw]

/-- The raw word arithmetic executed by one row. -/
def Row.value (r : Row) (m : Memory w) : Word w :=
  BinaryOp.bitXor.eval (BinaryOp.bitAnd.eval (m r.left) (m r.right)) (wordBit w r.invert)

private theorem bit_ops (hw : 1 < 2^w) (x y z : Bool) :
    BinaryOp.bitXor.eval (BinaryOp.bitAnd.eval (wordBit w x) (wordBit w y)) (wordBit w z) =
      wordBit w (Bool.xor (x && y) z) := by
  cases x <;> cases y <;> cases z <;>
    simp [BinaryOp.eval, wordBit, Nat.mod_eq_of_lt hw]

/-- The input and already materialized gate registers agree with the designated valuation. -/
def Knows {k : ℕ} (base : ℕ) (x : Fin u → Bool) (y : Fin v → Bool)
    (g : Fin k → Bool) (m : Memory w) : Prop :=
  ∀ r : Ref Bool (Fin u ⊕ Fin v) k,
    m (address base r) = wordBit w (r.read id (Sum.elim x y) g)

/-- All possible sources for a gate precede its destination. -/
theorem address_lt {k : ℕ} (base : ℕ) (r : Ref Bool (Fin u ⊕ Fin v) k) :
    address base r < gateBase base u v + k := by
  cases r with
  | const b => cases b <;> simp [address, gateBase] <;> omega
  | var i => cases i <;> simp [address, gateBase] <;> omega
  | gate i => simp [address]

/-- Evaluating two loads and the Boolean word operations computes the specified gate. -/
theorem gateRow_value {k base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {g : Fin k → Bool} {m : Memory w} (h : Knows base x y g m) (r : Gate (Fin u ⊕ Fin v) k) :
    (gateRow base r).value m = wordBit w (r.eval (Sum.elim x y) g) := by
  cases r with
  | and a b =>
    simp only [gateRow, Row.value, h a, h b, bit_ops hw, Bool.xor_false, Gate.eval]
  | not a =>
    simp only [gateRow, Row.value, h a, bit_ops hw, Bool.and_self, Bool.xor_true, Gate.eval]

/-- Writing the new gate bit extends the semantic invariant to its snoc. -/
theorem knows_snoc {k base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {g : Fin k → Bool} {m : Memory w} (h : Knows base x y g m) (r : Gate (Fin u ⊕ Fin v) k) :
    Knows base x y (Fin.snoc g (r.eval (Sum.elim x y) g))
      (Function.update m (gateBase base u v + k) ((gateRow base r).value m)) := by
  intro source
  cases source with
  | const b =>
    have hne : base + b.toNat ≠ gateBase base u v + k := (address_lt base (.const b : Ref Bool (Fin u ⊕ Fin v) k)).ne
    rw [address, Function.update_of_ne hne]
    exact h (.const b)
  | var i =>
    cases i with
    | inl i =>
      have hne : base + 2 + i.val ≠ gateBase base u v + k :=
        (address_lt base (.var (.inl i) : Ref Bool (Fin u ⊕ Fin v) k)).ne
      rw [address, Function.update_of_ne hne]
      exact h (.var (.inl i))
    | inr i =>
      have hne : base + 2 + u + i.val ≠ gateBase base u v + k :=
        (address_lt base (.var (.inr i) : Ref Bool (Fin u ⊕ Fin v) k)).ne
      rw [address, Function.update_of_ne hne]
      exact h (.var (.inr i))
  | gate i =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [address, Ref.read, gateRow_value hw h]
    · have hne : gateBase base u v + j.val ≠ gateBase base u v + k := by omega
      simp only [address, Fin.val_castSucc, Ref.read, Fin.snoc_castSucc, Function.update_of_ne hne]
      exact h (.gate j)

/-- Gate evaluation in physical memory, in increasing gate order. -/
def executeGates (base : ℕ) (m : Memory w) : {k : ℕ} → Program (Fin u ⊕ Fin v) k → Memory w
  | _, .nil => m
  | k+1, .snoc p r =>
    let prev := executeGates base m p
    Function.update prev (gateBase base u v + k) ((gateRow base r).value prev)

/-- At the end of the row scan the designated output is its Boolean circuit value. -/
theorem executeGates_correct {base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {m : Memory w} (h : Knows base x y Fin.elim0 m) {k : ℕ} (p : Program (Fin u ⊕ Fin v) k) :
    Knows base x y (p.run (Sum.elim x y)) (executeGates base m p) := by
  induction p with
  | nil => exact h
  | snoc p r ih => exact knows_snoc hw ih r

/-- Word-level projection to the verifier's final bit after shared-gate evaluation. -/
theorem read_output {base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {m : Memory w} (h : Knows base x y Fin.elim0 m) {k : ℕ} (c : Circuit (Fin u ⊕ Fin v) k) :
    executeGates base m c.program (address base c.output) = wordBit w (c.eval (Sum.elim x y)) :=
  executeGates_correct hw h c.program c.output

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMSteps.lean
section

/-!
# Executing one row of the residue interpreter

Symbolic execution of straight-line assembly computes the exact register bank,
memory, and chronological probe trace. It uses the native `Runs` relation,
including the identity of a binary guess and the old word observed by a store.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Result of one straight-line assembly fragment on a specified branch. -/
structure Effect (w : ℕ) where
  /-- Register bank at the next program counter. -/
  bank : Bank w
  /-- Shared memory at the next program counter. -/
  mem : Memory w
  /-- Ordinary and choice instructions in chronological order. -/
  trace : List (TeamRAM.Event w)

/-- Instructions used inside the three finite straight-line fragments. -/
def straight : Code → Bool
  | .constant .. | .copy .. | .load .. | .store .. | .nop => true
  | .binary op .. => !(op == .div || op == .mod)
  | .seq a b | .choose a b => straight a && straight b
  | _ => false

/-- Symbolic native execution of straight-line code, at a specified Boolean
branch. For a compound containing multiple guesses it chooses this bit at
each of them. The interpreter uses this only for fragments with at most one. -/
def effect {w : ℕ} (b : Bool) (s : Bank w) (m : Memory w) : Code → Effect w
  | .nop => ⟨s, m, [tick w]⟩
  | .constant d v => ⟨Function.update s d (Fin.ofNat _ v.val), m, [tick w]⟩
  | .copy d x => ⟨Function.update s d (s x), m, [tick w]⟩
  | .binary op d x y => ⟨Function.update s d (op.eval (s x) (s y)), m, [tick w]⟩
  | .load d a => ⟨Function.update s d (m (s a).val), m,
    [⟨.ordinary (some ((s a).val, none)), [m (s a).val], [], .plus⟩]⟩
  | .store a x => ⟨s, Function.update m (s a).val (s x),
    [⟨.ordinary (some ((s a).val, some (s x))), [m (s a).val], [], .plus⟩]⟩
  | .seq a c =>
    let e := effect b s m a
    let f := effect b e.bank e.mem c
    { f with trace := e.trace ++ f.trace }
  | .choose a c =>
    let e := if b then effect b s m a else effect b s m c
    { e with trace := choiceTick w b :: e.trace }
  | _ => ⟨s,m,[]⟩

/-- Every supported symbolic execution is an execution of the actual
structured ISA, with exactly the same events and final registers. -/
theorem effect_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (b : Bool) (s : Bank w) (m : Memory w) (c : Code) (hc : straight c = true) :
    let e := effect b s m c
    Runs pub macros c s m e.trace e.bank e.mem := by
  induction c generalizing s m with
  | nop | constant | copy => exact Runs.localStep _ rfl rfl
  | binary op d x y =>
    exact Runs.localStep _ rfl (by
      cases op <;> simp [straight] at hc <;> rfl)
  | load d a => exact Runs.load _ _ d a _ _
  | store a x => exact Runs.store _ _ a x _ _
  | seq a c iha ihc =>
    have hh : straight a = true ∧ straight c = true := by simpa [straight] using hc
    exact .seq (iha _ _ hh.1) (ihc _ _ hh.2)
  | choose a c iha ihc =>
    have hh : straight a = true ∧ straight c = true := by simpa [straight] using hc
    cases b with
    | false => exact .choose false (ihc _ _ hh.2)
    | true => exact .choose true (iha _ _ hh.1)
  | _ => contradiction

/-- Correctness of straight-line setup for the residue reader. -/
theorem setup_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let e := effect false s m setup
    Runs pub macros setup s m e.trace e.bank e.mem :=
  effect_runs pub macros false s m setup (by decide)

/-- Correctness of the nondeterministic single-bit store. -/
theorem guessBody_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (b : Bool) (s : Bank w) (m : Memory w) :
    let e := effect b s m guessBody
    Runs pub macros guessBody s m e.trace e.bank e.mem :=
  effect_runs pub macros b s m guessBody (by decide)

/-- Correctness of the two indirect loads, two word operations and gate store. -/
theorem gateBody_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let e := effect false s m gateBody
    Runs pub macros gateBody s m e.trace e.bank e.mem :=
  effect_runs pub macros false s m gateBody (by decide)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPinsEffects.lean
section

/-! # Store and choice effects of the pin preparation loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)
open private deterministic_atom_bits from OAI.Computability.BorderVNP.RoutingISAAddress

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Deterministic native fragments have empty choice strings. -/
theorem noChoices {c s m es t mt} (r : Runs pub macros c s m es t mt)
    (h : c.deterministic = true) : es.flatMap TeamRAM.Event.choices = [] := by
  induction r with
  | atom _ _ hs => simp [deterministic_atom_bits h hs]
  | seq _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp [a ha, b hb]
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp [tick, ih (by split <;> assumption)]
  | choose => contradiction
  | whileDone => rfl
  | whileStep _ _ _ a b => simp [tick, a h, b h]

/-- All twelve persistent register words are unchanged. -/
def SamePrefix (s t : Bank w) : Prop := ∀ i : Reg, i.val < 12 → t i = s i

/-- Straight-line suffix of the real-index branch, once the live word has been fetched. -/
def realTail : Code := .block [.binary .add 16 10 6, .store 16 14,
  .choose (.copy 15 1) (.copy 15 2)]

/-- Write the substituted value, then increment the loop cursor. -/
def stepTail : Code := .block [.binary .add 16 9 6, .store 16 15, .binary .add 6 6 1]

/-- The real branch writes the physical input word to the live-column array and makes
exactly one private guess, recording it in register 15. -/
theorem realTail_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) :
    ∃ es t, Runs pub macros realTail s m es t (Function.update m (s 10+s 6).val (s 14)) ∧
      traceCost es = 4 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ SamePrefix s t ∧
      t 15 = (if b then s 1 else s 2) := by
  let z := effect b s m realTail
  have rr := effect_runs pub macros b s m realTail (by decide)
  refine ⟨z.trace, z.bank, ?_, ?_, ?_, ?_, ?_⟩
  · cases b <;> simpa [z, realTail, Code.block, effect, BinaryOp.eval, Function.update] using rr
  · cases b <;> rfl
  · cases b <;> rfl
  · intro i hi
    have h16 : i ≠ 16 := by intro e; subst i; omega
    have h15 : i ≠ 15 := by intro e; subst i; omega
    cases b <;> simp [z, realTail, Code.block, effect, h16, h15]
  · cases b <;> simp [z, realTail, Code.block, effect, Function.update]

/-- The common suffix changes exactly the designated scratch entry and the cursor in the
persistent register prefix. The increment is the native word addition. -/
theorem stepTail_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    ∃ es t, Runs pub macros stepTail s m es t (Function.update m (s 9+s 6).val (s 15)) ∧
      traceCost es = 3 ∧ es.flatMap TeamRAM.Event.choices = [] ∧
      SamePrefix (Function.update s 6 (s 6+s 1)) t := by
  let z := effect false s m stepTail
  have rr := effect_runs pub macros false s m stepTail (by decide)
  refine ⟨z.trace, z.bank, ?_, rfl, rfl, ?_⟩
  · simpa [z, stepTail, Code.block, effect, BinaryOp.eval, Function.update] using rr
  · intro i hi
    have h16 : i ≠ 16 := by intro e; subst i; omega
    by_cases he : i = 6 <;> simp [z, stepTail, Code.block, effect, BinaryOp.eval, he, h16]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPinsStep.lean
section

/-! # Semantics of one substituted index position -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

instance (L : Layout) (x : ℕ) : Decidable (L.active x) := inferInstanceAs
  (Decidable (L.team = 0 ∧ x < L.width))

/-- Only the real prefix on team zero contributes a bit to the nondeterministic path. -/
def stepBits (L : Layout) (x : ℕ) (b : Bool) : List Bool :=
  if L.active x then [b] else []

/-- The exact scratch-memory updates, retaining the true physical live word at active positions. -/
def nextMemory (L : Layout) (x : ℕ) (m : Memory w) (b : Bool) : Memory w :=
  if L.active x then
    Function.update (Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x)))
      (L.ibase+x) (Fin.ofNat _ b.toNat)
  else Function.update m (L.ibase+x) 0

private theorem word_sum {s : Bank w} {u v : Reg} {a b : ℕ}
    (hu : readings s u = a) (hv : readings s v = b) (fit : a+b < 2^w) :
    (s u + s v).val = a+b := by
  change ((s u).val+(s v).val) % 2^w = a+b
  rw [show (s u).val = a from hu, show (s v).val = b from hv, Nat.mod_eq_of_lt fit]

private theorem Ready.agree {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (he : SamePrefix s t) : Ready L x t := h.congr fun i hi => congrArg Fin.val (he i hi)

private theorem Ready.advance {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (hx : x < L.count) (he : SamePrefix (Function.update s 6 (s 6+s 1)) t) :
    Ready L (x+1) t := by
  have fit : x+1 < 2^w := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) (h.count ▸ (s 7).isLt)
  have h6 := word_sum h.cursor h.one fit
  have hup : Ready L (x+1) (Function.update s 6 (s 6+s 1)) := by
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    constructor <;> simp (config := {decide := true}) only [readings, Function.update_apply, ite_false,
      ite_true] at * <;> assumption
  exact hup.agree he

private def condition : Code :=
  .ifEq 0 2 (.ifLt 6 8 chooseRealPin (.copy 15 2)) (.copy 15 2)

private theorem zeroBit (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (L : Layout) (x : ℕ) (h : Ready L x s) :
    ∃ es t, Runs pub macros (.copy 15 2) s m es t m ∧ traceCost es = 1 ∧
      es.flatMap TeamRAM.Event.choices = [] ∧ Ready L x t ∧ t 15 = 0 := by
  refine ⟨_,_,Runs.localStep m rfl rfl, rfl, rfl, h.agree ?_, ?_⟩
  · intro i hi
    have ne : i ≠ 15 := by intro he; subst i; omega
    simp [ne]
  · exact (Function.update_self ..).trans (Fin.ext h.zero)

private theorem chooseRealPin_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool)
    (h : Ready L x s) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hc : L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros chooseRealPin s m es t
      (Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x))) ∧
      traceCost es ≤ 10 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ Ready L x t ∧
      t 15 = Fin.ofNat _ b.toNat := by
  obtain ⟨es,t,r,ct,hr,h14⟩ := fetchLivePin_run L x pub macros m s h hl ha
  obtain ⟨fs,z,q,cs,hs,hpref,hbit⟩ := realTail_run pub macros t m b
  have read : t 14 = m (livePinAddress L.teams L.literal L.link x) := Fin.ext h14
  rw [word_sum hr.hbase hr.cursor hc, read] at q
  refine ⟨es++fs,z, r.seq q, ?_, ?_, hr.agree hpref, ?_⟩
  · have : fetchLivePin.slots = 6 := rfl
    have hcost : traceCost (es++fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..
    rw [hcost, cs]
    omega
  · simp [List.flatMap_append, noChoices r (by rfl), hs]
  · rw [hbit]
    cases b
    · exact Fin.ext hr.zero
    · apply Fin.ext
      change (t 1).val = 1 % 2^w
      exact hr.one.trans (Nat.mod_eq_of_lt (hr.one ▸ (t 1).isLt)).symm

private theorem condition_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool)
    (h : Ready L x s) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hc : L.active x → L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros condition s m es t
      (if L.active x then Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x)) else m) ∧
      traceCost es ≤ 12 ∧ es.flatMap TeamRAM.Event.choices = stepBits L x b ∧ Ready L x t ∧
      t 15 = (if L.active x then Fin.ofNat _ b.toNat else 0) := by
  have he : s 0 = s 2 ↔ L.team = 0 := (Fin.ext_iff).trans (by change readings s 0 = readings s 2 ↔ _; rw [h.team,h.zero])
  have hw : s 6 < s 8 ↔ x < L.width := by change readings s 6 < readings s 8 ↔ _; rw [h.cursor,h.width]
  by_cases ht : L.team = 0
  · by_cases hh : x < L.width
    · have hact : L.active x := ⟨ht,hh⟩
      obtain ⟨es,t,r,ct,bs,hr,hb⟩ := chooseRealPin_run L x pub macros m s b h hl ha (hc hact)
      refine ⟨tick w :: tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
      · rw [ite_eq_left (he.mpr ht), ite_eq_left hact]
        exact .ifLt (by rw [ite_eq_left (hw.mpr hh)]; exact r)
      · change 1+(1+traceCost es) ≤ 12; omega
      · simp [tick,stepBits,hact,bs]
      · simpa [hact] using hb
    · have hact : ¬ L.active x := fun a => hh a.2
      obtain ⟨es,t,r,ct,bs,hr,hb⟩ := zeroBit pub macros s m L x h
      refine ⟨tick w :: tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
      · rw [ite_eq_left (he.mpr ht), ite_eq_right hact]
        exact .ifLt (by rw [ite_eq_right (hw.not.mpr hh)]; exact r)
      · change 1+(1+traceCost es) ≤ 12; omega
      · simp [tick,stepBits,hact,bs]
      · simpa [hact] using hb
  · have hact : ¬ L.active x := fun a => ht a.1
    obtain ⟨es,t,r,ct,bs,hr,hb⟩ := zeroBit pub macros s m L x h
    refine ⟨tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
    · rw [ite_eq_right (he.not.mpr ht), ite_eq_right hact]
      exact r
    · change 1+traceCost es ≤ 12; omega
    · simp [tick,stepBits,hact,bs]
    · simpa [hact] using hb

/-- One actual evaluation-loop iteration costs at most sixteen ticks, records its guess
only on the real prefix, preserves the frame registers and makes precisely the prescribed
physical memory updates. -/
theorem preparePinStep_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool) (h : Ready L x s)
    (hx : x < L.count) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hi : L.ibase+x < 2^w)
    (hc : L.active x → L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros preparePinStep s m es t (nextMemory L x m b) ∧
      traceCost es ≤ 16 ∧ es.flatMap TeamRAM.Event.choices = stepBits L x b ∧ Ready L (x+1) t := by
  obtain ⟨es,t,r,ct,bs,hr,hv⟩ := condition_run L x pub macros m s b h hl ha hc
  obtain ⟨fs,z,q,cs,hs,pref⟩ := stepTail_run pub macros t _
  rw [word_sum hr.ibase hr.cursor hi, hv] at q
  refine ⟨es++fs,z, ?_, ?_, ?_, hr.advance hx pref⟩
  · have run := r.seq q
    by_cases act : L.active x <;> simpa only [preparePinStep, condition, stepTail, Code.block,
      nextMemory, act, ite_true, ite_false] using run
  · have hcost : traceCost (es++fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..
    rw [hcost, cs]; omega
  · simp only [List.flatMap_append, bs, hs, List.append_nil]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPinsLoop.lean
section

/-! # Native pin preparation through the full physical array

The counted loop preserves the physical live bits whenever the scratch arrays are
disjoint from the inputs. Its only choices are the index bits in increasing order
on team zero, including when the index has width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Memory after the first `k` concrete write steps. -/
def preparedMemory (L : Layout) (guess : ℕ → Bool) (m : Memory w) : ℕ → Memory w
  | 0 => m
  | k+1 => nextMemory L k (preparedMemory L guess m k) (guess k)

/-- Chronological choice list from the first `k` pin-preparation steps. -/
def preparedBits (L : Layout) (guess : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | k+1 => preparedBits L guess k ++ stepBits L k (guess k)

/-- Choices are exactly the genuine prefix on team zero. -/
theorem preparedBits_eq (L : Layout) (guess : ℕ → Bool) (k : ℕ) :
    preparedBits L guess k =
      List.ofFn (fun j : Fin (if L.team = 0 then min k L.width else 0) => guess j.val) := by
  induction k with
  | zero => simp [preparedBits]
  | succ k ih =>
    rw [preparedBits, ih]
    by_cases h : L.team = 0
    · by_cases hk : k < L.width
      · simp only [h, stepBits, Layout.active, hk, true_and, ite_true, Nat.min_eq_left hk.le,
          Nat.min_eq_left (Nat.succ_le_of_lt hk), Fin.val_cast, List.ofFn_succ',
          List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
      · simp [h, stepBits, Layout.active, hk, Nat.min_eq_right (Nat.le_of_not_gt hk),
          Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_gt hk))]
    · simp [h, stepBits, Layout.active]

/-- Bounds on each of the arithmetic addresses calculated by a pin-preparation step. -/
structure LoopFits (w : ℕ) (L : Layout) : Prop where
  /-- The processor bit width used as divisor is positive. -/
  literal : 0 < L.literal
  /-- Physical addresses of live inputs fit in a word. -/
  live : ∀ x < L.count, livePinAddress L.teams L.literal L.link x < 2^w
  /-- Every substituted position has an address in range. -/
  substitute : ∀ x < L.count, L.ibase+x < 2^w
  /-- Every active live-copy address fits in a word. -/
  copy : ∀ x < L.count, L.active x → L.hbase+x < 2^w

private theorem prepare_loop (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (guess : ℕ → Bool) (m : Memory w) (fits : LoopFits w L) (k x : ℕ)
    (he : x+k = L.count) (s : Bank w) (h : Ready L x s) :
    ∃ es t, Runs pub macros (.whileLt 6 7 preparePinStep) s (preparedMemory L guess m x) es t
        (preparedMemory L guess m L.count) ∧ traceCost es ≤ 17*k+1 ∧
      preparedBits L guess x ++ es.flatMap TeamRAM.Event.choices = preparedBits L guess L.count ∧
      Ready L L.count t := by
  induction k generalizing x s with
  | zero =>
    have hx : x = L.count := by omega
    subst x
    have hg : ¬ s 6 < s 7 := by
      change ¬ readings s 6 < readings s 7
      rw [h.cursor, h.count]
      omega
    refine ⟨_, s, Runs.whileDone hg, ?_, ?_, h⟩
    · exact le_rfl
    · simp [tick]
  | succ k ih =>
    have hx : x < L.count := by omega
    have hg : s 6 < s 7 := by
      change readings s 6 < readings s 7
      rwa [h.cursor, h.count]
    obtain ⟨es, u, r, cost, bits, hu⟩ := preparePinStep_run L x pub macros
      (preparedMemory L guess m x) s (guess x) h hx fits.literal (fits.live x hx)
      (fits.substitute x hx) (fits.copy x hx)
    obtain ⟨fs, t, r', cost', bits', ht⟩ := ih (x+1) (by omega) u hu
    refine ⟨_, t, Runs.whileStep hg r r', ?_, ?_, ht⟩
    · change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      omega
    · simp only [tick, List.flatMap_cons, List.nil_append, List.flatMap_append, bits]
      simpa only [preparedBits, List.append_assoc] using bits'

/-- Running the actual preparation program produces the full scratch state, records precisely
the active guessed word, and costs at most seventeen ticks per physical slot plus setup. -/
theorem preparePins_run (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (guess : ℕ → Bool) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (hwidth : L.width ≤ L.count) (fits : LoopFits w L) :
    ∃ es t, Runs pub macros preparePins s m es t (preparedMemory L guess m L.count) ∧
      traceCost es ≤ pinSetup.slots + 17*L.count + 1 ∧
      es.flatMap TeamRAM.Event.choices =
        List.ofFn (fun j : Fin (if L.team = 0 then L.width else 0) => guess j.val) ∧
      Ready L L.count t := by
  obtain ⟨es,u,r,ct,hr⟩ := pinSetup_run L pub macros m s frame hframe ht hs hc
  obtain ⟨fs,t,r',ct',hb,hr'⟩ := prepare_loop L pub macros guess m fits L.count 0 (by omega) u hr
  refine ⟨_, t, r.seq r', ?_, ?_, hr'⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · simp only [List.flatMap_append, noChoices r (by decide), List.nil_append]
    simpa only [preparedBits, List.nil_append, preparedBits_eq, Nat.min_eq_right hwidth, Fin.val_cast] using hb

private theorem nextMemory_other (L : Layout) (m : Memory w) (b : Bool) (x a : ℕ)
    (hi : a ≠ L.ibase+x) (hh : L.active x → a ≠ L.hbase+x) : nextMemory L x m b a = m a := by
  by_cases ha : L.active x <;> simp [nextMemory, ha, hi, hh]

/-- Any address outside the written prefix retains its initial value. -/
theorem preparedMemory_other (L : Layout) (guess : ℕ → Bool) (m : Memory w) (k a : ℕ)
    (hi : ∀ x < k, a ≠ L.ibase+x) (hh : ∀ x < k, L.active x → a ≠ L.hbase+x) :
    preparedMemory L guess m k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [preparedMemory, nextMemory_other L _ _ k a (hi k (by omega)) (hh k (by omega))]
    exact ih (fun x hx => hi x (by omega)) (fun x hx => hh x (by omega))

/-- Distinct scratch arrays and a read-only physical input range for the native loop. -/
structure Separated (L : Layout) : Prop where
  /-- Every substituted cell is disjoint from every written live copy. -/
  scratch : ∀ x < L.count, ∀ y < L.count, L.active y → L.ibase+x ≠ L.hbase+y
  /-- No substituted cell overwrites a physical live bit that will be read. -/
  inputI : ∀ x < L.count, L.active x → ∀ y < L.count,
    livePinAddress L.teams L.literal L.link x ≠ L.ibase+y
  /-- No live-copy cell overwrites a physical live bit that will be read. -/
  inputH : ∀ x < L.count, L.active x → ∀ y < L.count, L.active y →
    livePinAddress L.teams L.literal L.link x ≠ L.hbase+y

/-- Placing both scratch intervals after the processor inputs, in either disjoint order,
suffices for preservation of every live input. -/
theorem Separated.of_intervals (L : Layout) (hi : L.processors * L.stride ≤ L.ibase)
    (hh : L.processors * L.stride ≤ L.hbase)
    (disjoint : L.ibase + L.count ≤ L.hbase ∨ L.hbase + L.width ≤ L.ibase) : Separated L := by
  constructor
  · intro x hx y _ hy
    have := hy.2
    omega
  · intro x hx _ y _
    have := livePinAddress_lt L hx
    omega
  · intro x hx _ y _ _
    have := livePinAddress_lt L hx
    omega

/-- All physical slots of the substituted array are initialized, including the zero padding. -/
theorem preparedMemory_substitute (L : Layout) (guess : ℕ → Bool) (m : Memory w)
    (sep : Separated L) {k x : ℕ} (hk : k ≤ L.count) (hx : x < k) :
    preparedMemory L guess m k (L.ibase+x) =
      (if L.active x then Fin.ofNat _ (guess x).toNat else 0) := by
  classical
  induction k with
  | zero => omega
  | succ k ih =>
    rw [preparedMemory]
    by_cases he : x=k
    · subst x
      by_cases h : L.active k <;> simp [nextMemory, h]
    · rw [nextMemory_other L _ _ k _ (by omega) (sep.scratch x (by omega) k (by omega))]
      exact ih (by omega) (by omega)

/-- Every active live-copy cell contains the original physical word of that position. -/
theorem preparedMemory_liveCopy (L : Layout) (guess : ℕ → Bool) (m : Memory w)
    (sep : Separated L) {k x : ℕ} (hk : k ≤ L.count) (hx : x < k) (ha : L.active x) :
    preparedMemory L guess m k (L.hbase+x) = m (livePinAddress L.teams L.literal L.link x) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [preparedMemory]
    by_cases he : x=k
    · subst x
      simp only [nextMemory, ha, ite_true,
        Function.update_of_ne (Ne.symm (sep.scratch k (by omega) k (by omega) ha)),
        Function.update_self]
      exact preparedMemory_other L guess m k _
        (fun y hy => sep.inputI k (by omega) ha y (by omega))
        (fun y hy => sep.inputH k (by omega) ha y (by omega))
    · rw [nextMemory_other L _ _ k _ (Ne.symm (sep.scratch k (by omega) x (by omega) ha))
        (fun _ => by omega)]
      exact ih (by omega) (by omega)

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMFrame.lean
section

/-! # Register and memory effects of the fixed residue-reader loop bodies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

variable {w : ℕ}

/-- All recorded signs are positive, with exactly the given sequence of
binary choices and the given number of ticks. -/
def TraceOK (es : List (TeamRAM.Event w)) (bits : List Bool) (ticks : ℕ) : Prop :=
  es.length = ticks ∧ es.flatMap TeamRAM.Event.choices = bits ∧ ∀ e ∈ es, e.sign = .plus

/-- Combining two fragments concatenates choices and adds ticks. -/
theorem TraceOK.append {es fs : List (TeamRAM.Event w)} {bs cs : List Bool} {k l : ℕ}
    (h : TraceOK es bs k) (j : TraceOK fs cs l) : TraceOK (es ++ fs) (bs ++ cs) (k+l) := by
  rcases h with ⟨he,hb,hs⟩
  rcases j with ⟨je,jb,js⟩
  exact ⟨by simp [he,je], by simp [hb,jb], fun e h => (List.mem_append.mp h).elim (hs e) (js e)⟩

/-- An ordinary branch test contributes one tick and no guess. -/
theorem TraceOK.cons_tick {es : List (TeamRAM.Event w)} {bs : List Bool} {k : ℕ}
    (h : TraceOK es bs k) : TraceOK (tick w :: es) bs (k+1) := by
  rcases h with ⟨he,hb,hs⟩
  exact ⟨by simp [he], by simp [tick, hb], by simp [tick]; exact hs⟩

/-- Embed a natural address or counter into the current machine width. -/
def word (w n : ℕ) : Word w := Fin.ofNat _ n

@[simp] theorem word_zero (w : ℕ) : word w 0 = 0 := rfl

@[simp] theorem word_one (w : ℕ) : word w 1 = 1 := rfl

@[simp] theorem word_two (w : ℕ) : word w 2 = 2 := rfl

@[simp] theorem word_add (w i j : ℕ) : word w (i+j) = word w i + word w j := Fin.ext (Nat.add_mod ..)

theorem word_val (w n : ℕ) (h : n < 2^w) : (word w n).val = n := Nat.mod_eq_of_lt h

/-- The six externally supplied registers of the reader. -/
structure Frame where
  /-- Number of Boolean gates. -/
  gates : ℕ
  /-- Number of private binary guesses. -/
  guesses : ℕ
  /-- Address of the first three-word gate record. -/
  advice : ℕ
  /-- Address of the constant zero, at the start of the valuation bank. -/
  base : ℕ
  /-- Absolute address selected as output. -/
  output : ℕ
  /-- Number of query bits before the private guesses. -/
  query : ℕ

/-- The input frame is installed in the agreed register bank. -/
def Frame.loaded (d : Frame) (s : Bank w) : Prop :=
  s 32 = word w d.gates ∧ s 33 = word w d.guesses ∧ s 34 = word w d.advice ∧ s 35 = word w d.base ∧ s 36 = word w d.output ∧
    s 37 = word w d.query

/-- The invariant common to both loops: operand registers and scratch constants. -/
def Frame.stable (d : Frame) (s : Bank w) : Prop := d.loaded s ∧ s 38 = 1 ∧ s 39 = 0

/-- The valuation bank precedes the advice bank, and the end sentinel for the
last three-word record fits in a word. -/
def Frame.fits (d : Frame) (w : ℕ) : Prop :=
  gateBase d.base d.query d.guesses + d.gates ≤ d.advice ∧ d.advice + 3 * d.gates < 2^w

/-- The six setup instructions put the first guess address and the zero
counter into their live registers. -/
theorem setup_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.loaded s) :
    let e := effect false s m setup
    d.stable e.bank ∧ e.bank 40 = word w (d.base + 2 + d.query) ∧ e.bank 41 = 0 ∧
      e.mem = m ∧ TraceOK e.trace [] 6 := by
  rcases hs with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  simp [setup, Code.block, effect, Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
    TraceOK, tick, h₀,h₁,h₂,h₃,h₄,h₅]; rfl

/-- Guess body writes one raw bit at the current cursor and increments both
counters. Its branch takes five ticks for either bit value. -/
theorem guess_effect (d : Frame) (s : Bank w) (m : Memory w) (b : Bool) (hs : d.stable s)
    (cursor i : ℕ) (hc : s 40 = word w cursor) (hi : s 41 = word w i) (hfit : cursor < 2^w) :
    let e := effect b s m guessBody
    d.stable e.bank ∧ e.bank 40 = word w (cursor + 1) ∧ e.bank 41 = word w (i + 1) ∧
      e.mem = Function.update m cursor (wordBit w b) ∧ TraceOK e.trace [b] 5 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩, h₆, h₇⟩
  cases b <;>
    simp [guessBody, Code.block, effect, Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
      TraceOK, tick, choiceTick, wordBit, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hc,hi, word_val _ _ hfit]; rfl

/-- The three actual shared words at a gate's instruction pointer. -/
def Row.atAddress (r : Row) (m : Memory w) (ip : ℕ) : Prop :=
  m ip = word w r.left ∧ m (ip + 1) = word w r.right ∧ m (ip + 2) = wordBit w r.invert

/-- Word-level implementation of a row using its three advised operands and
the two indirectly addressed values. -/
theorem gate_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.stable s)
    (cursor i ip : ℕ) (hc : s 40 = word w cursor) (hi : s 41 = word w i) (hp : s 42 = word w ip)
    (r : Row) (hr : r.atAddress m ip) (hl : r.left < 2^w) (hright : r.right < 2^w)
    (hfit : cursor < 2^w) (hip : ip + 2 < 2^w) :
    let e := effect false s m gateBody
    d.stable e.bank ∧ e.bank 40 = word w (cursor + 1) ∧ e.bank 41 = word w (i + 1) ∧
      e.bank 42 = word w (ip + 3) ∧ e.mem = Function.update m cursor (r.value m) ∧
      TraceOK e.trace [] 13 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩, h₆, h₇⟩
  rcases hr with ⟨hr₀,hr₁,hr₂⟩
  have ip₀ : ip < 2^w := by omega
  have ip₁ : ip+1 < 2^w := by omega
  have hstep (j : ℕ) : word w j + 1 = word w (j+1) := (word_add w j 1).symm
  simp only [gateBody, Code.block, effect]
  simp [Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
    TraceOK, tick, Row.value, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hc,hi,hp,
    hstep, -word_add, word_val _ _ hfit, word_val _ _ hip, word_val _ _ ip₀, word_val _ _ ip₁,
    word_val _ _ hl, word_val _ _ hright, hr₀,hr₁,hr₂, Nat.add_assoc]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAOrdinaryCost.lean
section

/-! # Tick counts of deterministic ordinary assembly -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- A deterministic fragment has no private burst charge, so its logical
tick cost is exactly its event count. -/
theorem Runs.deterministic_cost {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.deterministic = true) :
    traceCost es = es.length := by
  induction r with
  | @atom c s m a t z bits atomic action _ =>
    suffices h : a.extra = 0 by simp [traceCost,VPVNP.RAMBuckets.cost,h]
    cases c <;> try {simp [Code.isAtom,Code.deterministic] at atomic hc}
    all_goals try {simp [Code.atom,TeamRAM.Instr.action] at action; subst a; rfl}
    case binary op d x y =>
      simp only [Code.atom] at action
      split at action
      · contradiction
      · cases action; rfl
  | seq _ _ ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    simp only [traceCost,VPVNP.RAMBuckets.cost_append,List.length_append]
    exact congrArg₂ (·+·) (ih hl) (ih' hr)
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    have h := ih (by split <;> assumption)
    change 1+traceCost _ = _+1
    omega
  | choose => contradiction
  | whileDone => rfl
  | whileStep _ _ _ ih ih' =>
    have a := ih hc
    have b := ih' hc
    simp only [traceCost,VPVNP.RAMBuckets.cost,VPVNP.RAMBuckets.cost_append,tick,
      TeamTranscript.Action.extra,List.length_cons,List.length_append] at a b ⊢
    omega

/-- An ordinary deterministic native fragment incurs no burst charge at any event. -/
theorem Runs.deterministic_extra {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.deterministic = true)
    (e : TeamRAM.Event w) (he : e ∈ es) : e.action.extra = 0 := by
  have eq := r.deterministic_cost hc
  rw [traceCost,VPVNP.RAMBuckets.cost_eq_length_add_probes] at eq
  suffices bound : e.action.extra ≤ VPVNP.RAMBuckets.probeCount (fun z => z.action.extra) es by omega
  clear r eq
  induction es with
  | nil => simp at he
  | cons a es ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact Nat.le_add_right ..
    · exact (ih he).trans (Nat.le_add_left ..)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

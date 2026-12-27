-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.TransmissionISA
import OAI.Computability.BorderVNP.DiagonalResidueRAM
import OAI.Computability.BorderVNP.TransmissionExteriorWire
import OAI.Computability.BorderVNP.TeamContractionNative
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import OAI.Computability.BorderVNP.PackedScanSpec
import OAI.Computability.BorderVNP.RoutingISACallModel

-- OAI/Computability/BorderVNP/TransmissionSiteLiteral.lean
section

/-! # The physical literal of the signed processor, including distributed RAM advice -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff
open Wires

variable {k reg w r : ℕ}

/-- Prefix consumed after the four startup fields. At the first real processor the
canonical initial frame is supplied by the literal itself. The routing metadata follows. -/
def sitePrefix (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) : List Bool :=
  TeamPublicWords.bytes (TeamSite.Layout.parameters pub H limit burst) ++
    [decide (j.val = 0), decide (j.val+1 = r)] ++
    (if j.val = 0 then start.bits else []) ++
    TeamTapeInputRoute.metadataBits n e (w+1) (primary j) (secondary j)

/-- A single public length suffices for all site prefixes, including the optional
initial frame and both possible virtual indices. -/
def prefixCapacity (r k reg w n : ℕ) : ℕ :=
  (k+8)*w + 2 + frameWidth reg w + (2*Nat.clog 2 (n+1)+1) + 2*(2*Nat.clog 2 r+1)+1

/-- The optional frame and optional secondary row each fit in their declared reservation. -/
theorem sitePrefix_length_le (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) :
    (sitePrefix pub H limit burst start j e n).length ≤ prefixCapacity r k reg w n := by
  cases h : secondary j <;> by_cases hj : j.val = 0 <;>
    simp [sitePrefix, prefixCapacity, TeamPublicWords.bytes_length, frameWidth,
      TeamTapeInputRoute.metadataBits, TeamTapeInputRoute.sizeBits, TeamTapeInputRoute.secondId,
      TeamTapeInput.digits, Evaluator.InputBank.length_fieldBits, h, hj, Frame.bits_length] <;> omega

/-- Every processor puts its independent advice bit at the same literal offset, after
all startup data. Remaining arbitrary literal bits follow this designated position. -/
def payload {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) : List Bool :=
  let pref := sitePrefix pub H limit burst start j e n
  pref ++ List.replicate (prefixCapacity r k reg w n - pref.length) false ++ [advice] ++ List.ofFn free

/-- The bit reservation and arbitrary free suffix give one common literal width. -/
theorem payload_length {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    (payload pub H limit burst start j e n advice free).length = prefixCapacity r k reg w n+1+a := by
  have h := sitePrefix_length_le pub H limit burst start j e n
  simp [payload]
  omega

/-- The fixed literal position contains the chosen advice bit even when the site
omits one or both of the optional metadata fields. -/
theorem payload_advice {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    (payload pub H limit burst start j e n advice free)[prefixCapacity r k reg w n]? = some advice := by
  let pref := sitePrefix pub H limit burst start j e n
  let cap := prefixCapacity r k reg w n
  have hl : (pref ++ List.replicate (cap-pref.length) false).length = cap := by
    have h := sitePrefix_length_le pub H limit burst start j e n
    simp [cap,pref]; omega
  change (((pref ++ List.replicate (cap-pref.length) false) ++ [advice]) ++ List.ofFn free)[cap]? = _
  rw [List.append_assoc, List.getElem?_append_right hl.le, hl, Nat.sub_self]
  rfl

/-- The exactly sized input to the four-field constructor `entryWiring`. -/
def payloadBits {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    Fin (prefixCapacity r k reg w n+1+a) → Bool :=
  fun i => (payload pub H limit burst start j e n advice free)[i.val]'(by rw [payload_length]; exact i.isLt)

/-- Reading the pinned site-specific fields as one finite bit array recovers their original order. -/
theorem ofFn_payloadBits {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    List.ofFn (payloadBits pub H limit burst start j e n advice free) =
      payload pub H limit burst start j e n advice free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, payload_length]
  · intros; simp [payloadBits]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSiteWiring.lean
section

/-! # The signed contraction for the real team processor's instruction table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA.Pins

variable {p reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]

/-- The public values and reserved literal bits of one physical installation. -/
structure SiteData (R r reg k w a : ℕ) where
  /-- Team-local public ISA operand bank. -/
  publicWords : Fin (R+1) → Fin k → Word w
  /-- Logical block tick cap H, supplied to the RAM meter independently of the sorting bucket. -/
  block : Word w
  /-- Public elapsed-tick cap. -/
  limit : Word w
  /-- Public burst-size cap. -/
  burst : Word w
  /-- The prescribed initial registers on each team's first processor. -/
  registers : Fin (R+1) → Fin reg → Word w
  /-- One distributed advice bit in the common literal position of each processor. -/
  advice : Fin (R+1) → Fin r → Bool
  /-- Remaining free literal bits, e.g. the local site descriptions. -/
  free : Fin (R+1) → Fin r → Fin a → Bool

variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- Public initial frame, including the actual entry PC and zero elapsed ticks. -/
def SiteData.start (u : Fin (R+1)) : Frame w reg :=
  initial (TeamTapeInputEmit.word w P.base.entry.val) (S.registers u)

/-- All free bits following the four compact input/record fields in one physical literal. -/
def SiteData.siteBits (n e : ℕ) (u : Fin (R+1)) (j : Fin r) :
    Fin (prefixCapacity r k reg w n+1+a) → Bool :=
  payloadBits (S.publicWords u) S.block S.limit S.burst (S.start P u)
    j e n (S.advice u j) (S.free u j)

/-- Bit budget for a physical interpreter prefix, including its actual serialized table. -/
def fitsWith (physical : UniversalMachine.Program) (reg k r w a R link n e : ℕ) : Prop :=
  entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link +
    Wires.innerWidth r reg w e (w+1) ≤ n

/-- Physical slots for an arbitrary fixed interpreter table and the stated RAM template.
The complete prefix of that very interpreter is part of the initialized memory. -/
noncomputable def wiringWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program p reg k routines)
    (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) :
    Wiring R r (cutWidth n+(setupWidth (w+1) n+(prefixCapacity r k reg w n+1+a))) d link
      (Wires.innerWidth r reg w e (w+1)) n (Wires.Edge r reg w e (w+1)) :=
  entryWiring physical (S.siteBits P n e) Wires.ownerSlots d link n (w+1) (2^e) fit

/-- The actual site table's program prefix and its three memory fields, together with
all owner handoff and sorting slots, fit in the common processor length. -/
def Fits (r w a R link n e : ℕ) : Prop :=
  entryStride (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link +
    Wires.innerWidth r reg w e (w+1) ≤ n

/-- The contraction uses the concrete fixed processor program, the actual fixed-width owner
wiring, and all finite input and record parameters pinned in the literal itself. -/
noncomputable def wiring (d link n e : ℕ) (fit : Fits P lib r w a R link n e) :
    Wiring R r (cutWidth n+(setupWidth (w+1) n+(prefixCapacity r k reg w n+1+a))) d link
      (Wires.innerWidth r reg w e (w+1)) n (Wires.Edge r reg w e (w+1)) :=
  entryWiring (TeamSite.Processor.machine P lib) (S.siteBits P n e) Wires.ownerSlots d link n
    (w+1) (2^e) fit

/-- The interior stream presented by a real signed input consists of the two existing
register handoffs, the assigned virtual sorter streams and their fixed zero padding. -/
def ownerStream {e : ℕ} (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  Wires.frameInput (Wires.edgeEquiv int).1 true j ++ Wires.frameInput (Wires.edgeEquiv int).1 false j ++
    TeamTapeInputRoute.ownerBits (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) ++
    List.replicate (Wires.innerWidth r reg w e (w+1) -
      (Wires.activeSlots j : List (Option (Wires.Edge r reg w e (w+1)))).length) false

set_option maxRecDepth 3000 in
/-- The complete physical word begins with the actual initialized RAM row and presents the
named owner frames and sorter exchange bits in the order used by the processor table. -/
theorem wordEqWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program p reg k routines)
    (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    List.ofFn (G.word pin ext int u j) = F.row j ++ ownerStream int j ++
      List.replicate (n-(entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link+
        Wires.innerWidth r reg w e (w+1))) false := by
  intro G F
  have h := G.word_processorFields u j pin ext int ibase hbase starbase
  change List.ofFn (G.word pin ext int u j) = F.row j ++
    List.ofFn (fun i => (Wires.ownerSlots j i).elim false int) ++ _ at h
  rw [Wires.ownerSlots_read] at h
  exact h

set_option maxRecDepth 3000 in
/-- The complete physical word begins with the actual initialized RAM row and presents the
named owner frames and sorter exchange bits in the order used by the processor table. -/
theorem word_eq (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    List.ofFn (G.word pin ext int u j) = F.row j ++ ownerStream int j ++
      List.replicate (n-(entryStride (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link+
        Wires.innerWidth r reg w e (w+1))) false :=
  wordEqWith (TeamSite.Processor.machine P lib) P S d link n e fit u j pin ext int ibase hbase starbase

set_option maxRecDepth 3000 in
/-- The real processor's empty-workspace entry reads the pinned public words and flags
from its residual literal, leaves the handoffs and sorter on the incident stack, and
initializes its buffer at the globally addressed start. All scratch remains as required
by the public-word and sorter decoders. -/
theorem entryReadyWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program p reg k routines)
    (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let pad := List.replicate (n-(stride+Wires.innerWidth r reg w e (w+1))) false
    let more := payload (S.publicWords u) S.block S.limit S.burst
      (S.start P u) j e n (S.advice u j) (S.free u j)
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ ticks out,
      ticks ≤ 46*n+19 + (3*(w+1)+9*Nat.clog 2 (n+1)+7*(2^e)+4) +
        (10*(w+1)+20*(2^e)+13 + TeamTapeInputEmit.budget (w+1) data.length) ∧
      TeamTapeInput.Entry.program.Runs ticks
        (Sum.elim (TeamTapeInput.initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
      TeamTapeInputEmit.Ready (by omega : 2 ≤ w+1) (2^e) (base+data.length) []
        (TeamTapeInputEmit.records (w+1) base data)
        (out ∘ TeamTapeInput.Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧
      out (.inl (.cut .incident)) = ownerStream int j ∧
      out (.inr .start) = wordBits (TeamTapeInputEmit.word (w+1) base) ∧
      out (.inl (.peek .input)) = more ++ (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad ∧
      out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
      out (.inr .bucket) = List.replicate (2^e) true := by
  intro G F data stride base pad more room cap
  have result := entryWiring_start_full physical (S.siteBits P n e)
    Wires.ownerSlots d link n (w+1) (2^e) (by omega) hH fit u j pin ext int ibase hbase starbase room cap
  obtain ⟨ticks,out,clock,run,ready,inc,addr,peek,workspace⟩ := result
  have route : List.ofFn (fun i => (Wires.ownerSlots j i).elim false int) = ownerStream int j :=
    Wires.ownerSlots_read int j
  have moreEq : List.ofFn (S.siteBits P n e u j) = more := ofFn_payloadBits ..
  rw [route] at inc
  rw [route, moreEq] at peek
  exact ⟨ticks,out,clock,run,ready,inc,addr,peek,workspace⟩

set_option maxRecDepth 3000 in
/-- The real processor's empty-workspace entry reads the pinned public words and flags
from its residual literal, leaves the handoffs and sorter on the incident stack, and
initializes its buffer at the globally addressed start. All scratch remains as required
by the public-word and sorter decoders. -/
theorem entry_ready (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let pad := List.replicate (n-(stride+Wires.innerWidth r reg w e (w+1))) false
    let more := payload (S.publicWords u) S.block S.limit S.burst
      (S.start P u) j e n (S.advice u j) (S.free u j)
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ ticks out,
      ticks ≤ 46*n+19 + (3*(w+1)+9*Nat.clog 2 (n+1)+7*(2^e)+4) +
        (10*(w+1)+20*(2^e)+13 + TeamTapeInputEmit.budget (w+1) data.length) ∧
      TeamTapeInput.Entry.program.Runs ticks
        (Sum.elim (TeamTapeInput.initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
      TeamTapeInputEmit.Ready (by omega : 2 ≤ w+1) (2^e) (base+data.length) []
        (TeamTapeInputEmit.records (w+1) base data)
        (out ∘ TeamTapeInput.Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧
      out (.inl (.cut .incident)) = ownerStream int j ∧
      out (.inr .start) = wordBits (TeamTapeInputEmit.word (w+1) base) ∧
      out (.inl (.peek .input)) = more ++ (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad ∧
      out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
      out (.inr .bucket) = List.replicate (2^e) true :=
  entryReadyWith (TeamSite.Processor.machine P lib) P S d link n e fit hw hH u j pin ext int ibase hbase starbase

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorRoles.lean
section

/-! # Role and frame parsing at the common signed processor

Two public role bits select the frame sources. A processor always gets one incoming
frame. Only the first takes it from the literal, and only a nonfinal processor cuts a
candidate outgoing frame. In all four cases the owner sorter receives the unconsumed
literal and interior tails exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g w : ℕ}

local notation "Bank" => Stacks (Layout.Port r k (m*g))

/-- Public role flags, the initial frame only at the first processor, and the residual literal. -/
def roleBytes (first last : Bool) (incoming tail : List Bool) : List Bool :=
  first :: last :: ((if first then incoming else []) ++ tail)

/-- Interior frame fields followed by the physical sorter stream. A missing endpoint
consumes no wire variables. -/
def incidentBytes (first last : Bool) (incoming outgoing tail : List Bool) : List Bool :=
  (if first then [] else incoming) ++ (if last then [] else outgoing) ++ tail

/-- Full poststate of the actual frame cutter. -/
def staged (s : Bank) (literalTail wires incoming outgoing : List Bool) : Bank :=
  Function.update (Function.update (Function.update (Function.update s metadata literalTail) incident wires)
    .incoming incoming) .outgoing outgoing

/-- Deterministic cost of reading the two flags, one incoming frame, and any outgoing frame. -/
def roleTime (last : Bool) (size : ℕ) := 2+(6*size+2)+(if last then 0 else 6*size+2)

/-- Read both role flags from the actual public stream and leave the complete frame
contents untouched until the selected cutter begins. -/
theorem roleFlags_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (first last : Bool) (tail : List Bool) (hi : s metadata = first::last::tail) :
    StackRuns (code P lib) 2 .first s (.incoming first last (takeFrame (incomingSource first)).body.entry)
      (Function.update s metadata tail) := by
  refine .cons (.pop (k := metadata) (f := fun b => b.elim .reject .last) rfl) ?_
  simp only [hi,List.head?_cons,Option.elim_some,List.tail_cons]
  refine .cons (.pop (k := metadata) (f := fun b => b.elim .reject (fun last =>
    .incoming first last (takeFrame (incomingSource first)).body.entry)) rfl) ?_
  simp only [Function.update_self,List.head?_cons,Option.elim_some,List.tail_cons,Function.update_idem]
  exact .nil ..

private theorem incoming_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (first last : Bool) (data tail : List Bool)
    (hi : s (incomingSource first).source = data ++ tail) (hw : s .frameWidth = List.replicate data.length true)
    (ht : s .tmp = []) (he : s (incomingSource first).dest = []) :
    StackRuns (code P lib) (6*data.length+2) (.incoming first last (takeFrame (incomingSource first)).body.entry)
      s (afterReceive last) (Function.update (Function.update s (incomingSource first).source tail) (incomingSource first).dest data) :=
  TeamLink.routine_id (takeFrame_runs (incomingSource first) s data tail hi hw ht he) (code P lib)
    (.incoming first last) (afterReceive last) (fun _ => rfl)

private theorem outgoing_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (data tail : List Bool) (hi : s incident = data ++ tail)
    (hw : s .frameWidth = List.replicate data.length true) (ht : s .tmp = []) (he : s .outgoing = []) :
    StackRuns (code P lib) (6*data.length+2) (.outgoing (takeFrame .next).body.entry) s (beginBlock false)
      (Function.update (Function.update s incident tail) .outgoing data) :=
  TeamLink.routine_id (takeFrame_runs .next s data tail hi hw ht he) (code P lib)
    .outgoing (beginBlock false) (fun _ => rfl)

/-- Fixed parser on arbitrary ingress and egress payloads. The endpoint checker receives
the original bits, and every unrelated port, including the record buffer, is preserved. -/
theorem roles_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (first last : Bool) (incoming outgoing literalTail wires : List Bool)
    (literal : s metadata = roleBytes first last incoming literalTail)
    (route : s incident = incidentBytes first last incoming outgoing wires)
    (width : s .frameWidth = List.replicate incoming.length true)
    (outWidth : last = false → outgoing.length = incoming.length)
    (tmp : s .tmp = []) (emptyIn : s .incoming = []) (emptyOut : s .outgoing = []) :
    StackRuns (code P lib) (roleTime last incoming.length) .first s (beginBlock last)
      (staged s literalTail wires incoming (if last then [] else outgoing)) := by
  let prefixTail := (if first then incoming else []) ++ literalTail
  let wire := (if last then [] else outgoing) ++ wires
  let s₁ := Function.update s metadata prefixTail
  let src := incomingSource first
  let tail := if first then literalTail else wire
  let s₂ := Function.update (Function.update s₁ src.source tail) src.dest incoming
  have flags := roleFlags_run P lib s first last prefixTail literal
  have take := incoming_run P lib s₁ first last incoming tail (by
    cases first <;> simp_all [s₁,incomingSource,FrameSource.source,tail,prefixTail,wire,incidentBytes,List.append_assoc])
    (by simpa [s₁] using width) (by simpa [s₁] using tmp)
    (by cases first <;> simpa [s₁,incomingSource,FrameSource.dest] using emptyIn)
  have head : StackRuns (code P lib) (2+(6*incoming.length+2)) .first s (afterReceive last) s₂ :=
    flags.trans take
  have hm : s₂ metadata = literalTail := by cases first <;> simp [s₂,s₁,prefixTail,src,incomingSource,tail,FrameSource.source,FrameSource.dest]
  have hw : s₂ incident = wire := by
    cases first <;> simp_all [s₂,s₁,src,incomingSource,tail,wire,FrameSource.source,FrameSource.dest,incidentBytes]
  have hin : s₂ .incoming = incoming := by cases first <;> simp [s₂,src,incomingSource,FrameSource.dest]
  have hout : s₂ .outgoing = [] := by cases first <;> simp [s₂,s₁,src,incomingSource,FrameSource.source,FrameSource.dest,emptyOut]
  have hs {j : Layout.Port r k (m*g)} (hneMeta : j ≠ metadata) (hneWire : j ≠ incident) (hneIn : j ≠ .incoming) :
      s₂ j = s j := by cases first <;> simp [s₂,s₁,src,incomingSource,FrameSource.source,FrameSource.dest,hneMeta,hneWire,hneIn]
  cases last with
  | true =>
    have he : s₂ = staged s literalTail wires incoming [] := by
      funext j
      by_cases h₁ : j = metadata
      · simpa [h₁,staged] using hm
      by_cases h₂ : j = incident
      · simpa [h₂,staged,wire] using hw
      by_cases h₃ : j = .incoming
      · simpa [h₃,staged] using hin
      by_cases h₄ : j = .outgoing
      · simpa [h₄,staged] using hout
      simpa [staged,h₁,h₂,h₃,h₄] using hs h₁ h₂ h₃
    simpa [roleTime,afterReceive,he] using head
  | false =>
    have second := outgoing_run P lib s₂ outgoing wires (by simpa [wire] using hw)
      (by rw [hs (j := .frameWidth) (by simp) (by simp) (by simp),outWidth rfl]; exact width)
      ((hs (j := .tmp) (by simp) (by simp) (by simp)).trans tmp) hout
    have he : Function.update (Function.update s₂ incident wires) .outgoing outgoing =
        staged s literalTail wires incoming outgoing := by
      funext j
      by_cases h₁ : j = metadata
      · simpa [h₁,staged] using hm
      by_cases h₂ : j = incident
      · simp [h₂,staged]
      by_cases h₃ : j = .incoming
      · simpa [h₃,staged] using hin
      by_cases h₄ : j = .outgoing
      · simp [h₄,staged]
      simpa [staged,h₁,h₂,h₃,h₄] using hs h₁ h₂ h₃
    simpa [roleTime,outWidth rfl,he] using head.trans second

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSiteRoles.lean
section

/-! # Real owner roles in the pinned processor literal and its wired interior stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff TeamSite.Processor

variable {r k reg w e a : ℕ}

/-- Physical endpoint flags from the processor ordinal. -/
def first (j : Fin r) : Bool := decide (j.val = 0)

/-- The right boundary of the real processor range. -/
def last (j : Fin r) : Bool := decide (j.val+1 = r)

/-- The first owner takes its incoming frame from its public literal. Other owners receive
the raw, unrestricted handoff from the preceding processor. -/
def ingress (start : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  if j.val=0 then start.bits else Wires.frameInput (Wires.edgeEquiv int).1 true j

/-- Actual proposed outgoing frame, empty at the last processor. -/
def egress (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  Wires.frameInput (Wires.edgeEquiv int).1 false j

/-- Remaining interior fields after both physical register messages have been consumed. -/
def sortTail (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  TeamTapeInputRoute.ownerBits (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) ++
    List.replicate (Wires.innerWidth r reg w e (w+1) -
      (Wires.activeSlots j : List (Option (Wires.Edge r reg w e (w+1)))).length) false

/-- Each incoming frame has the true register bank width, regardless of the handoff bits. -/
theorem ingress_size (start : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) :
    (ingress start int j).length = TeamSite.Layout.frameSize reg w := by
  by_cases h : j.val = 0
  · simp [ingress,h,Frame.bits_length,TeamSite.Layout.frameSize]
  · simp [ingress,h,Wires.frameInput,Wires.frameIndex,show 0 < j.val by omega,
      TeamSite.Layout.frameSize,Wires.frameWidth]

/-- Every processor with a successor receives a full candidate outgoing frame. -/
theorem egress_size (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (hl : last j = false) :
    (egress int j).length = TeamSite.Layout.frameSize reg w := by
  have h : j.val+1 < r := by
    have := j.isLt
    simp [last] at hl
    omega
  simp [egress,Wires.frameInput,Wires.frameIndex,h,TeamSite.Layout.frameSize,Wires.frameWidth]

/-- The final owner has no outgoing frame. -/
theorem egress_at_last (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (hl : last j = true) :
    egress int j = [] := by
  have h : j.val+1 = r := of_decide_eq_true hl
  simp [egress,Wires.frameInput,Wires.frameIndex,h]

/-- The handoff decoder's role-dependent stream is exactly the wired contraction stream. -/
theorem ownerStream_roles (start : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) :
    ownerStream int j = incidentBytes (first j) (last j) (ingress start int j) (egress int j)
      (sortTail int j) := by
  by_cases hf : j.val = 0 <;> by_cases hl : j.val+1 = r <;>
    simp [ownerStream,incidentBytes,first,last,ingress,egress,sortTail,hf,hl,Wires.frameInput,
      Wires.frameIndex,List.append_assoc]
  all_goals rintro rfl; rfl

/-- The unconsumed literal after reading both endpoint flags and the optional first frame.
Its head carries the real metadata required by the owner sorter. -/
def metadataTail (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) : List Bool :=
  TeamTapeInputRoute.metadataBits n e (w+1) (Wires.primary j) (Wires.secondary j) ++
    List.replicate (prefixCapacity r k reg w n-(sitePrefix pub H limit burst start j e n).length) false ++
      [advice] ++ List.ofFn free

/-- The public loader and role decoder consume their actual contiguous bytes. -/
theorem payload_roles (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool)
    (int : Wires.Edge r reg w e (w+1) → Bool) (tail : List Bool) :
    payload pub H limit burst start j e n advice free ++ tail =
      TeamPublicWords.bytes (TeamSite.Layout.parameters pub H limit burst) ++
        roleBytes (first j) (last j) (ingress start int j)
          (metadataTail pub H limit burst start j e n advice free ++ tail) := by
  by_cases h : j.val = 0 <;> simp [payload,sitePrefix,roleBytes,first,last,ingress,metadataTail,h,List.append_assoc]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionReadout.lean
section

/-! # Signed contraction of the actual compiled team processor

The universal coefficients on the actual slot layout expand as a sum over the
true shared links and independent accepted finite replay scripts of the complete
processor table. Zero-weight native RAM executions may be discarded exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape UniversalMachine Diagonal
open scoped BigOperators Classical

variable {R r t d link inner n p regs pub a m g : ℕ} {Edge Q Γ : Type}

/-- Genuine accepting replay choices at all processors of a team on one common physical
assignment, for the compiled initialization, endpoint, record closure and sorting table. -/
abbrev SiteWitness (G : Wiring R r t d link inner n Edge) (P : TeamOpcode.Program p regs pub a)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (team : Fin (R+1)) :=
  Σ int : Edge → Bool, (j : Fin r) → ↥(physicalLeaves G TeamSite.Layout.input
    (TeamSite.Processor.code P lib) TeamSite.Processor.negative TeamSite.Processor.start 36 pin ext int team j)

/-- Product of the actual signed terminal values at every processor, after all physical
checks pass. -/
def siteWeight {G : Wiring R r t d link inner n Edge} {P : TeamOpcode.Program p regs pub a}
    {lib : Fin a → TeamSite.Macro Q Γ m g} {pin ext team} (z : SiteWitness G P lib pin ext team) : ℤ :=
  ∏ j, TeamTape.haltWeight true (z.2 j).val.2

/-- An accepting physical leaf always has sign one or minus one, even when the RAM model
also permits a valid branch with absorbed zero weight. -/
theorem siteWeight_ne_zero {G : Wiring R r t d link inner n Edge} {P : TeamOpcode.Program p regs pub a}
    {lib : Fin a → TeamSite.Macro Q Γ m g} {pin ext team} (z : SiteWitness G P lib pin ext team) : siteWeight z ≠ 0 := by
  unfold siteWeight
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  cases (z.2 j).val.2 <;> decide

/-- One length threshold gives the actual signed finite-witness sum simultaneously on
every team, for the complete site processor's fixed literal program. -/
theorem eventually_processor_witnesses [Fintype Q] (P : TeamOpcode.Program p regs pub a)
    (lib : Fin a → TeamSite.Macro Q Γ m g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamSite.Processor.machine P lib) →
      ∀ pin ext team, G.value pin ext team = ∑ z : SiteWitness G P lib pin ext team, siteWeight z := by
  filter_upwards [eventually_replay_value TeamSite.Layout.input 36 (by decide) (by decide)
    (TeamSite.Processor.code P lib) TeamSite.Processor.negative TeamSite.Processor.start] with n he
  intro R r t d link inner Edge _ G h pin ext team
  exact (he R r t d link inner Edge G h pin ext team).trans (Fintype.sum_sigma' _).symm

/-- The full paper contraction over actual raw wire bits splits into true external
transmissions and one signed product of finite machine leaves per team. -/
theorem eventually_processor_contraction [Fintype Q] (P : TeamOpcode.Program p regs pub a)
    (lib : Fin a → TeamSite.Macro Q Γ m g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamSite.Processor.machine P lib) →
      ∀ pin, signedContraction G.slot pin =
        ∑ ext, ∏ team, ∑ z : SiteWitness G P lib pin ext team, siteWeight z := by
  filter_upwards [eventually_processor_witnesses P lib] with n he
  intro R r t d link inner Edge _ G h pin
  rw [G.contraction_eq]
  exact Finset.sum_congr rfl fun ext _ => Finset.prod_congr rfl fun team _ => he R r t d link inner Edge G h pin ext team

/-- Genuine native accepting paths of nonzero weight, retaining exact branch scripts,
all executed instructions and true old words. -/
abbrev NonzeroPath {w : ℕ} {S : Type*} (M : MachineInput w S) (ticks burst privateClock : ℕ) :=
  {p : NativePath M ticks burst privateClock // pathWeight p.val ≠ 0}

/-- Removing the genuine zero-weight paths gives exactly the same native integer signed
count. This is the source-side indexing used when matching actual accepting U* leaves. -/
theorem nativeValue_nonzero {w : ℕ} {S : Type*} (M : MachineInput w S) (ticks burst privateClock : ℕ) :
    letI := Fintype.ofFinite (NativePath M ticks burst privateClock)
    nativeValue M ticks burst privateClock = ∑ p : NonzeroPath M ticks burst privateClock, pathWeight p.val.val := by
  let := Fintype.ofFinite (NativePath M ticks burst privateClock)
  unfold nativeValue
  have he := Fintype.sum_subtype_add_sum_subtype (fun p : NativePath M ticks burst privateClock => pathWeight p.val ≠ 0)
    (fun p => pathWeight p.val)
  rw [← he]
  exact add_eq_left.mpr (Finset.sum_eq_zero fun p _ => not_ne_iff.mp p.property)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorSort.lean
section

/-! # Signed terminal validation of the actual emitted record buffer

Closing a processor's physical buffer and running the sorter preserves the incoming
path sign precisely when all of that owner's comparison and boundary checks succeed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape RAMSerialization Layout TeamTapeSorting
open scoped Classical

variable {Q Γ : Type} {p r k a m g d e w n : ℕ}

/-- Stream positions needed by the physical sorter, apart from the shared record buffer. -/
structure RouteReady (n : ℕ) (f : Fields d e w) (v : Word d) (other : Option (Word d))
    (s : Stacks (Layout.Port r k (m*g))) : Prop where
  literal : ∃ tail, s metadata = TeamTapeInputRoute.metadataBits n e w v other ++ tail
  wires : ∃ rest, s incident = TeamTapeInputRoute.ownerBits f v other ++ rest
  width : (s (.route (.inr TeamTapeInputRoute.widthSource))).length = w
  bucket : (s (.route (.inr TeamTapeInputRoute.bucket))).length = 2^e
  suffix : s (.route (.inr .suffixSize)) = []
  bits : s (entry (.inl .bits)) = []
  high : s (entry (.inl .high)) = []
  tmp : s (entry (.inl .scratch)) = []
  count : s (.route (.inr (.work .count))) = []
  scratch : s (.route (.inr (.work .tmp))) = []
  post : ∀ b i, s (.route (.inr (.post b i))) = []
  guard : ∀ i, s (.route (.inl i)) = []

/-- The router's fixed input fields are separate from all word-record destinations. -/
theorem RouteReady.installBuffer {f : Fields d e w} {v other}
    {s : Stacks (Layout.Port r k (m*g))} (ready : RouteReady n f v other s) (b : Stacks RecordBuffer.Port) :
    RouteReady n f v other (installStacks buffer s b) := by
  have eq {j : Layout.Port r k (m*g)} (h : ∀ i, buffer i ≠ j) :=
    installStacks_outside s b h
  rcases ready.literal with ⟨t,ht⟩; rcases ready.wires with ⟨z,hz⟩
  constructor
  · exact ⟨t,(eq (by simp)).trans ht⟩
  · exact ⟨z,(eq (by simp)).trans hz⟩
  · rw [eq (by simp)]; exact ready.width
  · rw [eq (by simp)]; exact ready.bucket
  · exact (eq (by simp)).trans ready.suffix
  · exact (eq (by simp)).trans ready.bits
  · exact (eq (by simp)).trans ready.high
  · exact (eq (by simp)).trans ready.tmp
  · exact (eq (by simp)).trans ready.count
  · exact (eq (by simp)).trans ready.scratch
  · exact fun j i => (eq (by simp)).trans (ready.post j i)
  · exact fun i => (eq (by simp)).trans (ready.guard i)

private theorem constant_paths {K S : Type} [DecidableEq K] (C : StackCode K S) (sg : Option Bool)
    (t : ℕ) (q : S) (s : Stacks K) :
    TeamStack.paths (withWeight sg C) (fun _ => sg.getD false) t q s = (TeamPrivateCall.sign sg).value * (stackPaths C t q s : ℤ) := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths,stackPaths]
  | succ t ih =>
    rw [TeamStack.paths,stackPaths]
    rw [show withWeight sg C q = (match C q with | .halt b => .halt (b && sg.isSome) | op => op) from rfl]
    cases C q with
    | halt b => rcases sg with _ | (_ | _) <;> cases b <;> rfl
    | choose l r => simp [ih,mul_add]
    | _ => exact ih ..

/-- With a closed canonical block, the actual two-lane terminal count is the sign times
the owner validity indicator. This checks arbitrary physical wire assignments. -/
theorem sort_value (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (closed : s (buffer .output) = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    TeamStack.paths (code P lib) negative fuel (.sort sg (some TeamTapeInputRoute.Verify.processor.body.entry)) s =
      if TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other then (TeamPrivateCall.sign sg).value else 0 := by
  let raw := s ∘ Layout.Port.route ∘ Sum.inr
  have eq : s ∘ Layout.Port.route = TeamTapeInputRoute.Verify.initial raw := by
    funext i; cases i with | inl i => exact ready.guard i | inr i => rfl
  rcases ready.literal with ⟨tail, hi⟩; rcases ready.wires with ⟨rest, hs⟩
  have sorter := (TeamTapeInputRoute.Verify.processor_spec n hw₂ cap f v other rows empty raw tail rest hd hw hc hL
    hi hs ready.width ready.bucket ready.suffix ready.bits ready.high ready.tmp ready.count
    ready.scratch ready.post closed fuel budget).1 (fun _ _ => 0)
  have lift := TeamGuard.paths_lift (src := withWeight sg TeamTapeInputRoute.Verify.processor.body.standalone) (target := code P lib)
    (neg := fun _ => sg.getD false) (neg' := negative) Layout.Port.route (fun _ _ h => Layout.Port.route.inj h)
    (.sort sg) s (fun _ => rfl) (fun _ => rfl) fuel (some TeamTapeInputRoute.Verify.processor.body.entry) (TeamTapeInputRoute.Verify.initial raw)
  rw [installStacks_eq (fun _ _ h => Layout.Port.route.inj h) s (TeamTapeInputRoute.Verify.initial raw) (congrFun eq)] at lift
  rw [lift,constant_paths,Routine.stackPaths_close]
  simp only [Bool.toNat_false,ite_self]
  refine (congrArg (fun z : ℕ => (TeamPrivateCall.sign sg).value*(z : ℤ)) sorter).trans ?_
  split <;> simp_all

/-- All of the shared records, with canonical padding, are sent to that same physical
terminal checker. The time spent closing is explicit. -/
theorem closeSort_value (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (records : RecordBuffer.Holds hw₂ (2^e) (rows v) (s ∘ buffer))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let t := (4*2^e-(rows v).length)*(25*w+12)+1+(2*(4*2^e*5*w)+1)
    TeamStack.paths (code P lib) negative (fuel+t) (.close sg RecordBuffer.close.body.entry) s =
      if TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other then (TeamPrivateCall.sign sg).value else 0 := by
  intro t
  let out := Function.update (Function.update (Function.update (s ∘ buffer) .remaining []) .reverseBuffer [])
    .output (Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))))
  have hclose := SortReplay.close_emittedBlock records
  have inj : Function.Injective (buffer (r := r) (k := k) (d := m*g)) := by intro i j he; simpa using he
  have hr := TeamLink.routine hclose (code P lib) buffer inj (.close sg)
    (.sort sg (some TeamTapeInputRoute.Verify.processor.body.entry)) s (fun _ => rfl)
  rw [installStacks_eq inj s (s ∘ buffer) (fun _ => rfl)] at hr
  rw [TeamGuard.runs_paths hr negative fuel]
  apply sort_value P lib sg n hw₂ cap f v other rows empty (installStacks buffer s out)
    (ready.installBuffer _) hd hw hc hL _ fuel budget
  rw [installStacks_at inj]
  rw [show out .output = Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))) from Function.update_self ..]
  exact SortReplay.emittedBlock_bytes ..

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorSortReplay.lean
section

/-! # Deterministic terminal witnesses of the physical signed team sorter

The record routing and sorting routines read their branches from stacks. Their unique
terminal execution leaves an arbitrary suffix of private choice bits untouched. The
unmasked sorter verdict records whether the physical assignment is consistent even when
the incoming signed weight is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape RAMSerialization Layout TeamTapeSorting
attribute [local instance] TeamTapeSorting.portDecidableEq

private def quiet {K Q : Type} : StackOp K Q → Bool
  | .choose .. => false
  | _ => true

private theorem terminal_quiet (q : SitePost.terminal.State) : quiet (SitePost.terminal.body.code q) = true := by
  rcases q with (q | q)
  · rcases q with (q | ⟨_,q⟩)
    · cases q <;> rfl
    · cases q with
      | field m j ok phase => cases phase <;> rfl
      | _ => rfl
  · cases q <;> rfl

variable {K L Q : Type} [DecidableEq K] [DecidableEq L]

/-- An internal halting row reached by a deterministic execution. The routine's ordinary
return port is excluded so the verdict survives installation into a larger routine. -/
private def Ends (r : FiniteRoutine K) (s : Stacks K) := ∃ t q out b,
  StackRuns r.body.standalone t (some r.body.entry) s (some q) out ∧ r.body.code q = .halt b

private theorem terminal_of_stops (r : FiniteRoutine K) (det : ∀ q, quiet (r.body.code q) = true)
    (n : ℕ) (q : Option r.State) (s : Stacks K) (stop : r.body.AllStopsFrom (fun _ _ => False) n q s) :
    ∃ t u out b, StackRuns r.body.standalone t q s (some u) out ∧ r.body.code u = .halt b := by
  induction n generalizing q s with
  | zero => cases q <;> exact stop.elim
  | succ n ih =>
    cases q with
    | none => exact stop.elim
    | some q =>
      rw [Routine.AllStopsFrom] at stop
      have go {q' s'} (step : StackStep r.body.standalone (some q) s q' s')
          (h : r.body.AllStopsFrom (fun _ _ => False) n q' s') :
          ∃ t u out b, StackRuns r.body.standalone t (some q) s (some u) out ∧ r.body.code u = .halt b := by
        obtain ⟨t,u,out,b,run,halt⟩ := ih q' s' h
        exact ⟨t+1,u,out,b,StackRuns.cons step run,halt⟩
      cases he : r.body.code q with
      | push k b u => exact go (.push he) (by simpa only [he] using stop)
      | pop k f => exact go (.pop he) (by simpa only [he] using stop)
      | goto u => exact go (.goto he) (by simpa only [he] using stop)
      | choose l h => have hh := det q; simp [he,quiet] at hh
      | halt b => exact ⟨0,q,s,b,.nil ..,he⟩

private theorem installed {src : Routine K Q} {R : Type} {target : Routine K R}
    (labels : Q → R) (next : Option R) (rows : ∀ u, target.code (labels u) = src.install labels next u)
    {q u s out t} (run : StackRuns src.standalone t (some q) s (some u) out) :
    StackRuns target.standalone t (some (labels q)) s (some (labels u)) out := by
  let lab (x : Option Q) := x.elim next (some ∘ labels)
  have h := run.lift id Function.injective_id lab s (target := target.standalone) (by
    rintro (_ | i) h
    · contradiction
    · exact rows i)
  have eq (v : Stacks K) : installStacks id s v = v := funext fun i => installStacks_at Function.injective_id ..
  simpa only [lab,Option.elim_some,Function.comp_apply,eq] using h

private theorem followed {a b : FiniteRoutine K} {s mid : Stacks K} {n : ℕ}
    (first : a.Runs n s mid) (last : Ends b mid) : Ends (a.followedBy b) s := by
  obtain ⟨t,q,out,ok,run,halt⟩ := last
  let target := (a.followedBy b).body
  have l := first.link target Sum.inl (some (.inr b.body.entry)) (fun _ => rfl)
  have r := installed Sum.inr none (target := target) (fun _ => rfl) run
  exact ⟨_,.inr q,out,ok,l.trans r,by change (b.body.code q).rename _ _ = _; rw [halt]; rfl⟩

private theorem on_ports {r : FiniteRoutine K} (ports : K → L) (inj : Function.Injective ports)
    (s : Stacks L) (h : Ends r (s ∘ ports)) : Ends (r.onPorts ports) s := by
  obtain ⟨t,q,out,b,run,halt⟩ := h
  have lift := run.lift ports inj id s (target := (r.onPorts ports).body.standalone) (by
    intro i _; cases i <;> rfl)
  rw [installStacks_eq inj s (s ∘ ports) (fun _ => rfl)] at lift
  exact ⟨t,q,_,b,lift,by change (r.body.code q).rename _ _ = _; rw [halt]; rfl⟩

variable {d e w : ℕ}

private theorem site_ends (hw : 2 ≤ w) (cap : 2^d*2^e < 2^w) (a : Fields d e w)
    (v : Word d) (x : ℕ → Option (WordRecord w)) : Ends TeamTapeSorting.program (siteInput hw a v x) := by
  let prev := incoming a v
  let sent := outgoing a v
  let raw := rawBlock hw e v x
  let tail := (List.ofFn (RAMLayout.incidentBits (embedFields a) v)).drop (16*w)
  let flags := [Sorter.verifyOK sent sent,Sorter.verifyOK prev prev]
  obtain ⟨out,guardRun,hbank⟩ := guard_runs v prev sent (raw,[]) tail
  change guard.Runs _ (siteInput hw a v x) out at guardRun
  change out ∘ Sum.inr = SitePost.prestate v prev sent (raw,flags) tail at hbank
  apply followed guardRun
  apply on_ports Sum.inr Sum.inr_injective
  rw [hbank]
  have can : SortReplay.CanonicalBlock hw raw := fun i => (SortReplay.canonical_iff hw _).mpr ⟨_,rfl⟩
  obtain ⟨t,_,y,run,_,_,_⟩ := SitePost.prepareSort_messages hw cap (embedFields a) v prev sent (raw,flags) can
  apply followed run
  exact terminal_of_stops SitePost.terminal terminal_quiet _ _ _ (SitePost.terminal_total v prev sent y _ 0)

private def firstLane (r : FiniteRoutine K) : FiniteRoutine K := .ofRoutine
  { entry := r.body.entry
    code := fun q => match r.body.code q with
      | .halt true => .goto none
      | op => op }

private theorem both_ends (r : FiniteRoutine K) (s : Stacks (Bool × K))
    (low : Ends r (s ∘ Prod.mk false)) (high : Ends r (s ∘ Prod.mk true)) : Ends (Lanes.both r) s := by
  let a := (firstLane r).onPorts (Prod.mk false)
  let b := r.onPorts (Prod.mk true)
  have eq : Lanes.both r = a.followedBy b := by
    unfold Lanes.both a b
    congr 3
    change Routine.mk _ _ = Routine.mk _ _
    congr 1
    funext q
    cases he : r.body.code q <;> first | rfl | (rename_i ok; cases ok <;> rfl)
  rw [eq]
  have inj (i : Bool) : Function.Injective (Prod.mk i : K → Bool × K) := fun _ _ h => (Prod.mk.inj h).2
  obtain ⟨t,q,out,ok,run,halt⟩ := low
  let z := installStacks (Prod.mk false) s out
  have h := run.lift (Prod.mk false) (inj false) id s (target := a.body.standalone) (by
    rintro (_|u) h
    · contradiction
    · change (((match r.body.code u with | .halt true => StackOp.goto none | op => op)).rename _ id) = _
      change (r.body.code u).returns = false at h
      cases op : r.body.code u <;> simp_all only [Routine.standalone,Routine.close,StackOp.returns,Bool.true_eq_false] <;> rfl)
  rw [installStacks_eq (inj false) s (s ∘ Prod.mk false) (fun _ => rfl)] at h
  change StackRuns a.body.standalone t (some a.body.entry) s (some q) z at h
  cases ok with
  | false =>
    have last : a.body.code q = .halt false := by change ((match r.body.code q with | .halt true => StackOp.goto none | op => op).rename _ id) = _; rw [halt]; rfl
    exact ⟨_,.inl q,z,false,installed Sum.inl (some (.inr b.body.entry)) (target := (a.followedBy b).body)
      (fun _ => rfl) h, by change (a.body.code q).rename _ _ = _; rw [last]; rfl⟩
  | true =>
    have last : a.body.standalone (some q) = .goto none := by change ((match r.body.code q with | .halt true => StackOp.goto none | op => op).rename _ id) = _; rw [halt]; rfl
    apply followed (h.trans (.cons (.goto last) (.nil ..)))
    apply on_ports (Prod.mk true) (inj true)
    have same : z ∘ Prod.mk true = s ∘ Prod.mk true := funext fun i => installStacks_outside s out (by simp)
    rwa [same]

private theorem pop_low {U V : Type} [Fintype U] [Fintype V] (port : K) (low : FiniteRoutine K) (high : Routine K U)
    (missing : Routine K V) (s : Stacks K) (tail : List Bool) (h : s port = false :: tail)
    (st : Ends low (Function.update s port tail)) : Ends (.ofRoutine (Routine.popCase port missing low.body high)) s := by
  let outer := Routine.popCase port missing low.body high
  obtain ⟨t,q,out,ok,run,halt⟩ := st
  let lab : low.State → Unit ⊕ (V ⊕ (low.State ⊕ U)) := Sum.inr ∘ Sum.inr ∘ Sum.inl
  have follow := installed lab none (target := outer) (fun _ => rfl) run
  have step : StackStep outer.standalone (some outer.entry) s (some (lab low.body.entry)) (Function.update s port tail) := by
    simpa only [lab,Function.comp_apply,h,List.head?_cons,List.tail_cons] using StackStep.pop (code := outer.standalone) (s := s)
      (q := some outer.entry) (show outer.standalone (some outer.entry) = .pop port _ from rfl)
  exact ⟨_,lab q,out,ok,.cons step follow,by change (low.body.code q).rename _ _ = _; rw [halt]; rfl⟩

private theorem pop_high {U V : Type} [Fintype U] [Fintype V] (port : K) (low : Routine K U) (high : FiniteRoutine K)
    (missing : Routine K V) (s : Stacks K) (tail : List Bool) (h : s port = true :: tail)
    (st : Ends high (Function.update s port tail)) : Ends (.ofRoutine (Routine.popCase port missing low high.body)) s := by
  let outer := Routine.popCase port missing low high.body
  obtain ⟨t,q,out,ok,run,halt⟩ := st
  let lab : high.State → Unit ⊕ (V ⊕ (U ⊕ high.State)) := Sum.inr ∘ Sum.inr ∘ Sum.inr
  have follow := installed lab none (target := outer) (fun _ => rfl) run
  have step : StackStep outer.standalone (some outer.entry) s (some (lab high.body.entry)) (Function.update s port tail) := by
    simpa only [lab,Function.comp_apply,h,List.head?_cons,List.tail_cons] using StackStep.pop (code := outer.standalone) (s := s)
      (q := some outer.entry) (show outer.standalone (some outer.entry) = .pop port _ from rfl)
  exact ⟨_,lab q,out,ok,.cons step follow,by change (high.body.code q).rename _ _ = _; rw [halt]; rfl⟩

private theorem owner_ends (hw : 2 ≤ w) (cap : 2^d*2^e < 2^w) (a : Fields d e w)
    (v : Word d) (x : ℕ → Option (WordRecord w)) (other : Option (Word d))
    (s : Stacks TeamTapeInputRoute.Verify.Port) (tail : List Bool)
    (flag : s (.inr TeamTapeInputRoute.secondFlag) = other.isSome :: tail)
    (real : s ∘ TeamTapeInputRoute.Verify.lanePort false = siteInput hw a v x)
    (virt : ∀ u, other = some u → s ∘ TeamTapeInputRoute.Verify.lanePort true = siteInput hw a u x) :
    Ends TeamTapeInputRoute.Verify.terminal s := by
  let port : TeamTapeInputRoute.Verify.Port := .inr TeamTapeInputRoute.secondFlag
  let pair (i : Bool × TeamTapeSorting.Port) := TeamTapeInputRoute.Verify.lanePort i.1 i.2
  let low := TeamTapeSorting.program.onPorts (TeamTapeInputRoute.Verify.lanePort false)
  let high := (Lanes.both TeamTapeSorting.program).onPorts pair
  let after := Function.update s port tail
  have eq (b : Bool) : after ∘ TeamTapeInputRoute.Verify.lanePort b = s ∘ TeamTapeInputRoute.Verify.lanePort b := by
    funext i; cases i <;> simp [after,port,TeamTapeInputRoute.Verify.lanePort]
  have hi : Function.Injective pair := by
    rintro ⟨b,i|i⟩ ⟨j,k|k⟩ he <;> simp_all [pair,TeamTapeInputRoute.Verify.lanePort]
  cases other with
  | none =>
    apply pop_low port low high.body (Routine.halt false) s tail flag
    apply on_ports _ (fun i j h => (Prod.mk.inj (hi (a₁ := (false,i)) (a₂ := (false,j)) h)).2)
    change Ends _ (after ∘ _)
    rw [eq,real]; exact site_ends hw cap a v x
  | some u =>
    apply pop_high port low.body high (Routine.halt false) s tail flag
    apply on_ports pair hi
    apply both_ends
    · change Ends _ (after ∘ TeamTapeInputRoute.Verify.lanePort false)
      rw [eq,real]; exact site_ends hw cap a v x
    · change Ends _ (after ∘ TeamTapeInputRoute.Verify.lanePort true)
      rw [eq,virt u rfl]; exact site_ends hw cap a u x

private theorem before_clock {C : StackCode K Q} {n q s u out t}
    (run : StackRuns C n q s u out) (stop : StopsWithin C t q s) : n < t := by
  by_contra hn
  have h := (run.stopsWithin_iff 0).mp (stop.mono (by omega))
  exact h

private theorem raw_sort_replay (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w)
    (v : Word d) (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (raw : Stacks TeamTapeInputRoute.Port)
    (tail rest : List Bool) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n) (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (hi : raw TeamTapeInputRoute.metadata = TeamTapeInputRoute.metadataBits n e w v other ++ tail)
    (hs : raw TeamTapeInputRoute.source = TeamTapeInputRoute.ownerBits f v other ++ rest)
    (width : (raw TeamTapeInputRoute.widthSource).length = w) (bucket : (raw TeamTapeInputRoute.bucket).length = 2^e)
    (suffix : raw .suffixSize = []) (bits : raw (.entry (.inl .bits)) = []) (hh : raw (.entry (.inl .high)) = [])
    (tmp : raw (.entry (.inl .scratch)) = []) (count : raw (.work .count) = []) (scratch : raw (.work .tmp) = [])
    (post : ∀ b i, raw (.post b i) = [])
    (closed : raw TeamTapeInputRoute.closedBlock = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let r := TeamTapeInputRoute.Verify.processor
    let ok := TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other
    ∃ t < fuel, ∃ q out b, StackRuns r.body.standalone t (some r.body.entry) (TeamTapeInputRoute.Verify.initial raw)
      (some q) out ∧ r.body.code q = .halt b ∧ (b = true ↔ ok) := by
  intro r ok
  obtain ⟨_,_,out,run,_,_,hflag,hfirst,hsecond,_,_⟩ := TeamTapeInputRoute.loader_spec n hw₂ f v other raw tail rest (rows v)
    hd hw hc hL hi hs width bucket suffix bits hh tmp count scratch post closed
  have load := run.lift Sum.inr Sum.inr_injective id (TeamTapeInputRoute.Verify.initial raw)
    (target := (TeamTapeInputRoute.loader.onPorts Sum.inr).body.standalone) (by intro q _; cases q <;> rfl)
  have eq (x : Stacks TeamTapeInputRoute.Port) : installStacks Sum.inr (TeamTapeInputRoute.Verify.initial raw) x =
      TeamTapeInputRoute.Verify.initial x := by
    apply installStacks_frame (target := TeamTapeInputRoute.Verify.initial x) (small := x) Sum.inr_injective (fun _ => rfl)
    rintro (i|i) h; exacts [rfl,(h i rfl).elim]
  rw [eq,eq] at load
  have bank_eq (lane : Bool) (u : Word d) (h : out ∘ TeamTapeInputRoute.Port.post lane = SitePost.prestate u (incoming f u) (outgoing f u)
      (SortReplay.emittedBlock hw₂ e (rows u),[]) (TeamTapeInputRoute.comparisonBits f u)) :
      TeamTapeInputRoute.Verify.initial out ∘ TeamTapeInputRoute.Verify.lanePort lane = siteInput hw₂ f u (rowInput e rows) := by
    rw [siteInput,rawBlock_eq_emitted]; funext i; cases i with | inl => rfl | inr => exact congrFun h _
  have endRun : Ends r (TeamTapeInputRoute.Verify.initial raw) := followed load (owner_ends hw₂ cap f v (rowInput e rows) other
    _ _ hflag (bank_eq _ _ hfirst) (fun u hu => bank_eq _ _ (by simpa only [empty u hu] using hsecond u hu)))
  obtain ⟨t,q,out,b,path,halt⟩ := endRun
  have spec := TeamTapeInputRoute.Verify.processor_spec n hw₂ cap f v other rows empty raw tail rest hd hw hc hL hi hs
    width bucket suffix bits hh tmp count scratch post closed fuel budget
  have bound : t < fuel := before_clock path ((Routine.stopsWithin_close_iff ..).2 (spec.2 _))
  refine ⟨t,bound,q,out,b,path,halt,?_⟩
  let rem := fuel - (t+1)
  have he : rem+1+t = fuel := by dsimp [rem]; omega
  have countEq := path.paths (rem+1)
  rw [he,stackPaths,show r.body.standalone (some q) = .halt b from halt,Routine.stackPaths_close] at countEq
  have verdict := (spec.1 (fun n _ => if n = 0 then 0 else false.toNat)).symm.trans countEq
  change (@ite ℕ ok (Classical.propDecidable _) 1 0) = b.toNat at verdict
  by_cases h : ok <;> cases b <;> simp [h] at verdict ⊢

variable {Γ : Type} {p r k a m g n : ℕ}

/-- The actual two-lane sorter reaches an internal terminal without reading any choices.
Its unmasked halt records owner validity. Its physical halt also accounts for zero weight. -/
theorem sort_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (closed : s (buffer .output) = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let checker := TeamTapeInputRoute.Verify.processor.body
    ∃ t < fuel, ∃ q out b, (∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (.sort sg (some checker.entry),suffix) s (.sort sg (some q),suffix) out) ∧
      checker.code q = .halt b ∧ (b = true ↔ TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other) ∧
      code P lib (.sort sg (some q)) = .halt (b && sg.isSome) := by
  intro checker
  let raw := s ∘ Layout.Port.route ∘ Sum.inr
  have eq : s ∘ Layout.Port.route = TeamTapeInputRoute.Verify.initial raw := by
    funext i; cases i with | inl i => exact ready.guard i | inr i => rfl
  rcases ready.literal with ⟨tail,hi⟩; rcases ready.wires with ⟨rest,hs⟩
  obtain ⟨t,ht,q,out,b,run,halt,hb⟩ := raw_sort_replay n hw₂ cap f v other rows empty raw tail rest hd hw hc hL
    hi hs ready.width ready.bucket ready.suffix ready.bits ready.high ready.tmp ready.count ready.scratch ready.post closed fuel budget
  have inj : Function.Injective (Layout.Port.route (r := r) (k := k) (d := m*g)) := fun _ _ h => Layout.Port.route.inj h
  have h := run.lift Layout.Port.route inj (.sort sg) s (target := code P lib) (by
    intro u hu
    change (withWeight sg checker.standalone u).rename _ _ = (checker.standalone u).rename _ _
    change (checker.standalone u).returns = false at hu
    unfold withWeight; cases op : checker.standalone u <;> first | rfl | (simp [op] at hu))
  rw [installStacks_eq inj s (TeamTapeInputRoute.Verify.initial raw) (congrFun eq)] at h
  refine ⟨t,ht,q,_,b,TeamPrivateFragment.replay_segment h,halt,hb,?_⟩
  change (withWeight sg checker.standalone (some q)).rename _ _ = _
  unfold withWeight; rw [show checker.standalone (some q) = .halt b from halt]; rfl

/-- Closing the record buffer and checking its one or two virtual blocks preserves every
unused choice bit, including when a valid signed path has weight zero. -/
theorem closeSort_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n) (records : RecordBuffer.Holds hw₂ (2^e) (rows v) (s ∘ buffer))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let closeTime := (4*2^e-(rows v).length)*(25*w+12)+1+(2*(4*2^e*5*w)+1)
    let checker := TeamTapeInputRoute.Verify.processor.body
    ∃ t < fuel+closeTime, ∃ q out b, (∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (.close sg RecordBuffer.close.body.entry,suffix) s (.sort sg (some q),suffix) out) ∧
      checker.code q = .halt b ∧ (b = true ↔ TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other) ∧
      code P lib (.sort sg (some q)) = .halt (b && sg.isSome) := by
  intro closeTime checker
  let out := Function.update (Function.update (Function.update (s ∘ buffer) .remaining []) .reverseBuffer [])
    .output (Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))))
  have hclose := SortReplay.close_emittedBlock records
  have inj : Function.Injective (buffer (r := r) (k := k) (d := m*g)) := by intro i j he; simpa using he
  have hr := TeamLink.routine hclose (code P lib) buffer inj (.close sg)
    (.sort sg (some checker.entry)) s (fun _ => rfl)
  rw [installStacks_eq inj s (s ∘ buffer) (fun _ => rfl)] at hr
  have closed : installStacks buffer s out (buffer .output) =
      List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))) := by
    rw [installStacks_at inj,show out .output = Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))) from Function.update_self ..]
    exact SortReplay.emittedBlock_bytes ..
  obtain ⟨t,ht,q,u,b,run,halt,valid,physical⟩ := sort_replay P lib sg n hw₂ cap f v other rows empty _
    (ready.installBuffer _) hd hw hc hL closed fuel budget
  exact ⟨closeTime+t,by omega,q,u,b,fun bs => (TeamPrivateFragment.replay_segment hr bs).trans (run bs),halt,valid,physical⟩

/-- A terminal replay from the same sorter input uses the same time, terminal state and bank,
and returns the entire choice suffix. The accepted bit includes the incoming path's weight. -/
theorem sort_terminal_unique {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
    {entry u : Label P Q m g} {sg : Option Bool} {q : TeamTapeInputRoute.Verify.processor.State}
    {s out other : Stacks (Layout.Port r k (m*g))} {t t' : ℕ} {b ok : Bool} {bits rest : List Bool}
    (canonical : ∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (entry,suffix) s (.sort sg (some q),suffix) out)
    (row : code P lib (.sort sg (some q)) = .halt (b && sg.isSome))
    (run : StackRuns (TeamPrivateFragment.replay (code P lib)) t' (entry,bits) s (u,rest) other)
    (halt : code P lib u = .halt ok) :
    t' = t ∧ u = .sort sg (some q) ∧ rest = bits ∧ other = out ∧ ok = (b && sg.isSome) := by
  have h₁ : TeamPrivateFragment.replay (code P lib) (u,rest) = .halt ok := by simp [TeamPrivateFragment.replay,halt]
  have h₂ : TeamPrivateFragment.replay (code P lib) (.sort sg (some q),bits) = .halt (b && sg.isSome) := by
    simp [TeamPrivateFragment.replay,row]
  obtain ⟨time,control,bank⟩ := TeamContraction.Replay.terminal_unique run (canonical bits) h₁ h₂
  obtain ⟨rfl,suffix⟩ := Prod.mk.inj control
  exact ⟨time,rfl,suffix,bank,StackOp.halt.inj (halt.symm.trans row)⟩

/-- The sorter's accepting-leaf dictionary contains exactly the empty choice word with
its incoming sign on success. A valid zero-weight path retains its unmasked terminal
witness in `closeSort_replay`. -/
theorem sort_mem_leaves_iff {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
    {entry : Label P Q m g} {sg : Option Bool} {q : TeamTapeInputRoute.Verify.processor.State}
    {s out : Stacks (Layout.Port r k (m*g))} {t fuel : ℕ} {b : Bool} (time : t < fuel)
    (canonical : ∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (entry,suffix) s (.sort sg (some q),suffix) out)
    (row : code P lib (.sort sg (some q)) = .halt (b && sg.isSome)) (bits : List Bool) (z : Bool) :
    (bits,z) ∈ TeamContraction.Replay.leaves (code P lib) negative fuel entry s ↔ bits = [] ∧ b = true ∧ sg = some z := by
  rw [TeamContraction.Replay.mem_leaves_iff]
  constructor
  · rintro ⟨t',_,u,other,run,halt,sign⟩
    obtain ⟨_,rfl,suffix,_,accept⟩ := sort_terminal_unique canonical row run halt
    have ⟨valid,live⟩ := Bool.and_eq_true_iff.mp accept.symm
    exact ⟨suffix.symm,valid,by cases sg with | none => contradiction | some v => exact congrArg some sign⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨t,time,_,_,canonical [],row,rfl⟩

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTrustedClock.lean
section

/-! # Measuring the private call deadline on the real processor input

This fixed program measures its own complete input once, prior to decoding the site.
A separate unary bank retains one mark for every allowed native private-tape transition.
The ordinary signed processor clock still bounds the whole computation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TrustedClock

open VPVNP RAMTape UniversalMachine StackCompiler Filter
open private prepared startup_runs from OAI.Computability.BorderVNP.FiniteProductReplay

variable {K Q : Type} [DecidableEq K]

/-- Canonical bank after measuring the raw, prefix-bearing physical input. -/
def installed (input : K) (raw : Word) : Stacks (TeamClocked.Port K) :=
  Function.update (Function.update (labeledInput (.user input) raw) (.tally .length)
    (List.replicate raw.length true)) (.tally .fuel) (List.replicate (raw.length^25) true)

/-- The original raw input, every ordinary site stack, and both private counters at entry. -/
theorem installed_fields (input : K) (raw : Word) :
    (installed input raw) ∘ TeamClocked.Port.user = labeledInput input raw ∧
      installed input raw (.tally .length) = List.replicate raw.length true ∧
      installed input raw (.tally .fuel) = List.replicate (raw.length^25) true ∧
      ∀ p, installed input raw (.reader p) = [] := by
  constructor
  · funext p
    simp [installed,labeledInput]
  · simp [installed,labeledInput]

/-- Measure the actual raw input and then execute the fixed site table. The latter
may access the separate trusted template at each genuine private call boundary. -/
def code (input : K) (body : StackCode (TeamClocked.Port K) Q) (start : Q) :
    StackCode (TeamClocked.Port K) ((TeamClocked.startup input 25).State ⊕ Q)
  | .inl q => ((TeamClocked.startup input 25).body.code q).rename id (Option.elim · (.inr start) Sum.inl)
  | .inr q => (body q).rename id Sum.inr

/-- The measuring prefix makes no signed or nondeterministic choices. -/
def negative (input : K) (neg : Q → Bool) : (TeamClocked.startup input 25).State ⊕ Q → Bool :=
  Sum.elim (fun _ => false) neg

/-- Exact physical startup from an otherwise empty stack bank, reaching the entry of
the actual site body with the preserved input and its length-dependent unary template. -/
theorem prepare (input : K) (body : StackCode (TeamClocked.Port K) Q) (start : Q) (raw : Word) :
    StackRuns (code input body start) (TeamClocked.prepSteps 25 raw.length)
      (.inl (TeamClocked.startup input 25).body.entry) (labeledInput (.user input) raw)
      (.inr start) (installed input raw) := by
  let label (z : Option (TeamClocked.startup input 25).State) :
      (TeamClocked.startup input 25).State ⊕ Q := z.elim (.inr start) Sum.inl
  have row (q) (hc : ((TeamClocked.startup input 25).body.standalone q).returns = false) :
      code input body start (label q) = ((TeamClocked.startup input 25).body.standalone q).rename id label := by
    cases q with
    | none => contradiction
    | some q => rfl
  let base := labeledInput (TeamClocked.Port.user input) raw
  have eqs (s : Stacks (TeamClocked.Port K)) : installStacks id base s = s := by
    funext i; exact installStacks_at Function.injective_id base s i
  simpa only [eqs,label,Option.elim_some,Option.elim_none,installed,prepared] using
    (startup_runs input 25 raw).lift id Function.injective_id label base row

/-- The measuring prefix and its deterministic native startup consume exactly their
charged steps. After that prefix, all signed paths are paths of the selected site body. -/
theorem paths_after (input : K) (body : StackCode (TeamClocked.Port K) Q) (neg : Q → Bool)
    (start : Q) (raw : Word) (fuel : ℕ) :
    TeamStack.paths (code input body start) (negative input neg) (fuel+TeamClocked.prepSteps 25 raw.length)
      (.inl (TeamClocked.startup input 25).body.entry) (labeledInput (.user input) raw) =
      TeamStack.paths body neg fuel start (installed input raw) := by
  let bank := installed input raw
  have h := TeamGuard.paths_lift (target := code input body start) (src := body) (neg := neg)
    (neg' := negative input neg) id Function.injective_id Sum.inr bank (fun _ => rfl)
    (fun _ => rfl) fuel start bank
  have eq : installStacks id bank bank = bank := by funext p; exact installStacks_at Function.injective_id bank bank p
  rw [eq] at h
  exact (TeamGuard.runs_paths (prepare input body start raw) (negative input neg) fuel).trans h

/-- The trusted preparation leaves at least `n^35` steps to the ordinary site body
inside its independently measured `n^36` processor clock. -/
theorem eventually_prep_room :
    ∀ᶠ n : ℕ in atTop, n^35 + TeamClocked.prepSteps 25 n ≤ n^36 := by
  let c := (26*25+113)*2^26
  filter_upwards [eventually_ge_atTop (c+8)] with n hn
  have one : 1 ≤ n := by omega
  have hp := SiteFuel.work_le n 0 0 25 (by decide) (Nat.zero_le _) (Nat.zero_le _)
  have hmul : (n+1)^26 ≤ (2*n)^26 := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at hmul
  have work : (SiteFuel.program 25).work (SiteFuel.initial n 0 0) ≤ c*n^26 :=
    hp.trans ((Nat.mul_le_mul_left _ hmul).trans_eq (Nat.mul_assoc ..).symm)
  have n35 : n^26 ≤ n^35 := Nat.pow_le_pow_right one (by decide)
  have lin : n ≤ n^35 := Nat.le_self_pow (by decide) _
  have pos : 1 ≤ n^35 := Nat.one_le_pow _ _ one
  change n^35+(5*n+2+(SiteFuel.program 25).work (SiteFuel.initial n 0 0)) ≤ n^36
  rw [show n^36 = n*n^35 by ring]
  calc
    _ ≤ (c+8)*n^35 := by
      have hwork := work.trans (Nat.mul_le_mul_left c n35)
      rw [Nat.add_mul]; omega
    _ ≤ n*n^35 := Nat.mul_le_mul_right _ hn

variable [Fintype K] [Fintype Q]

/-- A single physical universal program with an independent clock for all site work.
Neither the program code nor its private transition allowance is supplied as advice. -/
noncomputable def machine (input : K) (body : StackCode (TeamClocked.Port K) Q) (neg : Q → Bool) (start : Q) : Program :=
  TeamClocked.machine (.user input) 36 (code input body start) (negative input neg)
    (.inl (TeamClocked.startup input 25).body.entry)

/-- The actual signed coefficient of every sufficiently long word carrying this code
is precisely the body running on the physical input and its true private clock bank. -/
theorem eventually_value (input : K) (body : StackCode (TeamClocked.Port K) Q) (neg : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix (machine input body neg start) ++ payload
      raw.length = n → signedCount raw.get =
        TeamStack.paths body neg (n^36-TeamClocked.prepSteps 25 n) start (installed input raw) := by
  filter_upwards [TeamClocked.eventually_prefix_value (.user input) 36 (by decide) (by decide)
    (code input body start) (negative input neg) (.inl (TeamClocked.startup input 25).body.entry),
    eventually_prep_room] with n eval room
  intro payload raw hn
  have run := eval payload hn
  have endRun := paths_after input body neg start raw (n^36-TeamClocked.prepSteps 25 n)
  rw [hn, Nat.sub_add_cancel (by omega)] at endRun
  exact run.trans endRun

end TeamSite.TrustedClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteClockPhases.lean
section

/-! # Processor initialization before any private call

The endpoint startup is entered only from the physical prelude. Once a site starts
its RAM loop, its deterministic steps and its signed choices cannot re-enter the
startup. Thus replacing the private-call rows preserves the existing physical
initialization proof, even for a prelude whose exact internal labels were hidden.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TrustedClock

open VPVNP RAMTape BurstRAM

variable {K J Q S : Type}

/-- Predicate on all successor labels of one instruction, for both values of every
choice and all possible symbols read by a pop. -/
def successors (good : Q → Prop) : StackOp K Q → Prop
  | .push _ _ q | .goto q => good q
  | .pop _ f => ∀ b, good (f b)
  | .choose l r => good l ∧ good r
  | .halt _ => True

private theorem successor_rename (ports : K → J) (labels : Q → S) (good : S → Prop)
    (op : StackOp K Q) : successors good (op.rename ports labels) ↔ successors (good ∘ labels) op := by
  cases op <;> rfl

private theorem all_successors (ports : K → J) (labels : Q → S) {good : S → Prop} (h : ∀ q, good (labels q))
    (op : StackOp K Q) : successors good (op.rename ports labels) := by
  rw [successor_rename]
  cases op <;> simp only [successors,Function.comp_apply] <;> aesop

private theorem step_next [DecidableEq K] {C : StackCode K Q} {q s q' t} (step : StackStep C q s q' t)
    {good : Q → Prop} (h : successors good (C q)) : good q' := by
  cases step with
  | push eq => simpa only [eq,successors] using h
  | goto eq => simpa only [eq,successors] using h
  | pop eq =>
    rw [eq] at h
    exact h _

variable {p r k a m g : ℕ} {Γ : Type} (P : TeamOpcode.Program p r k a)
variable (lib : Fin a → Macro Q Γ m g)

/-- Once initialization finishes the processor can visit the loop, final frame,
sorter and terminal states. None of these can enter the frame startup again. -/
def afterStartup : Processor.Label P Q m g → Prop
  | .block (.startup _ _) => False
  | .block _ | .close _ _ | .sort _ _ | .reject => True
  | _ => False

private theorem finish_late (sign : Option Bool) (ok : Bool) :
    afterStartup P (.block (Endpoint.finishLabel sign ok) : Processor.Label P Q m g) := by
  cases ok <;> trivial

private theorem phase_step (q : Processor.Label P Q m g) (late : afterStartup P q) :
    successors (afterStartup P) (Processor.code P lib q) := by
  cases q with
  | block x =>
    cases x with
    | startup => contradiction
    | done => trivial
    | invalid => trivial
    | loop last x =>
      rw [Processor.code,successor_rename] <;> try (intro sg eq; cases eq)
      cases x <;> simp only [Endpoint.code] <;> first | trivial | exact all_successors _ _ (fun _ => by trivial) _
    | finish sign x =>
      rw [Processor.code,successor_rename] <;> try (intro sg eq; cases eq)
      cases x <;> simp only [Endpoint.code] <;> first | apply finish_late | exact all_successors _ _ (fun _ => by trivial) _
  | close sign x =>
    change successors _ ((_ : StackOp _ _).rename _ _)
    apply all_successors
    rintro (_|_) <;> trivial
  | sort sign x =>
    apply all_successors
    intro; trivial
  | reject => trivial
  | _ => contradiction

/-- The original processor never returns from an already started RAM loop to the
initial endpoint state. -/
theorem afterStartup_runs {t q s q' s'} (run : StackRuns (Processor.code P lib) t q s q' s')
    (late : afterStartup P q) : afterStartup P q' := by
  induction run with
  | nil => exact late
  | cons step tail ih => exact ih (step_next step (phase_step P lib _ late))

private theorem step_lift_row {K J Q R : Type} [DecidableEq K] [DecidableEq J] {src : StackCode K Q}
    {target : StackCode J R} {q s q' s'} (step : StackStep src q s q' s') (ports : K → J)
    (inj : Function.Injective ports) (label : Q → R) (outer : Stacks J)
    (row : target (label q) = (src q).rename ports label) :
    StackStep target (label q) (installStacks ports outer s) (label q') (installStacks ports outer s') := by
  cases step with
  | push eq =>
    rw [eq,StackOp.rename] at row
    simpa only [installStacks_at inj,installStacks_update inj] using
      (StackStep.push (s := installStacks ports outer s) row)
  | pop eq =>
    rw [eq,StackOp.rename] at row
    simpa only [Function.comp_apply,installStacks_at inj,installStacks_update inj] using
      (StackStep.pop (s := installStacks ports outer s) row)
  | goto eq => exact .goto (row.trans (by simp [eq]))

/-- Transport any actual physical prelude into a processor that changes only the
private-call phase, while retaining the trusted template and all other extra stacks. -/
theorem lift_prelude {R : Type} {J : Type} [DecidableEq J] (target : StackCode J R)
    (ports : Layout.Port r k (m*g) → J) (inj : Function.Injective ports) (label : Processor.Label P Q m g → R)
    (outer : Stacks J) (rows : ∀ q, ¬ afterStartup P q → target (label q) = ((Processor.code P lib) q).rename ports label)
    {t q s q' s'} (run : StackRuns (Processor.code P lib) t q s q' s') (early : ¬ afterStartup P q') :
    StackRuns target t (label q) (installStacks ports outer s) (label q') (installStacks ports outer s') := by
  induction run with
  | nil => exact .nil ..
  | cons step tail ih =>
    have e : ¬ afterStartup P _ := fun h => early (afterStartup_runs P lib (.cons step tail) h)
    exact .cons (step_lift_row step ports inj label outer (rows _ e)) (ih early)

end TeamSite.TrustedClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACallInversion.lean
section

/-! # Inverting private call instructions and directory tests -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A successful structured sequence has a split into its exact component histories. -/
theorem seq_split {a b : Code} {s m es t mt}
    (h : Runs pub macros (.seq a b) s m es t mt) :
    ∃ gs u mu hs, es = gs ++ hs ∧ Runs pub macros a s m gs u mu ∧ Runs pub macros b u mu hs t mt := by
  cases h with
  | atom ha _ _ => cases ha
  | seq first second => exact ⟨_,_,_,_,rfl,first,second⟩

/-- The equality test consumes exactly one tick and runs its actual branch. -/
theorem eq_split {x y : Reg} {a b : Code} {s m es t mt}
    (h : Runs pub macros (.ifEq x y a b) s m es t mt) :
    ∃ gs, es = tick w :: gs ∧ Runs pub macros (if s x = s y then a else b) s m gs t mt := by
  cases h with
  | atom ha _ _ => cases ha
  | ifEq hr => exact ⟨_,rfl,hr⟩

/-- Running the private-call opcode neither writes memory nor alters its bank.
It records exactly one accepting path of the addressed private computation. -/
theorem private_iff {j : Macro} {a l : Reg} {s m es t mt} :
    Runs pub macros (.call j a l) s m es t mt ↔
      let act : TeamTranscript.Action (Word w) := .burst (s a).val (s l).val
      (s a).val + (s l).val ≤ 2^w ∧ t = s ∧ mt = m ∧ ∃ o : Outcome,
        macros j (TeamRAM.previous m act) o.1 = some o.2 ∧
        es = [⟨act, TeamRAM.previous m act, o.1, o.2⟩] := by
  dsimp only
  constructor
  · intro run
    cases run with
    | @atom _ _ _ act t sign bits _ ha hs =>
      simp only [Code.atom, TeamRAM.Instr.action] at ha
      split at ha
      next fits =>
        cases Option.some.inj ha
        simp only [TeamRAM.Instr.advance, Code.atom, TeamRAM.previous, List.length_ofFn,
          ite_true, Option.map_eq_some_iff] at hs
        obtain ⟨o,ho,h⟩ := hs
        cases h
        exact ⟨fits,rfl,rfl,⟨bits,_⟩,ho,rfl⟩
      next => contradiction
  · rintro ⟨fits,rfl,rfl,⟨bits,sign⟩,ho,rfl⟩
    apply Runs.atom rfl
    · simp [Code.atom, TeamRAM.Instr.action, fits]
    · simp [Code.atom, TeamRAM.Instr.advance, TeamRAM.previous] at ho ⊢
      exact ho

/-- For a true guard a returned loop trace splits into one body and its tail. -/
theorem while_next {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : s x < s y) :
    ∃ gs u mu hs, es = tick w :: (gs ++ hs) ∧ Runs pub macros body s m gs u mu ∧
      Runs pub macros (.whileLt x y body) u mu hs t mt := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => contradiction
  | whileStep _ first tail => exact ⟨_,_,_,_,rfl,first,tail⟩

/-- A false guard ends the loop immediately with a single unsigned tick. -/
theorem while_last {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : ¬ s x < s y) :
    es = [tick w] ∧ t = s ∧ mt = m := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => exact ⟨rfl,rfl,rfl⟩
  | whileStep => contradiction

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

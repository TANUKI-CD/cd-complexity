-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.TransmissionSenderCount
import OAI.Computability.BorderVNP.ShortenPublicEndpointDense
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.TransmissionStartupArena
import OAI.Computability.BorderVNP.CubeLabelNetworkRun
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
import OAI.Computability.BorderVNP.ShortenDenseFitted
import OAI.Computability.BorderVNP.ShortenPublicEndpoint
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
import OAI.Computability.BorderVNP.CellPrivateProcedure
import OAI.Computability.BorderVNP.DiagonalPayloadBound

-- OAI/Computability/BorderVNP/TeamSiteTimedContraction.lean
section

/-! # The sewn physical signed contraction on trusted-clock RAM teams

The source timer is reset on every burst using the measured length of the whole
processor word. Consequently arbitrary malformed bursts are covered by the same
row dictionary as the intended generated packets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM UniversalMachine Filter TeamTapeHandoff TeamSiteEvents
open TeamContraction TeamContraction.ProcessorSlots TeamSiteConsistency TeamSiteTraversal
open scoped BigOperators Classical
variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "physical" => machine P lib mark
local notation "body" => code P lib mark
local notation "input" => Layout.input (r:=reg) (k:=k) (d:=(m+1)*g)

/-- The physically accepted and unmasked checked timed rows coincide with the exact
native events, links and signs. The statement also counts valid zero-return paths. -/
theorem eventually_installed_rows (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (fun j => (lib j).timedEval (mark j) (n^25))
            ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          ∀ links j f, Reads (Wires.edgeEquiv links).1 M.first j f → ∀ (bits : List Bool) (sg : Option Bool),
            let raw := List.ofFn (G.word pin ext links u j)
            let observed := ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
              Writes (Wires.edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j f es ∧
              bits = chunkBits es ∧ chunkSign (some false) es = sg
            ((∃ t < n^36-TeamClocked.prepSteps 25 n, ∃ q bank, StackRuns (TeamPrivateFragment.replay body) t
                (.site Processor.start,bits) (TrustedClock.installed input raw) (q,[]) bank ∧ Row.Checked q sg) ↔ observed) ∧
              (∀ z, sg = some z → ((bits,z) ∈ installedLeaves P lib mark n raw ↔ observed)) :=
  eventually_installed_rows_of_models P lib mark (fun X => Row.models X distinct)

/-- Fixing the external links and summing the true internal bits of a team gives
the original bounded RAM computation on its actual initialized memory image. -/
theorem eventually_installed_value (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1))
            ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          G.value pin ext u = nativeValue M.machine M.limit.val M.cap.val M.privateClock :=
  eventually_installed_value_of_models P lib mark distinct (fun X => Row.models X distinct)

/-- At the true universal clock the complete physical contraction is the exterior
sum of products of original RAM values. The common threshold is chosen before
all word geometries, public tables, free pin values and exterior inputs. -/
theorem eventually_installed_contraction (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (pin : Fin d → Bool) (ibase hbase starbase : Fin (R+1) → ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := fun (ext : Exterior R r link → Bool) (u : Fin (R+1)) =>
          G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
        ∀ own : ∀ ext u j, ((F ext u).row j).length ≤ 3*S.block.val,
          Diagonal.signedContraction G.slot pin = ∑ ext, ∏ u,
            let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩
              (n^25) (F ext u).row (own ext u)
            nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_installed_value P lib mark distinct] with n value
  intro R r w a d link e S fit hr geo hw hd hL hH pin ibase hbase starbase G F own
  rw [G.contraction_eq]
  apply Finset.sum_congr rfl
  intro ext _
  exact Finset.prod_congr rfl fun u _ =>
    value R r w a d link e S fit hr geo hw hd hL hH u pin ext (ibase u) (hbase u) (starbase u) (own ext u)

/-- The explicit sewn-tape specialization at the paper's paired row of positive
length. The true per-processor literal determines its global source address and
the private macro clock is measured from that entire word. -/
theorem eventually_sewn_contraction (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ t : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link (t+1) e) (hr : 0 < r)
      (geo : Geometry r (t+1) pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ t+1 → 2+e+Nat.clog 2 r ≤ t+1 →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ t+1 → S.block.val ≤ t+1 →
      ∀ (pin : Fin d → Bool) (ibase hbase starbase : Fin (R+1) → ℕ),
        let G := Diagonal.CellEntries.SewnTape.wiring (R:=R) (r:=r) (regs:=reg) (w:=w) (ec:=e)
          (width:=w+1) (k:=t) (link:=link) physical fit
          (fun u j => entryTail (w+1) (t+1)
            (j.val*entryStride physical (w+1) (t+1) (prefixCapacity r k reg w (t+1)+1+a) R link)
            (2^e) (S.siteBits P (t+1) e u j)) d
        let F := fun (ext : Exterior R r link → Bool) (u : Fin (R+1)) =>
          G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
        ∀ own : ∀ ext u j, ((F ext u).row j).length ≤ 3*S.block.val,
          Diagonal.signedContraction G.slot pin = ∑ ext, ∏ u,
            let M := geo.setup hr P (S.publicWords u) (macros lib ((t+1)^25+1)) ⟨P.base.entry,S.registers u⟩
              ((t+1)^25) (F ext u).row (own ext u)
            nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_installed_contraction P lib mark distinct)] with t ht
  exact ht

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeTimedModes.lean
section

/-! # The two physical broadcast modes in the timed signed diagonal contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales Filter Diagonal.Layout
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- True native value of the installed startup and evaluator, on the original
header determined by the processor input and the external wire assignment. -/
noncomputable def packetNative (G : Wiring R r t d link inner n Edge) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ticks burst clock : ℕ) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  let a := args u
  let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
  nativeValue (processorMachine (withStartup eval) (pub u) mac (reg u) F) ticks burst clock

/-- Only the positive branch tag contributes to the evaluator term. Its signed
integer counts the same native program with the same original charged cutoff. -/
noncomputable def positiveMaskedNativeValue (G : Wiring R r t d link inner n Edge) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ticks burst clock : ℕ) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  if modeTag (w:=w) G args pin ext u=0 then 0 else packetNative G eval mac pub reg args pin ticks burst clock ext u

/-- On each true physical packet, every nonzero signed native value forces the common
broadcast guard. The proof covers both tags and uses no assumption about success. -/
theorem packetNative_guarded (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1))
    (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    a.Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) →
    packetUnitBudget a.advice.count w f L ≤ S.limit.val →
    packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u ≠ 0 →
      f.Agrees (readings (modeMemory (w:=w) G args pin ext u)) := by
  intro P G a f L ready time nonzero
  let p := pack u
  by_cases zero : modeTag (w:=w) G args pin ext u = 0
  · obtain ⟨stride,count,cap,identity⟩ := ready.pinRoom
    have unit := jointPacket_unit_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
      (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25)
      ready.operands ready.physical ready.gather ready.extended ready.literalOffset ready.packet ready.reference zero
      stride count cap ready.apart (fun _ => identity) time
    apply mode_agrees_of_unit G args pin ext p.reference ready.physical
    by_contra failed
    exact nonzero (unit.trans (ite_eq_right failed))
  · have small : jointBudget a.advice.count w+f.readTicks+2 ≤ S.limit.val := by
      unfold packetUnitBudget at time
      omega
    have checked := jointPacket_eval_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
      (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25)
      ready.operands ready.physical ready.gather ready.extended ready.literalOffset ready.packet ready.reference zero small
    by_contra failed
    exact nonzero (checked.1 failed)

/-- A nonzero positive masked coefficient actually ran the selected evaluator
after the common packet copy. Its remaining tick allowance subtracts the physical
prefix already consumed, and the copied header and reference are available in RAM. -/
theorem positiveMasked_residual (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    let scalar := positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u
    a.Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) →
    packetUnitBudget a.advice.count w f L ≤ S.limit.val → scalar ≠ 0 →
    modeTag (w:=w) G args pin ext u ≠ 0 ∧ f.Agrees (readings (modeMemory (w:=w) G args pin ext u)) ∧
    ∃ used b mb, used ≤ jointBudget a.advice.count w+f.readTicks+2 ∧ F.ContainsInput mb ∧
      Frame L (readings (S.publicWords u)) (readings mb) ∧
      (∀ j < a.header, readings mb (a.dst+j) = readings (modeMemory (w:=w) G args pin ext u) (f.addr f.partner j)) ∧
      scalar = boundedValue eval (S.publicWords u) mac b mb (S.limit.val-used) S.burst.val (n^25) := by
  intro P G a f L F scalar ready time nonzero
  have tag : modeTag (w:=w) G args pin ext u ≠ 0 := fun zero => nonzero (ite_eq_left zero)
  have live : scalar = packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u :=
    ite_eq_right tag
  have guard := packetNative_guarded physical eval mac S pack fit args pin ext u he ready time (live ▸ nonzero)
  have small : jointBudget a.advice.count w+f.readTicks+2 ≤ S.limit.val := by unfold packetUnitBudget at time; omega
  have replay := jointPacket_eval_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
    (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25) ready.operands ready.physical
    ready.gather ready.extended ready.literalOffset ready.packet ready.reference tag small
  obtain ⟨used,b,mb,ticks,input,frame,copied,_,eq⟩ := replay.2 guard
  exact ⟨tag,guard,used,b,mb,ticks,input,frame,copied,live.trans eq⟩

/-- The native sum has one reference column and an independent positive-evaluator
contribution. All physical zero-tag and positive-tag products come from actual
finite RAM executions on real installed wires, and mixed successful tags are impossible. -/
theorem eventually_packet_modes {ξ η : ℝ} (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (physical : UniversalMachine.Program) (R r w a d e : ℕ) (eval : Code)
      (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
      (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
      (∑ ext, ∏ u, packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u) =
        (if pin = (pack 0).reference then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u := by
  filter_upwards [eventually_wired_unit_columnWith hξ small eta,eventually_packetUnitBudget_le_ticks hξ small eta] with n unit budget
  intro physical R r w a d e eval mac S pack fit args pin he bound cutoff G fitted
  let V := packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25)
  have agreed (ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool) (u : Fin (R+1)) (hz : V ext u ≠ 0) :
      (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)) := by
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    have team : (f.teams:ℝ) ≤ (n:ℝ)^η :=
      (Nat.cast_le.mpr bound).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have h := fitted u
    have time := budget w d ((S.publicWords u) 0).val (pack u) a.advice f L h.physical rfl team h.packet h.gather.count rfl
    exact packetNative_guarded physical eval mac S pack fit args pin ext u he h (time.trans cutoff) hz
  have split := sum_mode_products G pin args (fun u => ((S.publicWords u) 0).val) (fun u => (fitted u).physical) V agreed
  apply split.trans
  apply congrArg₂ (· + ·)
  · exact unit physical R r w a d e eval mac S pack fit args pin he bound cutoff fitted
  · rfl

/-- Apply the mode decomposition to the sewn signed contraction of the genuine
trusted-clock packet program. The unit-tag part is the Kronecker reference column;
the positive part retains exactly the original finite RAM path clocks and weights. -/
theorem eventually_sewn_packet_modes {Q Γ : Type} [Fintype Q] {m g : ℕ} {ξ η : ℝ}
    (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (mark : Fin 8 → Γ) (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    let P := (withStartup eval).program
    let physical := TeamSite.TimedProcessor.machine P lib mark
    ∀ᶠ t : ℕ in atTop, ∀ (R r w a d e : ℕ) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) (t+1)) (t+1) e) (_hr : 0 < r)
      (_geo : TeamSiteConsistency.Geometry r (t+1) ((withStartup eval).slots+1) w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ t+1 → 2+e+Nat.clog 2 r ≤ t+1 →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ t+1 → S.block.val ≤ t+1 →
      R+1 ≤ width (t+1) η → ticks ξ r (t+1) ≤ S.limit.val →
      ∀ (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool),
        let G := wiringWith physical P (S.withPacket pack) d (TeamScales.link ξ (R+1) (t+1)) (t+1) e fit
        (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w (t+1))) →
        (∀ ext u j, ((G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase).row j).length ≤ 3*S.block.val) →
        Diagonal.signedContraction G.slot pin =
          (if pin=(pack 0).reference then 1 else 0) +
          ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib ((t+1)^25+1))
            S.publicWords S.registers args pin S.limit.val S.burst.val ((t+1)^25) ext u := by
  intro P physical
  filter_upwards [TeamSite.TimedProcessor.eventually_sewn_contraction P lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually (eventually_packet_modes hξ small eta)] with t sewn modes
  intro R r w a d e S pack fit hr geo hw hd hL hblock hteams hlimit args pin G fitted own
  let mac : TeamOpcode.Macros w 8 := TeamSiteEvents.macros lib ((t+1)^25+1)
  have machineValue := sewn R r w a d (TeamScales.link ξ (R+1) (t+1)) e (S.withPacket pack) fit hr geo hw hd hL hblock pin
    (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) own
  have split := modes physical R r w a d e eval mac S pack fit args pin he hteams hlimit fitted
  exact machineValue.trans split

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeTimedScaleModes.lean
section

/-! # Broadcast-mode decomposition at the diagonal's actual resource scales -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

/-- At one true physical geometry, all installed packet and literal assignments
have the reference contribution and the charged evaluator contribution. The initial
RAM ticks, burst bound and private cutoff are the manuscript's actual rounded values. -/
def PacketModesAtScale {Q Γ : Type} [Fintype Q] {m g r n R w e : ℕ} {α ξ : ℝ}
    (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
    (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
      ((withStartup eval).slots+1) 64 32 α ξ r n R w e) : Prop :=
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  ∀ (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool)
    (free : Fin (R+1) → Fin r → Fin (freeWidth physical α 32 64 r w n) → Bool)
    {d : ℕ} (pack : Fin (R+1) → ReferencePacket w d) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool),
    let S := TimedProcessor.scaleData P lib mark geo pub reg advice free
    let G := wiringWith physical P (S.withPacket pack) d (link ξ (R+1) n) n e geo.fits
    (∀ u, (args u).Fitted G u (pack u) (pub u) (adviceOffsetWith physical r 32 64 w n)) →
    Diagonal.signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        pub reg args pin (ticks ξ r n) (width n (1/2)) (n^25) ext u

/-- Any calibrated geometry for this timed executable gives the packet identity,
using a threshold independent of its team counts, word width and sorter depth. -/
theorem eventually_modes_of_geometry {Q Γ : Type} [Fintype Q] {m g : ℕ} {ξ η : ℝ}
    (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ) (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ t : ℕ in atTop, ∀ (α : ℝ) (R r w e : ℕ), 0 < r → R+1 ≤ width (t+1) η →
    ∀ geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
      ((withStartup eval).slots+1) 64 32 α ξ r (t+1) R w e, PacketModesAtScale eval lib mark geo := by
  filter_upwards [eventually_sewn_packet_modes hξ small eta eval he lib mark distinct] with t modes
  intro α R r w e hr exterior geo pub reg advice free d pack args pin S G fitted
  have hH : block ξ (t+1) ≤ t+1 := by
    have localCap := geo.baseline.rowCapacity
    have fit := geo.baseline.localSort
    omega
  exact modes R r w _ d e S pack geo.fits hr geo.baseline geo.widened geo.dimensions
    geo.comparators hH exterior le_rfl args pin fitted (fun ext u j =>
      TimedProcessor.scaleInput (withStartup eval).program lib mark geo (S.withPacket pack) u j pin ext
        (args u).ibase (args u).hbase (args u).starbase)

/-- The common admissible exponent is chosen before the evaluator and the native
library. Every sufficiently large dimension simultaneously supports the actual timed
program, sorter and signed mode decomposition for all admitted team geometries. -/
theorem eventually_packetModesAtScale (D : ℕ) {α ξ η : ℝ}
    (hα : α < 3) (hξ : 0 < ξ) (small : ξ ≤ 1) (order : ξ ≤ α) (eta : η ≤ 1-ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {Q Γ : Type} [Fintype Q] {m g : ℕ} (eval : Code),
      eval.withoutAccept = true → ∀ (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ),
      (∀ j, (lib j).alphabet.blank ≠ mark j) → ∀ᶠ t : ℕ in atTop, ∀ r : ℕ,
      0 < r → (r : ℝ) ≤ (2 : ℝ)^(((t+1 : ℕ) : ℝ)^ω) → ∀ R : ℕ, R+1 ≤ width (t+1) η →
      let P := (withStartup eval).program
      let w := logWidth r (t+1)^(D+1)
      let e := Wires.sortExponent (block ξ (t+1))
      ∃ geo : Scale (TimedProcessor.machine P lib mark) ((withStartup eval).slots+1) 64 32 α ξ r (t+1) R w e,
        PacketModesAtScale eval lib mark geo := by
  obtain ⟨ω,positive,scale⟩ := FieldProcessor.eventually_programGeometry D hα hξ (by linarith) order
  refine ⟨ω,positive,?_⟩
  intro Q Γ inst m g eval he lib mark distinct
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (scale P lib physical),
    eventually_modes_of_geometry hξ small eta eval he lib mark distinct] with t geometry modes
  intro r hr admissible R exterior _ w e
  have geo := geometry r hr admissible R
  exact ⟨geo,modes α R r w e hr exterior geo⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeTimedArena.lean
section

/-! # Installed broadcast operands from the physical timed startup arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamSite TeamScales
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

/-- The addresses consumed by the unit branch and the common header reader in a
contiguous physical arena. The live and substituted index each have a full pin region. -/
def StartupArena.unitAddresses {w d : ℕ} (A : StartupArena) (off : ℕ) (p : ReferencePacket w d) : UnitAddresses :=
  ⟨A.header,A.broadcastBase,A.ibase,A.hbase,A.dense+p.offset,⟨off,A.copied,A.dense⟩⟩

/-- The physical input precedes all scratch regions. The literal length includes
the executable prefix of the actual timed machine and its whole free suffix. -/
noncomputable def programArena (physical : UniversalMachine.Program)
    (R r w n free link header copied : ℕ) : StartupArena :=
  ⟨R+1,r,entryLiteral physical (w+1) n (prefixCapacity r 32 64 w n+1+free),link,header,copied⟩

/-- The true allocated public word bank satisfies all eight readout conditions on
the actual wiring. This includes the advised reference offset and disjoint copies. -/
theorem fitted_programArena {pc routines R r w a d link n e : ℕ}
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n e)
    (header copied : ℕ) (u : Fin (R+1)) (p : ReferencePacket w d) (extra : Arg → Word w)
    (three : 2 < R+1) (hdr : 0 < header) (cap : header ≤ r*link)
    (length : p.bits.length ≤ copied) (copies : copied ≤ r) :
    let A := programArena physical R r w n a link header copied
    let off := adviceOffsetWith physical r 32 64 w n
    let B := A.operands u off p
    let G := wiringWith physical P S d link n e fit
    A.next < 2^w → (A.unitAddresses off p).Fitted G u p (B.bank extra) off := by
  intro A off B G ceiling
  have pos := hdr.trans_le cap
  have slot : off < A.literal := by
    dsimp [A,off,programArena,adviceOffsetWith,entryLiteral]
    omega
  have all := A.fits u off p three (Nat.pos_of_mul_pos_right pos) ((Nat.zero_le _).trans_lt slot)
    (Nat.pos_of_mul_pos_left pos) hdr (Nat.mul_comm r link ▸ cap) slot length copies ceiling
  have frame : ((B.bank extra) 0).val = A.frame := B.frameBase_word extra all.1
  constructor
  · exact B.packetFrame extra all.1
  · rw [frame]; exact all.2.1
  · rw [frame]; exact all.2.2.1
  · rw [frame]; exact all.2.2.2.1
  · rfl
  · exact length
  · rfl
  · left
    change A.dense+p.offset+d ≤ A.dense+copied
    rw [p.bits_length] at length
    omega

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
  ((withStartup eval).slots+1) 64 32 α ξ r n R w e)

/-- The exact wired native decomposition on allocated scalar operands, for
arbitrary evaluator fields, private data literals, initial registers and live pins. -/
def AllocatedPacketModes (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d) : Prop :=
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  let free := freeWidth physical α 32 64 r w n
  let A := programArena physical R r w n free (link ξ (R+1) n) header copied
  let off := adviceOffsetWith physical r 32 64 w n
  let args := fun u => A.unitAddresses off (pack u)
  ∀ (extra : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (fields : Fin (R+1) → Fin r → Fin free → Bool) (pin : Fin d → Bool),
    let pub := fun u => (A.operands u off (pack u)).bank (extra u)
    let S := TimedProcessor.scaleData P lib mark geo pub reg (fun _ _ => false) fields
    let G := wiringWith physical P (S.withPacket pack) d (link ξ (R+1) n) n e geo.fits
    Diagonal.signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        pub reg args pin (ticks ξ r n) (width n (1/2)) (n^25) ext u

/-- Instantiate the true bank and disjoint addressed ranges on the timed scale. -/
theorem PacketModesAtScale.allocated (modes : PacketModesAtScale eval lib mark geo)
    (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
    (three : 2 < R+1) (hdr : 0 < header) (cap : header ≤ r*link ξ (R+1) n)
    (length : ∀ u, (pack u).bits.length ≤ copied) (copies : copied ≤ r) :
    let physical := TimedProcessor.machine (withStartup eval).program lib mark
    let free := freeWidth physical α 32 64 r w n
    let A := programArena physical R r w n free (link ξ (R+1) n) header copied
    A.next < 2^w → AllocatedPacketModes eval lib mark geo header copied pack := by
  intro physical free A ceiling extra reg fields pin pub S G
  let off := adviceOffsetWith physical r 32 64 w n
  let args := fun u => A.unitAddresses off (pack u)
  apply modes pub reg (fun _ _ => false) fields pack args pin
  intro u
  exact fitted_programArena physical (withStartup eval).program (S.withPacket pack) geo.fits
    header copied u (pack u) (extra u) three hdr cap (length u) copies ceiling

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveHeaderRead.lean
section

/-! # All common-header coordinates of a nonzero physical evaluation product -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins RoutingISA.Evaluator ProcessorSlots Routing
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
  (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)

/-- Original RAM word at a given position in the team's physical reference block. -/
noncomputable def headerReading (u : Fin (R+1)) (i : ℕ) : ℕ :=
  let f := G.transferFrame u (args u).header (args u).dst
  readings (modeMemory (w:=w) G args pin ext u) (f.addr f.partner i)

/-- Two accepted broadcasts agree at each physically reserved coordinate, through
the actual words shared by the two team input images. -/
theorem headerReading_eq {u v : Fin (R+1)} {base : ℕ} (i : ℕ)
    (fu : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (iu : i < (args u).header) (iv : i < (args v).header)
    (hu : (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)))
    (hv : (G.transferFrame v (args v).header (args v).dst).Agrees (readings (modeMemory (w:=w) G args pin ext v))) :
    headerReading (w:=w) G args pin ext u i = headerReading (w:=w) G args pin ext v i := by
  by_cases same : u=v
  · rw [same]
  let p : Fin (r*link) := ⟨i,by simpa only [BroadcastFrame.capacity,Wiring.transferFrame,Nat.mul_comm] using iu.trans_le fu.cap⟩
  let A := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let B := G.processorFields v pin ext (args v).ibase (args v).hbase (args v).starbase
  have shared := G.read_exterior_swap u v same pin ext _ _ _ _ _ _ (processorMemory A w) (processorMemory B w)
    (A.containsInput_initial w) (B.containsInput_initial w) p
  exact (hu v v.isLt (fun eq => same (Fin.ext eq.symm)) i iu).symm.trans
    ((congrArg Fin.val shared).trans (hv u u.isLt (fun eq => same (Fin.ext eq)) i iv))

/-- Every reference word is the bit of any chosen physical block, on the genuine
initial RAM image of the team. Hence there is one common entire bit list. -/
theorem headerReading_observed (L : WireLayout (R+1) r link) (hw : 0 < w)
    (width : ∀ u, (args u).header = L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (guard : ∀ u, (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)))
    (fixed : Block (R+1)) (u : Fin (R+1)) (i : Fin L.header) :
    headerReading (w:=w) G args pin ext u i = ((L.exteriorEquiv ext).broadcast fixed i).toNat := by
  let lo := fixed.val.1
  let hi := fixed.val.2
  have lohi : lo < hi := fixed.property
  have near := headerReading_eq G args pin ext i.val (fit u) (i.isLt.trans_eq (width u).symm)
    (i.isLt.trans_eq (width lo).symm) (guard u) (guard lo)
  let A := G.processorFields lo pin ext (args lo).ibase (args lo).hbase (args lo).starbase
  have read := G.read_message_header L lo hi lohi.ne pin ext _ _ _ (processorMemory A w) (A.containsInput_initial w) hw i
  have edge : blockOf lo hi lohi.ne = fixed := by apply Subtype.ext; simp [blockOf,lohi,lo,hi]
  rw [edge] at read
  have same := guard lo hi hi.isLt (fun eq => lohi.ne (Fin.ext eq.symm)) i.val (i.isLt.trans_eq (width lo).symm)
  exact near.trans (same.symm.trans read)

/-- All positive agreeing teams read the same observed list, beginning with the
positive tag. Every equality refers to the original physical processor RAM. -/
theorem observed_positive (L : WireLayout (R+1) r link) (hw : 0<w)
    (sizes : ∀ i, (args i).header = L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (guards : ∀ i, (G.transferFrame i (args i).header (args i).dst).Agrees (readings (modeMemory (w:=w) G args pin ext i)))
    (tag : modeTag (w:=w) G args pin ext 0 ≠ 0) (fixed : Block (R+1)) :
    (∀ b, (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast fixed) ∧
      (JointHeader.observed L ext fixed).head? = some true ∧
      ∀ u (j : Fin L.header), headerReading (w:=w) G args pin ext u j = ((L.exteriorEquiv ext).broadcast fixed j).toNat := by
  have read := headerReading_observed G args pin ext L hw sizes base fit guards
  have room := (fit 0).branch.trans_eq (sizes 0)
  have first := read fixed 0 ⟨0,room⟩
  change modeTag (w:=w) G args pin ext 0 = _ at first
  have on : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ = true := by
    cases z : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ with
    | false => exact (tag (first.trans (congrArg Bool.toNat z))).elim
    | true => rfl
  refine ⟨?_,?_,read fixed⟩
  · intro b
    funext j
    exact (show Function.Injective Bool.toNat by decide) ((read b 0 j).symm.trans (read fixed 0 j))
  · change (List.ofFn ((L.exteriorEquiv ext).broadcast fixed)).head? = some true
    rw [List.head?_eq_some_head (by simp [room.ne']),List.head_ofFn]
    exact congrArg some on

namespace ProcessorSlots

/-- A nonzero product of the actual positive evaluators determines the full common
header on every unordered block. Every true residual native machine received exactly
that copied list, with the tick charge subtracted from its original window. -/
theorem positive_product_header (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link)
    (fixed : Block (R+1)) (hw : 0 < w) (width : ∀ u, (args u).header = L.header) (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let val := positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext
    let bits := JointHeader.observed L ext fixed
    (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, packetUnitBudget (args u).advice.count w (G.transferFrame u (args u).header (args u).dst)
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ S.limit.val) →
    (∏ u, val u) ≠ 0 →
    (∀ b, (L.exteriorEquiv ext).broadcast b = JointHeader.headerBits bits (JointHeader.observed_length ..)) ∧
      bits.head? = some true ∧ ∀ u, let f := G.transferFrame u (args u).header (args u).dst
        ∃ used bank mem, used ≤ jointBudget (args u).advice.count w+f.readTicks+2 ∧
          (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase).ContainsInput mem ∧
          Frame (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) (readings (S.publicWords u)) (readings mem) ∧
          JointHeader.FlatAt mem (args u).dst bits ∧
          val u = boundedValue eval (S.publicWords u) mac bank mem (S.limit.val-used) S.burst.val (n^25) := by
  intro P G val bits fitted time nz
  have live (u : Fin (R+1)) : val u ≠ 0 := fun hz => nz (Finset.prod_eq_zero (Finset.mem_univ u) hz)
  have residual := fun u => positiveMasked_residual physical eval mac S pack fit args pin ext u he (fitted u) (time u) (live u)
  obtain ⟨common,active,read⟩ := observed_positive G args pin ext L hw width (fun u => ((S.publicWords u) 0).val)
    (fun u => (fitted u).physical) (fun u => (residual u).2.1) (residual 0).1 fixed
  refine ⟨fun b => (common b).trans (JointHeader.observed_bits ..).symm,active,?_⟩
  · intro u f
    obtain ⟨used,bank,mem,ticks,physical',frame,copied,eq⟩ := (residual u).2.2
    refine ⟨used,bank,mem,ticks,physical',frame,JointHeader.flatAt_of_values hw mem (args u).dst bits ?_,eq⟩
    intro i
    have j : i.val < L.header := i.isLt.trans_eq (JointHeader.observed_length ..)
    exact (copied i.val (j.trans_eq (width u).symm)).trans ((read u ⟨i.val,j⟩).trans (by simp [bits,JointHeader.observed]))

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedEpoch.lean
section

/-! # Compiled count words of the normalized site execution

The native output ordinal enumerates a dense physical history. Projecting
the verifier states onto that machine identifies the same local choices,
in the same tree order, and the same densely stored terminal network.
The surrounding frames subdivide the actual inputs and place this root
on the sites of the specified execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive Physical VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace Program

variable {k b : ℕ} {I P : Type} [Fintype I] {bits : P → ℕ} {A : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Normalized.Program (B := B) e view)
    (good : ∀ j, A j → Prop) (closed : Capacity.Closed F.system good)

/-- Use the genuine dense-input program on physically admissible states.
The sorted stage and its profile on every such child tuple are unchanged. -/
noncomputable def restrict : Normalized.Program (B := B) e
    (fun n (a : {a // good n a}) => view n a.val) where
  stage i c := F.stage i (Subtype.val ∘ c)
  advance i c q := ⟨F.advance i (Subtype.val ∘ c) q,closed i.val i.isLt _ (fun a => (c a).property) q⟩
  sound i c q := F.sound i (Subtype.val ∘ c) q

/-- The normalized bounded codec acts on the exact adaptive restriction. -/
theorem restrict_system : (F.restrict good closed).system = Capacity.restrict F.system good closed := rfl

end Program

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {M : SiteMachine S d P bits} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : SiteExecution S M input route)
    {A : ℕ → Type*} {R : System S.fanIn S.rounds A} (p : Projection R M.F.system)
    (leaf : Fin (S.fanIn^S.rounds) → A 0) (hleaf : ∀ i, p.physical 0 (leaf i) = run.flat i)

/-- Native output number of the dense epoch as the exact recursive history
of its verifier state. The correspondence at each node is supplied by the projection. -/
noncomputable def ordinal : Fin run.expansion.terms ≃ (flatChoice R leaf).Index :=
  run.enum.trans (p.flat leaf run.flat hleaf).index.symm

/-- The final network is exactly the stored physical network for this numbered
term, including its layout, tensor tables, site placement and charged segments. -/
theorem ordinal_root (q : Fin run.expansion.terms) :
    (p.physical S.rounds ((flatChoice R leaf).term (run.ordinal p leaf hleaf q))).val =
      M.F.terminal run.flat (run.enum q) := by
  let corr := p.flat leaf run.flat hleaf
  have h := corr.root (corr.index.symm (run.enum q))
  rw [corr.index.apply_symm_apply] at h
  exact congrArg Subtype.val h

/-- Actual fixed count fields of all branches in this physical output ordinal. -/
noncomputable def word {G : ℕ → Type} (C : Codec R G) (q : Fin run.expansion.terms) :
    Slot S.fanIn G S.rounds → Bool :=
  flatWord C leaf (run.ordinal p leaf hleaf q)

/-- Distinct native ordinals have distinct full profile words. -/
theorem word_injective {G : ℕ → Type} (C : Codec R G) :
    Function.Injective (run.word p leaf hleaf C) :=
  (flatWord_injective C leaf).comp (run.ordinal p leaf hleaf).injective

/-- The wrapped epoch accepts exactly these native count words. Its public
state represents the actual returned pack and integral site routes of that
same ordinal, after the supplied physical input and terminal transformations. -/
theorem correct {G W : ℕ → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (W i)] {X V : Type}
    [Fintype X] [Fintype V] (C : Codec R G) (rep : Represents A W) (step : Steps S.fanIn S.rounds W G)
    (ok : LocalCorrect C rep step) (pre : Frame X (Fin (S.fanIn^S.rounds) × W 0))
    (post : Frame (X ⊕ W S.rounds) V) (x : X → Bool)
    (result : (V → Bool) → (pack : Pack D (Fin (S.fanIn^S.rounds) × P) (fun z => bits z.2) K) →
      SiteRoutes pack (Cube D) (d+1) S.budget → Prop)
    (start : ∀ i, rep 0 (fun j => pre.eval x (i,j)) (leaf i))
    (finish : ∀ (i : M.F.Hist run.flat) z a, rep S.rounds z a →
      (p.physical S.rounds a).val = M.F.terminal run.flat i →
      result (post.eval (Sum.elim x z)) (flattenPack S.rounds (M.F.terminal run.flat i).pack)
        (run.out i).routes.flatten)
    (g : Slot S.fanIn G S.rounds → Bool) :
    let f := wrappedEpoch pre step post
    (f.eval (Sum.elim x g) (.inr ()) = true ↔ ∃ q, g = run.word p leaf hleaf C q) ∧
    ∀ q, g = run.word p leaf hleaf C q →
      result (fun j => f.eval (Sum.elim x g) (.inl j)) (run.expansion.pack q) (run.expansion.routes q) := by
  intro f
  let idx := run.ordinal p leaf hleaf
  have tree := flatEpoch_correct C rep step ok leaf (fun i j => pre.eval x (i,j)) start g
  constructor
  · rw [show f.eval (Sum.elim x g) (.inr ()) = _ from wrappedEpoch_flag pre step post x g,tree.1]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨idx.symm a,?_⟩
      change g = flatWord C leaf (idx (idx.symm a))
      rwa [idx.apply_symm_apply]
    · rintro ⟨q,hq⟩
      exact ⟨idx q,hq⟩
  · intro q hq
    rw [show (fun j => f.eval (Sum.elim x g) (.inl j)) = _ from wrappedEpoch_state pre step post x g]
    exact finish (run.enum q) _ _ (tree.2 (idx q) hq) (run.ordinal_root p leaf hleaf q)

variable (good : ∀ j, S.State d P bits j → Prop) (closed : Capacity.Closed M.F.system good)
    (bounded : ∀ i, good 0 (run.flat i)) {w : ℕ → ℕ}

/-- Canonical count word for the actual dense execution when only admissible
physical children satisfy the public count capacity. -/
noncomputable def boundedWord (room : (M.F.restrict good closed).Fits w) (q : Fin run.expansion.terms) :=
  run.word (Projection.capacity M.F.system good closed) (fun i => ⟨run.flat i,bounded i⟩) (fun _ => rfl)
    ((M.F.restrict good closed).codec room) q

/-- The bounded public count words still distinguish all original dense ordinals. -/
theorem boundedWord_injective (room : (M.F.restrict good closed).Fits w) :
    Function.Injective (run.boundedWord good closed bounded room) :=
  run.word_injective (Projection.capacity M.F.system good closed) _ _ ((M.F.restrict good closed).codec room)

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedEnriched.lean
section

/-! # The physical site epoch on the complete assigned state

The circuit and the geometry use one enriched program on the very same
subdivided leaves. Its terminal index identifies the full saved state and
the final physical site motion on that state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget)

/-- A site-to-site execution of the actual named program, from the installed
subdivisions through the chosen physical motion of each terminal histogram. -/
structure EnrichedExecution where
  /-- Complete public state on each installed subdivision. -/
  flat : Fin (S.fanIn^S.rounds) → A 0
  /-- Genuine geometric subdivision of its given site network. -/
  initialSites : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos
  originalPack : ∀ i, (initialSites i).pack = input i
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  originalPotential : ∀ i, (initialSites i).routes.potential S.weight = (route i).potential S.weight
  /-- Actual terminal motion chosen on each stored pin vector. -/
  selected : F.Hist flat → Cube D → Fin S.motions
  minimum : ∀ q, S.Minimizes (F.terminal flat q) (selected q)
  /-- Physical return value of this same execution. -/
  output : EnrichedOutput F flat initialSites selected

namespace EnrichedExecution

variable {F input route} (run : EnrichedExecution F input route)

/-- Public number of an actual enriched terminal histogram. -/
noncomputable def enum := (Fintype.equivFin (F.Hist run.flat)).symm

/-- The returned site expansion on the supplied valued inputs. Its term
numbering enumerates the full enriched history, including all multiplicities. -/
noncomputable def expansion : SiteExpansion (outputDepth := d+1) S.positiveFanIn input route S.weight S.error where
  terms := Fintype.card (F.Hist run.flat)
  pack q := flattenPack S.rounds (F.terminal run.flat (run.enum q)).pack
  routes q := (run.output.out (run.enum q)).routes.flatten
  tensor x := by
    have h := run.output.tensor x
    rw [funext run.originalPack] at h
    exact h.trans (run.enum.sum_comp (fun i => (flattenPack S.rounds (F.terminal run.flat i).pack).tensor x)).symm
  bound q := by
    have h := run.output.bound (run.enum q)
    rwa [funext run.originalPotential] at h

/-- The exact branch count fields, with no conversion through another machine's
choice type. -/
noncomputable def word {w : ℕ → ℕ} (room : F.Fits w) (q : F.Hist run.flat) :=
  flatWord (F.codec room) run.flat q

/-- An accepted branch specifies one actual enriched histogram. -/
theorem word_injective {w : ℕ → ℕ} (room : F.Fits w) : Function.Injective (run.word room) :=
  flatWord_injective (F.codec room) run.flat

variable {w : ℕ → ℕ} (room : F.Fits w) {W : ℕ → Type} [∀ i, Fintype (W i)]
    (rep : Represents A W) (step : Steps S.fanIn S.rounds W
      (Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level d) e.count w))
    (ok : LocalCorrect (F.codec room) rep step) {X V : Type} [Fintype X] [Fintype V]
    (pre : Frame X (Fin (S.fanIn^S.rounds) × W 0)) (post : Frame (X ⊕ W S.rounds) V)
    (x : X → Bool) (start : ∀ i, rep 0 (fun j => pre.eval x (i,j)) (run.flat i))

/-- The exact enriched root, including its assigned words, before final site routing. -/
noncomputable abbrev root (q : F.Hist run.flat) := (flatChoice F.system run.flat).term q

include ok start in
/-- The validity output tests exactly the physical histograms of this execution.
On their true words the inner circuit represents the entire stored state. -/
theorem checked (g : Slot S.fanIn
    (Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level d) e.count w) S.rounds → Bool) :
    ((wrappedEpoch pre step post).eval (Sum.elim x g) (.inr ()) = true ↔ ∃ q, g = run.word room q) ∧
      ∀ q, g = run.word room q →
        rep S.rounds (fun j => (flatEpoch step).eval (Sum.elim (pre.eval x) g) (.inl j)) (run.root q) := by
  rw [wrappedEpoch_flag]
  exact flatEpoch_correct (F.codec room) rep step ok run.flat (fun i j => pre.eval x (i,j)) start g

include ok start in
/-- The actual post-frame receives this very root's stored pin assignment.
Its output therefore describes the corresponding flattened pack and site routes. -/
theorem correct
    (result : (V → Bool) → (p : Pack D (Fin (S.fanIn^S.rounds) × P) (fun z => bits z.2) K) →
      SiteRoutes p (Cube D) (d+1) S.budget → Prop)
    (finish : ∀ q z, rep S.rounds z (run.root q) →
      result (post.eval (Sum.elim x z)) (flattenPack S.rounds (F.terminal run.flat q).pack) (run.output.out q).routes.flatten)
    (g : Slot S.fanIn
      (Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level d) e.count w) S.rounds → Bool) :
    let f := wrappedEpoch pre step post
    (f.eval (Sum.elim x g) (.inr ()) = true ↔ ∃ q, g = run.word room q) ∧
    ∀ q, g = run.word room q → result (fun j => f.eval (Sum.elim x g) (.inl j))
      (flattenPack S.rounds (F.terminal run.flat q).pack) (run.output.out q).routes.flatten := by
  intro f
  obtain ⟨guard,stored⟩ := run.checked room rep step ok pre post x start g
  refine ⟨guard,fun q hq => ?_⟩
  rw [show (fun j => f.eval (Sum.elim x g) (.inl j)) = _ from wrappedEpoch_state pre step post x g]
  exact finish q _ (stored q hq)

end EnrichedExecution
end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedDenseSiteReplay.lean
section

/-! # Field-specialized replay on the enriched public site machine

The branch states can contain an entire assigned public pin vector, its sparse
directory and auxiliary metadata. The replay follows the very program that reads
these states. Its indices are the actual stored histograms of that program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit.Normalized
open scoped Classical BigOperators BorderVNP.Epoch.Cube
open private sameStorage from OAI.Computability.BorderVNP.CellPrivateProcedure
attribute [local instance] portFintype

universe u

variable {D m d exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
  [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
  {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type u} {view : S.GeometricView d P bits A}
  {F : S.EnrichedProgram d view} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- Transport leaf factors and unary positions from the original network through
the equality subdivision stored in this enriched public machine state. -/
noncomputable def installed (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout) :
    Tracked Team Param Gadget exp (view 0 (run.flat i)).pack.layout := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact out.tracked ((original.tracked t).subdivide (data.routes.routes S.radius))

/-- Reading the tagged values through the true subdivision gives the original
specialized tensor for each supplied free-port tuple. -/
theorem installed_tensor (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (values : Gadget → E) (x : Ports bits) :
    ((installed run i t).valued values).tensor x = (t.valued values).tensor x := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact (out.tracked_tensor _ values x).trans
    (((original.tracked t).subdivide_tensor (data.routes.routes S.radius) values x).trans
      (original.tracked_tensor t values x))

/-- The actual sparse output cable IDs determine the physical dense save on every
enriched transition. The extra data in a branch are retained by the true `F.advance`. -/
noncomputable def storage (save : F.SaveNames) : DenseReplay.Saved F :=
  fun i c q => by
    rw [save.stored i c q]
    exact Storage.dense _ (save.number i c q)

variable (save : F.SaveNames) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- The specialized terminal on an actual enriched-history index, before any
ordinal conversion. The same index addresses the terminal motion and pin transcript. -/
noncomputable def term (q : F.Hist run.flat) :
    Tracked (Fin (S.fanIn^S.rounds) × Team) Param Gadget exp (flattenPack S.rounds (F.terminal run.flat q).pack).layout :=
  Replay.publicFlat F.system (fun n a => (view n a).pack.layout)
    (DenseReplay.move F y hy pos (storage save)) S.rounds le_rfl run.flat
    (fun i => installed run i (t i)) q

/-- The complete product of the supplied leaf values is obtained by summing over
the actual full enriched histories, with all public pin and directory data attached. -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun z : Fin (S.fanIn^S.rounds) × P => bits z.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((term run save y hy pos t q).valued values).tensor x := by
  let leaf := fun i => installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ =>
    (installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  exact Replay.publicFlat_sum F.system (fun n a => (view n a).pack.layout)
    (DenseReplay.move F y hy pos (storage save)) values (DenseReplay.move_exact F y hy pos (storage save) values lookup)
    S.rounds le_rfl run.flat leaf x

/-- Access the same terminal at the enumerated output ordinal, for clients
which operate on the public flat expansion. -/
noncomputable def ordinal (j : Fin run.expansion.terms) :
    Tracked (Fin (S.fanIn^S.rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  term run save y hy pos t (run.enum j)

/-- The finite output numbering preserves the entire enriched replay sum. -/
theorem sum_ordinals (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun z : Fin (S.fanIn^S.rounds) × P => bits z.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((ordinal run save y hy pos t j).valued values).tensor x :=
  (sum_terms run save y hy pos t values lookup x).trans
    (run.enum.sum_comp (fun q => ((term run save y hy pos t q).valued values).tensor x)).symm

end Diagonal.CellEntries.EnrichedSiteReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewEnriched.lean
section

/-! # Original vertex addresses on enriched public histograms -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Cover Epoch Epoch.Round CellEntries PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] {bits : P → ℕ} {e : PaidIdentity K D m}

/-- The saved cable numbering gives the actual layout isomorphism of each
branch, even when the state keeps additional data beyond its placed pack. -/
noncomputable def namesStorage {k b : ℕ} {I : Type} [Fintype I] {A : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (names : F.SaveNames) :
    DenseReplay.Saved F := fun i c q => by
  rw [names.stored i c q]
  exact Storage.dense _ (names.number i c q)

variable {d : ℕ} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type*}
    {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view)
    (flat : Fin (S.fanIn^S.rounds) → A 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    (originalPack : ∀ i, (initial i).pack = input i)

/-- Installation sends an original host to its old endpoint in the
particular routed equality subdivision chosen for this public input. -/
noncomputable def enrichedInstalledHosts (i : Fin (S.fanIn^S.rounds)) :
    Retains (input i).layout (view 0 (flat i)).pack.layout := by
  let data := initial i
  let original := Retains.ofEq (congrArg Pack.layout (originalPack i).symm)
  let installed := Retains.ofEq (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact original.trans ((Retains.subdivide data.pack.layout (data.routes.routes S.radius)).trans installed)

/-- The address of each original host in the stored output of this
particular enriched histogram, including its true leaf subdivision. -/
noncomputable def enrichedHistoryHosts (names : F.SaveNames) (q : F.Hist flat) :
    Retains (parallelPacks input).layout (flattenPack S.rounds (F.terminal flat q).pack).layout :=
  (Retains.parallel (enrichedInstalledHosts flat initial originalPack)).trans
    (normalizedHosts F (namesStorage F names) flat q)

variable [Fintype P] {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}

/-- Original addresses on the output returned for the given native index,
with the initial layout and leaf names read from this execution itself. -/
noncomputable def enrichedEpochHosts {F : S.EnrichedProgram d view}
    (run : SiteSchedule.EnrichedExecution F input route) (names : F.SaveNames) (q : F.Hist run.flat) :
    Retains (parallelPacks input).layout (flattenPack S.rounds (F.terminal run.flat q).pack).layout :=
  enrichedHistoryHosts F run.flat run.initialSites run.originalPack names q

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedEnrichedEpochRecords.lean
section

/-! # Physical records on the richer named processor state

The true machine keeps its incoming cable order, outgoing cable order and
auxiliary words throughout each inner history. Its stage measurements and
retained records apply to that exact geometric view of the named state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : EnrichedExecution F input route)
    (fields : ∀ i, RecordData (input i).layout)

/-- Input box fields transported to the very input installed at this leaf. -/
def inputFields (i : Fin (S.fanIn^S.rounds)) : RecordData (run.initialSites i).pack.layout :=
  cast (congrArg (fun p : Pack D P bits K => RecordData p.layout) (run.originalPack i).symm) (fields i)

/-- The corresponding initial local bounds hold at the real input cover depth. -/
theorem inputFields_bound (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ i t, @localRecords D (Port S.fanIn P 0) (portFintype (P := P)) (width bits S.fanIn 0)
      (run.initialSites i).pack.layout ex (run.inputFields fields i).prior (run.inputFields fields i).payload
      (fun v => reduceMove (S.level d 0) ((run.initialSites i).routes.origin v) = t) ≤ M := by
  intro i
  exact RecordData.transfer_site_cap (S.start_level d) (run.originalPack i) (run.originalRoutes i) (fields i) ex M
    (fun t => by
      have heq : (portFintype (P := P) (k := S.fanIn) (b := 0) : Fintype P) = ‹Fintype P› := Subsingleton.elim _ _
      change @localRecords D P (portFintype (P := P) (k := S.fanIn) (b := 0)) bits (input i).layout ex
        (fields i).prior (fields i).payload (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M
      rw [heq]; exact hm i t)

/-- The installed metadata in the selected output of this native histogram. -/
noncomputable def recordFields (names : F.SaveNames) (q : F.Hist run.flat) :
    RecordData (flattenPack S.rounds (F.terminal run.flat q).pack).layout :=
  let r := F.siteRecords names run.flat run.initialSites (run.inputFields fields) q
  ⟨r.prior,r.payload⟩

/-- Both modes of the local cap use the same named histories and the same
public terminal motions, including when child sidecar fields differ. -/
theorem recordCertificate (names : F.SaveNames)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ q t, 1+localRecords (flattenPack S.rounds (F.terminal run.flat q).pack).layout ex
      (run.recordFields fields names q).prior (run.recordFields fields names q).payload
      (fun v => reduceMove (d+1) ((run.output.out q).routes.flatten.origin v) = t) ≤ S.recordFactor*(1+M) :=
  fun q t => F.siteRecords_bound names (fun i => (S.source.pattern i).record) cert
    run.flat run.initialSites (run.inputFields fields) ex M (run.inputFields_bound fields ex M hm) q (run.output.out q) t

end PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedLeafPayload.lean
section

/-! # Scalar counts on the equality subdivisions actually installed by an enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing
open private sameStorage from OAI.Computability.BorderVNP.CellPrivateProcedure

variable {D k exp : ℕ} {Team Param Gadget P : Type} [Fintype Team] [Fintype Param] {bits : P → ℕ}

/-- Cast both a tagged site and its actual record fields along the same equality
of layouts. The scalar charge is unchanged at the corresponding physical box. -/
theorem PayloadBound.sameLayout {α : Type*} (net : α → Network D P bits) {a b : α} (eq : a = b)
    (t : Tracked Team Param Gadget exp (net a)) (data : RecordData (net a))
    (h : PayloadBound t.tags data.payload) :
    PayloadBound ((sameStorage (congrArg net eq)).tracked t).tags
      (cast (congrArg (fun a => RecordData (net a)) eq) data).payload := by
  subst b
  exact h.stored (Storage.id _)

/-- The old site factors keep their own scalar payload. Every new equality
site has value zero or one and therefore carries zero scalar occurrences. -/
theorem PayloadBound.subdivision {N : Network D P bits} (t : Tracked Team Param Gadget exp N)
    (routes : N.WireRoutes) (data : RecordData N) (h : PayloadBound t.tags data.payload) :
    PayloadBound (t.subdivide routes).tags (Sum.elim data.payload (fun _ => 0)) := by
  classical
  intro v z x g
  rcases v with old | new
  · exact h old _ _ g
  · change (counters (if _ then 1 else (0 : Entry Param Gadget))).2 g ≤ 0
    split <;> rfl

namespace EnrichedSiteReplay

open PackedHistoryCircuit.Normalized

universe u

variable {m d : ℕ} [NeZero D] {K : Type} [Field K] [Fintype P]
  {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
  {A : ℕ → Type u} {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- The conditioned tag table and payload map travel through precisely the
same original-pack equality, geodesic equality subdivision and leaf-state save. -/
theorem installed_payloadBound (fields : ∀ i, RecordData (input i).layout)
    (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (h : PayloadBound t.tags (fields i).payload) :
    PayloadBound (installed run i t).tags ((run.initialSites i).installedData (run.inputFields fields i)).payload := by
  let d := run.initialSites i
  let moved := (sameStorage (congrArg Pack.layout (run.originalPack i).symm)).tracked t
  let r := d.routes.routes S.radius
  have original := h.sameLayout (fun p : Pack D P bits K => p.layout) (run.originalPack i).symm t (fields i)
  have subdiv := original.subdivision moved r (run.inputFields fields i)
  let data : RecordData (d.pack.layout.subdivide r) :=
    ⟨Sum.elim (run.inputFields fields i).prior (fun _ => 0),Sum.elim (run.inputFields fields i).payload (fun _ => 0)⟩
  exact subdiv.sameLayout (fun p => p.pack.layout) d.realizes.symm (moved.subdivide r) data

end EnrichedSiteReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedReplayPayload.lean
section

/-! # Scalar occurrence budgets through actual enriched dense program histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit.Normalized
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m d exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
  [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
  {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type u}
  {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}

omit [NeZero D] [Field K] in
private theorem save_payload {Q I : Type} [Fintype I] {n cap : ℕ} {widths : Q → ℕ}
    (p z : PlacedPack D Q widths K I n) (number : p.pack.layout.Edge ↪ Fin cap)
    (eq : z = p.dense number) (t : Tracked Team Param Gadget exp p.pack.layout)
    (r : RecordData p.pack.layout) (bound : PayloadBound t.tags r.payload) :
    let save : Storage p.pack.layout z.pack.layout := by rw [eq]; exact Storage.dense _ number
    PayloadBound (save.tracked t).tags
      (transferData eq.symm (⟨r.prior,r.payload⟩ : RecordData (p.dense number).pack.layout)).payload := by
  subst z
  exact bound.stored (Storage.dense _ number)

variable (save : F.SaveNames) (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

omit [Fintype P] in
/-- Record fields and tagged entries are saved using the same physical dense
cable numbering and the same attained profile. -/
theorem move_payloadBound {j : ℕ} (hj : j < S.rounds) (c : Fin S.fanIn → A j)
    (tags : ∀ i, Tracked Team Param Gadget exp (view j (c i)).pack.layout)
    (r : ∀ i, RecordData (view j (c i)).pack.layout) (q : (F.stage ⟨j,hj⟩ c).Index e)
    (old : ∀ i, PayloadBound (tags i).tags (r i).payload) :
    PayloadBound (((storage save) ⟨j,hj⟩ c q).tracked
      (DenseReplay.stageOutput (F.stage ⟨j,hj⟩ c) tags e y hy pos q)).tags (F.saveData save ⟨j,hj⟩ c q r).payload := by
  let i : Fin S.rounds := ⟨j,hj⟩
  let s := F.stage i c
  let raw : RecordData (s.result e q).pack.layout :=
    ⟨s.resultPrior e q (fun h => (r h).prior),s.resultPayload e q (fun h => (r h).payload)⟩
  have stage := DenseReplay.stageOutput_payloadBound s tags e y hy pos q (fun h => (r h).payload) old
  exact save_payload (s.result e q) (view (j+1) (F.advance i c q)) (save.number i c q)
    (save.stored i c q) (DenseReplay.stageOutput s tags e y hy pos q) raw stage

/-- Enumerate the original team positions as in the nested tagged replay. -/
noncomputable local instance {n : ℕ} : Fintype (Port S.fanIn Team n) := Replay.batchFinite S.fanIn Team n

omit [Fintype P] in
/-- Through the complete nested tree, the conditioned specialized tags on every
actual stored history obey the very `F.replayRecords` payload at that history. -/
theorem replay_payloadBound (n : ℕ) (hn : n ≤ S.rounds) (flat : Fin (S.fanIn^n) → A 0)
    (tags : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (r : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, PayloadBound (tags i).tags (r i).payload) (q : F.FlatHist n hn flat) :
    PayloadBound (Replay.publicReplay F.system (fun j a => (view j a).pack.layout)
      (DenseReplay.move F y hy pos (storage save)) n hn _ (Replay.flatInputs _ n flat tags) q).tags
      (F.replayRecords save n hn flat r q).payload := by
  induction n with
  | zero => exact old 0
  | succ n ih =>
    let hj := Nat.lt_of_succ_le hn
    let sub (j : Fin S.fanIn) (x : Fin (S.fanIn^n)) := flat (copyIndex S.fanIn n (j,x))
    let c (j : Fin S.fanIn) := (F.system.layer n).state
      ((F.system.histories n hj.le (leavesEquiv S.fanIn _ n (sub j))).term (q.1 j))
    let tr (j : Fin S.fanIn) := Replay.publicReplay F.system (fun l a => (view l a).pack.layout)
      (DenseReplay.move F y hy pos (storage save)) n hj.le _
      (Replay.flatInputs _ n (sub j) (fun x => tags (copyIndex S.fanIn n (j,x)))) (q.1 j)
    let recs (j : Fin S.fanIn) := F.replayRecords save n hj.le (sub j) (fun x => r (copyIndex S.fanIn n (j,x))) (q.1 j)
    have bounds (j) : PayloadBound (tr j).tags (recs j).payload :=
      ih hj.le (sub j) (fun x => tags (copyIndex S.fanIn n (j,x))) (fun x => r (copyIndex S.fanIn n (j,x)))
        (fun x => old _) (q.1 j)
    exact move_payloadBound (F := F) save y hy pos hj c tr recs q.2 bounds

variable {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- Flattening the external port labels does not alter the scalar counts at an
internal site. The attained specialized site term is charged to its own stored
record map from the enriched program. -/
theorem term_payloadBound (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)
    (r : ∀ i, RecordData (input i).layout) (old : ∀ i, PayloadBound (t i).tags (r i).payload)
    (q : F.Hist run.flat) :
    PayloadBound (term run save y hy pos t q).tags (run.recordFields r save q).payload := by
  have result := replay_payloadBound save y hy pos S.rounds le_rfl run.flat (fun i => installed run i (t i))
    (fun i => (run.initialSites i).installedData (run.inputFields r i)) (fun i => installed_payloadBound run r i (t i) (old i)) q
  exact fun v z x g => result v z _ g

end Diagonal.CellEntries.EnrichedSiteReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRetainedFields.lean
section

/-! # Original box data at its retained site in the selected sorted history

The two record fields on an old vertex are inherited exactly. This follows
the same successive site embeddings that identify an original processor box
at the terminal public tile. Newly created histogram vertices do not alter
the descriptor or payload of any of these retained boxes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing CellEntries
open PackedHistoryCircuit.Normalized
open scoped Classical
attribute [local instance] portFintype

section Abstract

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m}

/-- The old descriptor and private payload at a particular site. -/
def boxFields {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (data : RecordData N) (v : N.Site) : ℕ × ℕ := (data.prior v,data.payload v)

omit [NeZero D] [Fintype P] [Field K] in
private theorem afterSave {d rows : ℕ} (result dst : PlacedPack D P bits K I d)
    (number : result.pack.layout.Edge ↪ Fin rows) (eq : dst = result.dense number)
    (data : RecordData (result.dense number).pack.layout) (v : result.pack.layout.Site) :
    let saved : Storage result.pack.layout dst.pack.layout := by rw [eq]; exact Storage.dense _ number
    boxFields (transferData eq.symm data) (saved.site v) = boxFields data v := by
  subst dst
  rfl

variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
variable {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
variable (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (names : F.SaveNames)

omit [Fintype P] in
set_option maxHeartbeats 1200000 in
/-- A retained site of any child carries both of its original fields after
the incoming sort, histogram replacement, and outgoing sort. -/
theorem saveFields (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (fields : ∀ j, RecordData (view i.val (c j)).pack.layout) (j : Fin k) (v : (view i.val (c j)).pack.layout.Site) :
    boxFields (F.saveData names i c q fields)
      ((namesStorage F names i c q).site ((normalizedStage e (F.stage i c) q).site ⟨j,v⟩)) = boxFields (fields j) v := by
  let s := F.stage i c
  let y := s.result e q
  let r : RecordData (y.dense (names.number i c q)).pack.layout :=
    ⟨s.resultPrior e q (fun j => (fields j).prior),s.resultPayload e q (fun j => (fields j).payload)⟩
  exact afterSave y (view (i.val+1) (F.advance i c q)) _ (names.stored i c q) r
    ((normalizedStage e s q).site ⟨j,v⟩)

omit [Fintype P] in
set_option maxHeartbeats 1500000 in
/-- The retained field pair at every nested original vertex, traced through
the same concrete sorted choices as the terminal tensor. -/
theorem nestedFields (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout) (q : F.FlatHist n hn flat)
    (v : (parallelLeaves (fun x => (view 0 x).pack) n (leavesEquiv k (A 0) n flat)).layout.Site) :
    let z := originalNames (fun x => (view 0 x).pack) n flat v
    boxFields (F.replayRecords names n hn flat fields q)
      ((normalizedAncestry F (namesStorage F names) n hn (leavesEquiv k (A 0) n flat) q).site v) =
      boxFields (fields z.1) z.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases v with ⟨j,v⟩
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let data (j : Fin k) := fun x => fields (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := F.replayRecords names n (by omega) (sub j) (data j) (q.1 j)
    let h := normalizedAncestry F (namesStorage F names) n (by omega) (leavesEquiv k _ n (sub j)) (q.1 j)
    exact (saveFields F names i c q.2 r j (h.site v)).trans (ih (by omega) (sub j) (data j) (q.1 j) v)

omit [Fintype P] in
set_option maxHeartbeats 1500000 in
/-- On the native terminal histogram the fields at the original row-major
leaf host agree exactly with the incoming original fields. -/
theorem flatFields (flat : Fin (k^b) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (q : F.Hist flat) (i : Fin (k^b)) (v : (view 0 (flat i)).pack.layout.Site) :
    boxFields (F.replayRecords names b le_rfl flat fields q)
      ((normalizedHosts F (namesStorage F names) flat q).site ⟨i,v⟩) = boxFields (fields i) v := by
  let order := originalNames (fun x => (view 0 x).pack) b flat
  let z : (parallelPacks fun i => (view 0 (flat i)).pack).layout.Site := ⟨i,v⟩
  have he := nestedFields F names b le_rfl flat fields q (order.symm z)
  change _ = boxFields (fields (order (order.symm z)).1) (order (order.symm z)).2 at he
  rw [order.apply_symm_apply] at he
  exact he

omit [NeZero D] [Fintype P] [Field K] in
private theorem atPackEq {p y : Pack D P bits K} (eq : p = y) (data : RecordData p.layout)
    (v : p.layout.Site) :
    boxFields (cast (congrArg (fun z => RecordData z.layout) eq) data)
      ((Retains.ofEq (congrArg Pack.layout eq)).site v) = boxFields data v := by cases eq; rfl

omit [NeZero D] [Fintype P] [Field K] in
private theorem atPlacedEq {d : ℕ} {p y : PlacedPack D P bits K I d} (eq : p = y)
    (data : RecordData p.pack.layout) (v : p.pack.layout.Site) :
    boxFields (cast (congrArg (fun z => RecordData z.pack.layout) eq) data)
      ((Retains.ofEq (congrArg (fun z => z.pack.layout) eq)).site v) = boxFields data v := by cases eq; rfl

end Abstract

variable {D m d : ℕ} [NeZero D] {K P : Type} [Field K] {bits : P → ℕ} {e : PaidIdentity K D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type*}
variable {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view) (names : F.SaveNames)
variable {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
variable (flat : Fin (S.fanIn^S.rounds) → A 0) (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
variable (original : ∀ i, (initial i).pack = input i) (fields : ∀ i, RecordData (input i).layout)

/-- The original pair of fields at a retained vertex is preserved by the
particular geodesic subdivision installed at this public leaf. -/
theorem installedFields (i : Fin (S.fanIn^S.rounds)) (v : (input i).layout.Site) :
    let data := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) (original i).symm) (fields i)
    boxFields ((initial i).installedData data) ((enrichedInstalledHosts flat initial original i).site v) =
      boxFields (fields i) v := by
  let f := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) (original i).symm) (fields i)
  let orig := Retains.ofEq (congrArg Pack.layout (original i).symm)
  let r := (initial i).routes
  let stored : RecordData (r.initialPlacedPack S.radius_pos).pack.layout :=
    ⟨Sum.elim f.prior (fun _ => 0),Sum.elim f.payload (fun _ => 0)⟩
  exact (atPlacedEq (initial i).realizes.symm stored (Sum.inl (orig.site v))).trans
    (atPackEq (original i).symm (fields i) v)

set_option maxHeartbeats 1000000 in
/-- Every original bottom-site descriptor and payload reaches its real
retained host in the normalized histogram, even when the state carries
additional private-box metadata and public circuit words. -/
theorem originalFields (q : F.Hist flat) (i : Fin (S.fanIn^S.rounds)) (v : (input i).layout.Site) :
    let data (i) := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) (original i).symm) (fields i)
    boxFields (F.siteRecords names flat initial data q) ((enrichedHistoryHosts F flat initial original names q).site ⟨i,v⟩) =
      boxFields (fields i) v := by
  let data (i) := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) (original i).symm) (fields i)
  let root := (enrichedInstalledHosts flat initial original i).site v
  exact (flatFields F names flat (fun j => (initial j).installedData (data j)) q i root).trans
    (installedFields flat initial original fields i v)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

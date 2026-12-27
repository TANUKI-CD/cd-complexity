-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalSignedSharedCandidate
import OAI.Computability.BorderVNP.DiagonalJointPublishedPinWriter
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerTask
import OAI.Computability.BorderVNP.CubeLabelNetworkRun
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
import OAI.Computability.BorderVNP.DiagonalAdmittedSourceCuts
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalSignedCandidateSite.lean
section

/-! # Bare-header signed sites and the common physical frame of an admitted declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

/-- The public information of an individual physical team on one bare header.
The retained row image, raw guard, and both executions refer to this same pin.
An admitted declaration can therefore be replayed before a joint-preparation
tuple has been selected. -/
structure CandidateSite {w R X : ℕ} (ar : CubeArena.Layout) (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (word : Broadcast ar.n ar.header.d ar.header.cap) (owner : ℕ → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (frame receivingBase : ℕ) (pins : Pins.Layout) (fields : Pins.ProcessorFields pins) (f : BroadcastFrame)
    (guess : ℕ → Bool) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (mem : Memory w)
    {I : Type*} [Fintype I] (host : I → Fin ar.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {D₀ : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network D₀ P bits) (cell : N.Site → Fin ar.cells)
    (recv : A → Fin ar.cells) (amount : A → ℕ) where
  /-- Epoch and private placement on the actual chosen pin memory. -/
  epoch : Returns epochPlacement pub mac reg mem
  /-- Next header and seven-word demand-directory publication. -/
  published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2
  /-- RAM among the two native passes, before the public table is written. -/
  middle : Memory w
  epochMemory : epoch.val.2.2=middle
  actual : published.val.2.2=Directory.ISA.publish middle (pub 0).val receivingBase (D.directory pp lp)
  empty : epoch.val.1.flatMap TeamRAM.Event.choices=[]
  /-- Cost at the pinned entry, including its returned boot and pin. -/
  used : ℕ
  /-- Measured cost of the complete frozen geometry interpreter. -/
  profileCost : ℕ
  cost : used+traceCost epoch.val.1+traceCost published.val.1 ≤ profileCost+deliveryScanTicks D.entries D.teams D.sites
  origin : (pub 0).val=frame
  sources : ProfileRouteInputs fields f pub guess published.val.2.2
  fieldLength : fields.header.length=(pub 0).val
  pointers : ∀ count, TablePointers (ar.table frame count) (readings published.val.2.2)
  space : f.Fits w (pub 0).val
  /-- The occupied rows use the common actual keys, including live zero-width entries. -/
  placement : SlottedWriter ar D pp lp pins pub middle receivingBase host key sizes
  /-- Prior machine fields and budget of this site's physical frame. -/
  old : Fin 81 → Word w
  /-- Beginning of the geometry's scratch region. -/
  fresh : ℕ
  /-- Actual number of native gates in the profile. -/
  gates : ℕ
  /-- Actual geometry output count. -/
  outputs : ℕ
  /-- Number of bits in each emitted field. -/
  width : ℕ
  /-- Offset of the striped input. -/
  off : ℕ
  /-- Length of the striped input. -/
  ell : ℕ
  /-- Base of the signed physical controls. -/
  control : ℕ
  /-- Copied geometry history. -/
  profile : List Bool
  /-- Copied report claims of the selected header. -/
  claims : List (List Bool)
  /-- Trailing header padding length. -/
  pad : ℕ
  input : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=middle) (base:=receivingBase)
    f old fresh gates outputs width off ell control profile claims pad word R X
  rows : PublishedRowPlacement N cell recv amount (pub 0).val published.val.2.2
  /-- Registers at the end of geometry, before private placements. -/
  geometryRegs : Bank w
  /-- The terminal frozen geometry's actual RAM. -/
  geometry : Memory w
  /-- The chronological return of the two publication passes on the terminal frozen memory. -/
  scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac geometryRegs geometry
  scanState : scan.val.2=published.val.2
  scanCost : traceCost scan.val.1≤deliveryScanTicks D.entries D.teams D.sites
  dimensions : let l := LabelIndex.layout frame (readings published.val.2.2)
    l.cells=ar.cells ∧ l.cableCount=ar.cables ∧ l.deliveryCount=(D.directory pp lp).length ∧ l.labels=ar.alphabet
  /-- The real native scheduler of this admitted declaration at this own team. -/
  receipt : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac published.val.2.1 published.val.2.2

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube Physical Tally JointHeader PackedHistoryCircuit LocalRow Crossing

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (len : header.length=skeleton.header)
    (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (group : Fin ar.header.d → Fin (R+1))
    (word : Broadcast ar.n ar.header.d ar.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)

local_atom "X" => HeaderExterior skeleton header
local_atom "decl" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

include len in
/-- Choose the checked header's layout from its bare physical sites. Every exterior
and team is represented by a site at the actual epoch and directory memories,
independently of whether a joint-preparation prefix has previously been supplied.
All public data and paid report inputs on those sites remain accessible after relayout. -/
theorem signed_candidate_frame {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    {I : Type*} [Fintype I] (host : I → Fin ar.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {D₀ : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network D₀ P bits) (cell : N.Site → Fin ar.cells)
    (recv : A → Fin ar.cells) (amount : A → ℕ)
    (site : ∀ (x : X) u, SignedPrep.CandidateSite («X»:=TeamScales.exterior ξ r scale) ar D pp lp word owner decl group
      frame receivingBase (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u) (reg x u) (mem x u)
      host key sizes N cell recv amount)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count≤ar.header.header)
    (copied : ∀ x : X,ReturnedHeaders G pin x.val skeleton w) (x₀ : X)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headRoom : (skeleton.header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (valid : declarationInRange word) :
    ∃ (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header),
      let back := (HeaderExterior.changeLayout skeleton wire same header).symm
      let W := fun (x : HeaderExterior wire header) u => (site (back x) u).receipt
      ∃ F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back),
        PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
          (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
          (fun x u => (site (back x) u).published) (fun x u => (W x u).endReg)
          (fun x u => (W x u).out) (fun x u => (W x u).events) (fun x u => (W x u).history) F := by
  let first := site x₀ 0
  exact signed_shared_candidate G skeleton header len ar D pp lp pin guess dst ib hb sb frame owner group word pub mac reg mem
    (fun x u => (site x u).epoch) (fun x u => (site x u).published) (fun x u => (site x u).receipt)
    (fun x u => (site x u).empty) fit (fun x u => (site x u).origin) (fun x u => (site x u).pointers _)
    (fun x u => (site x u).sources) (fun x u => (site x u).fieldLength.le.trans_eq (site x u).origin)
    subRoom (fun x u => (site x u).space) copied x₀ host key sizes first.middle receivingBase first.placement
    first.actual processors literal teams literalRoom headRoom first.old first.fresh first.gates first.outputs
    first.width first.off first.ell first.control first.profile first.claims first.pad first.input valid

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedCandidateSiteSelection.lean
section

/-! # Choosing a real signed candidate site while retaining the deployed words and geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

variable {w R X : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

local_atom "Site₀" => CandidateSite (X:=X) ar D pp lp word owner decl group
  frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount

/-- The selected site's public operands are the ones of the deployed machine.
The pre-epoch state and charged cost are those of the named frozen geometry
return; its complete packet data can be used on exactly these registers and RAM. -/
structure CandidateSite.OnReturn (chosen : CandidateSite (X:=X) ar D pp lp word owner decl group
    frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (preRegs : Bank w) (preMem : Memory w) (used charged : ℕ) : Prop where
  oldWords : chosen.old=old
  first : chosen.fresh=fresh
  gateCount : chosen.gates=gates
  outputCount : chosen.outputs=outputs
  fieldWidth : chosen.width=width
  stripeOffset : chosen.off=off
  stripeLength : chosen.ell=ell
  controlBase : chosen.control=controls
  copiedProfile : chosen.profile=profile
  copiedClaims : chosen.claims=claims
  padding : chosen.pad=pad
  geometryRegs : chosen.geometryRegs=preRegs
  geometryMemory : chosen.geometry=preMem
  pinCost : chosen.used=used
  geometryCost : chosen.profileCost=charged

/-- Recover the signed raw guard on the original placement arrays read from
the middle RAM. Only occupied original and live keys enter the decoded table. -/
theorem CandidateSite.original_input (chosen : Site₀) {privatePairs livePairs : ℕ → ℕ × ℕ}
    (physical : SlottedWriter ar D privatePairs livePairs pins pub chosen.middle base host key sizes)
    (reference : Directory.BankPlacement D pp lp I host key sizes)
    (keys : ∀ k, physical.placement.key k=reference.key k) :
    PinnedRawInput (ar:=ar) (D:=D) (pp:=privatePairs) (lp:=livePairs) (pub:=pub) (slotted:=chosen.middle) (base:=base)
      f chosen.old chosen.fresh chosen.gates chosen.outputs chosen.width chosen.off chosen.ell chosen.control
      chosen.profile chosen.claims chosen.pad word R X :=
  chosen.input.commonPlacement (physical.placement.directory_eq reference keys physical.destinations).symm

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

/-- Retain one specific bare pin and its originating frozen profile, selecting
the directory/epoch returns from the real standalone scan. The input is the
public return of the deployed raw writer before it tests the stated eligibility. -/
theorem CandidateSite.of_checked_scan (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (preRegs : Bank w) (preMem : Memory w) (used charged : ℕ)
    (origin : (pub 0).val=frame) (space : f.Fits w (pub 0).val) {allowed : Prop}
    (valid : declarationInRange word) (eligible : allowed)
    (returned : ∃ (epoch : Returns epochPlacement pub mac reg mem)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) (mid : Memory w)
      (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac preRegs preMem),
      let l := LabelIndex.layout frame (readings scan.val.2.2)
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid (pub 0).val base (D.directory pp lp) ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1≤charged+deliveryScanTicks D.entries D.teams D.sites ∧
      scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks D.entries D.teams D.sites ∧
      ProfileRouteInputs fields f pub guess published.val.2.2 ∧ fields.header.length=(pub 0).val ∧
      (∀ count,TablePointers (ar.table frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar D pp lp pins pub mid base host key sizes) ∧
      PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=mid) (base:=base)
        f old fresh gates outputs width off ell controls profile claims pad word R X ∧
      PublishedRowPlacement N cell recv amount (pub 0).val scan.val.2.2 ∧
      (declarationInRange word → allowed → Nonempty (HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac
        scan.val.2.1 scan.val.2.2)) ∧
      l.cells=ar.cells ∧ l.cableCount=ar.cables ∧ l.deliveryCount=(D.directory pp lp).length ∧ l.labels=ar.alphabet) :
    ∃ site : Site₀, site.OnReturn old fresh gates outputs width off ell controls profile claims pad preRegs preMem used charged := by
  obtain ⟨e,p,mid,scan,first,last,empty,paid,same,scanCost,source,len,points,⟨placement⟩,raw,rows,make,dims⟩ := returned
  obtain ⟨W⟩ := make valid eligible
  have image := congrArg Prod.snd same
  rw [image] at rows dims
  rw [same] at W
  exact ⟨{ epoch := e
           published := p
           middle := mid
           epochMemory := first
           actual := last
           empty := empty
           used := used
           profileCost := charged
           cost := paid
           origin := origin
           sources := source
           fieldLength := len
           pointers := points
           space := space
           placement := placement
           old := old
           fresh := fresh
           gates := gates
           outputs := outputs
           width := width
           off := off
           ell := ell
           control := controls
           profile := profile
           claims := claims
           pad := pad
           input := raw
           rows := rows
           geometryRegs := preRegs
           geometry := preMem
           scan := scan
           scanState := same
           scanCost := scanCost
           dimensions := dims
           receipt := W }, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedSelectedCandidates.lean
section

/-! # The all-exterior frame from the frozen profile of an eligible signed candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube Physical Tally JointHeader PackedHistoryCircuit LocalRow Crossing

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (len : header.length=skeleton.header)
    (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (group : Fin ar.header.d → Fin (R+1))
    (word : Broadcast ar.n ar.header.d ar.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)

local_atom "X" => HeaderExterior skeleton header
local_atom "decl" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

include len in
/-- Assemble the inverse on an admitted broadcast before choosing any joint preparation. The
per-pin predicates retain the complete source geometry and literal words of the original
return. A zero-payload physical exterior supplies the calibration reference. -/
theorem signed_selected_candidates {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    {I : Type*} [Fintype I] (host : I → Fin ar.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {D₀ : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network D₀ P bits) (cell : N.Site → Fin ar.cells)
    (recv : A → Fin ar.cells) (amount : A → ℕ)
    (P₀ : (x : X) → (u : Fin (R+1)) → SignedPrep.CandidateSite («X»:=TeamScales.exterior ξ r scale) ar D pp lp word owner decl group
      frame receivingBase (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u) (reg x u) (mem x u)
      host key sizes N cell recv amount → Prop)
    (perPin : ∀ (x : X) u, ∃ s, P₀ x u s)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count≤ar.header.header)
    (copied : ∀ x : X,ReturnedHeaders G pin x.val skeleton w)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headRoom : (skeleton.header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (valid : declarationInRange word) :
    ∃ site : ∀ (x : X) (u : Fin (R+1)), SignedPrep.CandidateSite («X»:=TeamScales.exterior ξ r scale) ar D pp lp word owner decl group
      frame receivingBase (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u) (reg x u) (mem x u)
      host key sizes N cell recv amount,
      (∀ x u,P₀ x u (site x u)) ∧
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header),
      let back := (HeaderExterior.changeLayout skeleton wire same header).symm
      let W := fun (x : HeaderExterior wire header) u => (site (back x) u).receipt
      ∃ F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back),
        PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
          (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
          (fun x u => (site (back x) u).published) (fun x u => (W x u).endReg)
          (fun x u => (W x u).out) (fun x u => (W x u).events) (fun x u => (W x u).history) F := by
  choose site physical using perPin
  let x₀ : X := ⟨JointHeader.exterior skeleton header len (fun _ _ _ => false),
    fun block => JointHeader.observed_exterior skeleton header len _ block⟩
  exact ⟨site,physical,signed_candidate_frame G skeleton header len ar D pp lp pin guess dst ib hb sb frame
    receivingBase owner group word pub mac reg mem fit host key sizes N cell recv amount site subRoom copied x₀
    processors literal teams literalRoom headRoom valid⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedCandidateCubeWords.lean
section

/-! # The field operands at a candidate's actual returned writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally TeamContraction JointHeader
open PackedHistoryCircuit Packing Packing.Directory LocalRow Transmission Crossing

variable {w R X : ℕ} (task : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    (raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
local_atom "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (raw.2 p j))
variable {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)}
    {frame receiving : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network dim P bits} {cell : N.Site → Fin task.cube.cells}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}

set_option maxHeartbeats 1500000 in
/-- The candidate's own label run, field installer words and private report
pointers are read from the selected public writer at this exact exterior. -/
theorem CandidateSite.signed_witness_words
    (site : CandidateSite (X:=X) task.cube D pp lp raw owner decl group frame receiving
      pins fields f guess pub mac reg mem host key sizes N cell recv amount)
    (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ)
    (signed : site.old=routingExtension (task.extension pinned f.team subtotal old) D origin edges cells)
    (range : declarationInRange raw) (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w)
    (descriptors : task.after.descriptors<2^w) (params : task.p.parameters<2^w) (src : ℕ → ℕ)
    (image : src=readings site.receipt.history.sharedInput) :
    let W := site.receipt.history
    SharedCubeWords task decl group f.team (readings pub) src (D.directory pp lp).length ∧
    NativeEntry task.cube frame site.control decl.1 R
      (powerHeaderImage task.cube f.dst (readings site.receipt.labeling.val.2.2))
      (readings site.published.val.2.2) (readings W.dataInput) ∧
    readings W.dataInput (frame+44)=task.after.descriptors ∧ readings W.dataInput (frame+81)=task.cube.stop ∧
      readings W.dataInput (frame+95)=task.p.parameters := by
  intro W
  have boot := site.input
  rw [signed] at boot
  have native := site.receipt.native_entry task site.placement f old origin edges cells pinned subtotal site.fresh
    site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot
  have words := site.receipt.report_input_words task f old origin edges cells pinned subtotal site.fresh site.gates
    site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot descriptors params
  rw [site.origin] at native words
  exact ⟨site.receipt.shared_cube_words task site.placement f old origin edges cells pinned subtotal site.fresh site.gates
      site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot range axes space image,
    native,words⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateLibraryReturn.lean
section

/-! # Retaining a candidate's actual return at the installed instruction library -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

variable {w R X : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

local_atom "Site₀" => CandidateSite (X:=X) ar D pp lp word owner decl group
  frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount

/-- Changing the name of the installed native library preserves both the writer's
RAM return and the physical observations of the same trace. -/
theorem CandidateSite.reindex_library_return {installed : TeamOpcode.Macros w 8}
    (same : mac=installed)
    {T : Type*} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls : ℕ}
    {profile : List Bool} {claims : List (List Bool)} {pad used : ℕ}
    {preRegs : T → Bank w} {preMem : T → Memory w} {charged : T → ℕ} {physical : T → Prop}
    (received : ∃ (t : T) (s : Site₀), s.OnReturn old fresh gates outputs width off ell controls profile claims
      pad (preRegs t) (preMem t) used (charged t) ∧ physical t) :
    ∃ (t : T) (s : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      pub installed reg mem host key sizes N cell recv amount), s.OnReturn old fresh gates outputs width off ell
        controls profile claims pad (preRegs t) (preMem t) used (charged t) ∧ physical t := by
  cases same
  exact received

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateLayoutReturn.lean
section

/-! # Reading a returned native site at an equal calibrated cube layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

variable {w R X : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

local_atom "Site₀" => CandidateSite (X:=X) ar D pp lp word owner decl group
  frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount

/-- Transport the actual site and its measured return before the common frame is
selected. The observed RAM, chronological trace and accompanying statement remain
indexed by the original physical return. -/
theorem CandidateSite.reindex_return (br : CubeArena.Layout) (layout : ar=br)
    {T : Type*} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls : ℕ}
    {profile : List Bool} {claims : List (List Bool)} {pad used : ℕ} {preRegs : T → Bank w} {preMem : T → Memory w}
    {charged : T → ℕ} {physical : T → Prop}
    (received : ∃ (t : T) (s : Site₀), s.OnReturn old fresh gates outputs width off ell controls profile claims
      pad (preRegs t) (preMem t) used (charged t) ∧ physical t) :
    ∃ (t : T) (s : CandidateSite (X:=X) br D pp lp
      (cast (congrArg (fun a : CubeArena.Layout => Broadcast a.n a.header.d a.header.cap) layout) word) owner
      (cast (congrArg (fun a : CubeArena.Layout => LengthDeclaration a.n a.header.d) layout) decl)
      (cast (congrArg (fun a : CubeArena.Layout => Fin a.header.d → Fin (R+1)) layout) group)
      frame base pins fields f guess pub mac reg mem
      (cast (congrArg (fun a : CubeArena.Layout => I → Fin a.cells) layout) host) key sizes N
      (cast (congrArg (fun a : CubeArena.Layout => N.Site → Fin a.cells) layout) cell)
      (cast (congrArg (fun a : CubeArena.Layout => A → Fin a.cells) layout) recv) amount),
      s.OnReturn old fresh gates outputs width off ell controls profile claims
        pad (preRegs t) (preMem t) used (charged t) ∧ physical t := by
  cases layout
  exact received

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateFieldReturn.lean
section

/-! # Retaining a candidate's actual return at its physical processor fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

variable {w R X : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

local_atom "Site₀" => CandidateSite (X:=X) ar D pp lp word owner decl group
  frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount

/-- The pin return's equality of layouts and heterogeneous equality of
processor fields put the candidate on the physical wiring. The witness carries
the registers, memory and observation of the original return. -/
theorem CandidateSite.reindex_fields_return
    {actualPins : Pins.Layout} (actualFields : Pins.ProcessorFields actualPins)
    (shape : pins=actualPins) (same : HEq fields actualFields)
    {T : Type*} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls : ℕ}
    {profile : List Bool} {claims : List (List Bool)} {pad used : ℕ}
    {preRegs : T → Bank w} {preMem : T → Memory w} {charged : T → ℕ} {physical : T → Prop}
    (received : ∃ (t : T) (s : Site₀), s.OnReturn old fresh gates outputs width off ell controls profile claims
      pad (preRegs t) (preMem t) used (charged t) ∧ physical t) :
    ∃ (t : T) (s : CandidateSite (X:=X) ar D pp lp word owner decl group frame base actualPins actualFields
      f guess pub mac reg mem host key sizes N cell recv amount), s.OnReturn old fresh gates outputs width off ell
        controls profile claims pad (preRegs t) (preMem t) used (charged t) ∧ physical t := by
  cases shape
  obtain rfl := eq_of_heq same
  exact received

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRestoredPinStates.lean
section

/-! # The native state shared by a published pin and its returning site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta PackedHistoryCircuit RoutingISA RoutingISA.Evaluator SignedPrep
open TeamContraction.ProcessorSlots

/-- Equalities from the physical publication to the state on which its registered site starts. -/
structure RestoredPinEvidence where
  /-- The installed instruction libraries coincide. -/
  macros : Expr
  /-- The register bank is the register projection of the same pin return. -/
  registers : Expr
  /-- The memory is the memory projection of the same pin return. -/
  memory : Expr

private def pinParameters (proof : Expr) (record : Name) : MetaM (NameMap Expr) := do
  let some instanceType ← whnfUntil (← inferType proof) record |
    throwError "expected an original {record}"
  let mut signature := (← getConstInfo record).type
  let mut fields := {}
  for value in instanceType.getAppArgs do
    fields := fields.insert signature.bindingName! value
    signature := signature.bindingBody!
  return fields

private def parameter (fields : NameMap Expr) (name : Name) : MetaM Expr := do
  let some value := fields.find? name | throwError "missing original pin coordinate {name}"
  return value

private def projectedData (record accessor : Name) (index : Nat) (field : Expr) : MetaM Expr := do
  if field.isAppOf accessor then
    return field.getAppArgs.back!
  if let .proj parent position value := field then
    if parent == record && position == index then return value
  throwError "expected the native projection {accessor}"

/-- Read the pointed equivalence from the register bank of the pin return:
the trace and state are paired, and the state consists of registers and memory. -/
private def pointedPins (registers : Expr) : MetaM (Expr × Expr) := do
  let pair ← projectedData ``Prod ``Prod.fst 0 registers
  let path ← projectedData ``Prod ``Prod.snd 1 pair
  let app ← projectedData ``Subtype ``Subtype.val 0 path
  unless app.isAppOfArity ``DFunLike.coe 6 do
    throwError "expected the actual application of the native pin equivalence"
  return (app.getAppArgs[4]!, app.getAppArgs[5]!)

private def stateProjection (pins guess : Expr) (index : Nat) : Expr :=
  let path := mkApp (mkProj ``Equiv 0 pins) guess
  mkProj ``Prod index (mkProj ``Prod 1 (mkProj ``Subtype 0 path))

private def sameProjection (published registered : Expr) : MetaM Expr := do
  unless (← isDefEq published registered) do throwError "different native pin endpoints"
  mkExpectedTypeHint (← mkEqRefl published) (← mkEq published registered)

private def stateEquality (oldPins newPins samePins guess : Expr) (index : Nat)
    (physical registered : Expr) : MetaM Expr := do
  let read ← withLocalDeclD `pins (← inferType oldPins) fun e =>
    mkLambdaFVars #[e] (stateProjection e guess index)
  let original ← sameProjection physical (stateProjection oldPins guess index)
  let actual ← sameProjection (stateProjection newPins guess index) registered
  mkEqTrans original (← mkEqTrans (← mkCongrArg read samePins) actual)

/-- Recover the actual installed-library equality and both state coordinates at a
published native return. The two pin equivalences are compared before applying
them to the common guess, keeping the large dependent return type abstract. -/
def restoredPinEvidence (site published : Expr) : MetaM RestoredPinEvidence := do
  let atSite ← pinParameters site ``CandidateSite
  let atPin ← pinParameters published ``PublishedPin
  let siteRegisters ← parameter atSite `reg
  let pinRegisters ← parameter atPin `postPin
  let (oldPins, guess) ← pointedPins pinRegisters
  let (newPins, given) ← pointedPins siteRegisters
  unless (← isDefEq guess given) do throwError "the registered site has a different pin guess"
  let samePins ← sameProjection oldPins newPins
  let registers ← stateEquality oldPins newPins samePins guess 0 pinRegisters siteRegisters
  let memory ← stateEquality oldPins newPins samePins guess 1
    (← parameter atPin `pinMem) (← parameter atSite `mem)
  unless newPins.isAppOf ``BootedPinStart.pins do throwError "expected the booted site's own pin equivalence"
  let node := newPins.getAppArgs.back!
  let some boot ← whnfUntil (← inferType node) ``BootedPinStart |
    throwError "missing the boot of the returned site"
  let macros := mkAppN (← mkConstWithLevelParams ``BootedPinStart.installed_routines_at) (boot.getAppArgs.push node)
  let some eqn ← whnfUntil (← inferType macros) ``Eq | throwError "expected the installed library equality"
  unless (← isDefEq eqn.getAppArgs[1]! (← parameter atPin `mac)) &&
         (← isDefEq eqn.getAppArgs[2]! (← parameter atSite `mac)) do
    throwError "the native library does not match its registered boot"
  return ⟨macros, registers, memory⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateOriginalPublication.lean
section

/-! # The native placement recovered for any selected signed candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)

local_atom "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

/-- Recover the native (possibly noncanonical on unused table entries)
writer on the candidate's own chronological first two returns. -/
theorem PublishedPin.candidate_geometry
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost) :
    (pr).Image (readings site.geometry) dir.entries (readings site.middle) ∧
    (pr).Fits w (readings site.geometry) ∧
    Nonempty (SlottedWriter task.cube dir (Directory.ISA.placement (readings site.middle) (pr).raw)
      (Directory.ISA.placement (readings site.middle) (tabs).livePairs) (a.operands u slot packet).layout pub site.middle a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  have raw := PublishedPin.actual_slotted task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
    pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost sources site.epoch site.published
  obtain ⟨_,fit,placed,writer⟩ := raw
  exact ⟨by simpa only [site.epochMemory] using placed,fit,by simpa only [site.epochMemory] using writer⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateArgumentPublication.lean
section

/-! # The actual directory publication underlying a candidate's argument window -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)


variable {R X : ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guess : ℕ → Bool}
local_atom "regPP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local_atom "regLP" => NativeDemands.livePair N cell edgeID portID dir original live gap
variable {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {keys : I ↪ ℕ} {sizes : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir
      (NativeDemands.privatePair N cell edgeID portID dir original live gap)
      (NativeDemands.livePair N cell edgeID portID dir original live gap) word owner decl group a.frame a.next
      (a.operands u slot packet).layout fields f guess pub mac postPin pinMem host keys sizes N cell recv amount)
local_atom "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local_atom "actualPP" => ISA.placement (readings site.middle) (pr).raw
local_atom "actualLP" => ISA.placement (readings site.middle) (tabs).livePairs
local_atom "nativeHost" => Sum.elim
  (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)) (cell ∘ original)
local_atom "nativeKey" => numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID))
local_atom "nativeSizes" => Sum.elim
  (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description)

private theorem publication_congr {w : ℕ} (middle output : Memory w) (frame base : ℕ)
    {first second : List Directory.Row} (actual : output=ISA.publish middle frame base first)
    (same : first=second) : output=ISA.publish middle frame base second :=
  actual.trans (congrArg (ISA.publish middle frame base) same)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- On the candidate's actual epoch return, the canonical raw-row guard can be
read on the two physical placement tables. The writer that is about to run
starts at exactly the resulting native directory, with its real input and
output pointer. -/
theorem PublishedPin.candidate_argument_publication {s cuts ownerWidth fieldWidth : ℕ}
    {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (geometry : Fields s task.cube.cables p task.cube.cells cuts ownerWidth fieldWidth σ)
    (x : σ → Bool) (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID geometry x)
    (numbers : ∀ c, (geometry.cells c).val=c.val)
    (room : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^fieldWidth)
    (bounds : dir.DestinationBounds) (width : ∀ i,bits (live i)=dir.block)
    (image : Image geometry (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost) :
    let mid := site.middle
    let pp := actualPP
    let lp := actualLP
    (pr).Image (readings site.geometry) dir.entries (readings mid) ∧ (pr).Fits w (readings site.geometry) ∧
      Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub mid a.next nativeHost nativeKey nativeSizes) ∧
      SignedPrep.PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=mid) (base:=a.next)
        f site.old site.fresh site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad word R X ∧
      site.published.val.2.2=ISA.publish mid (pub 0).val a.next (dir.directory pp lp) ∧
      DataReady pub site.receipt.history.dataInput ∧
        (RoutingISA.Transmission.DataWriter.layout (readings pub) (readings site.receipt.history.dataInput)).output=task.cube.records := by
  intro mid pp lp
  obtain ⟨placed,fit,writer⟩ := PublishedPin.candidate_geometry task dir N cell edgeID portID original live
    a u slot packet origin gap f hdr fields pub mac v postPin pinMem site sources
  have stored := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID geometry x a.frame
    origin (readings site.geometry) (readings mid) net numbers room bounds width image placed fit
  have equalRows : dir.directory regPP regLP=dir.directory pp lp := stored
  exact ⟨placed,fit,writer,site.input.commonPlacement (pp':=pp) (lp':=lp) equalRows,
    publication_congr mid site.published.val.2.2 (pub 0).val a.next site.actual equalRows,
    site.receipt.done.emission.demand.ready,site.receipt.done.emission.demand.records⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateSlottedEntry.lean
section

/-! # The entered publication and native writer at a registered candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)

local_atom "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

/-- On a registered site's actual middle RAM the published state uses both
physical placement tables, and the native writer has those very same inputs. -/
theorem PublishedPin.candidate_writer_entry
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost) :
    let pp := Directory.ISA.placement (readings site.middle) (pr).raw
    let lp := Directory.ISA.placement (readings site.middle) (tabs).livePairs
    site.published.val.2.2 = Directory.ISA.publish site.middle a.frame a.next (dir.directory pp lp) ∧
    (pr).Fits w (readings site.geometry) ∧ (pr).Image (readings site.geometry) dir.entries (readings site.middle) ∧
    Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub site.middle a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  have raw := PublishedPin.actual_slotted task dir N cell edgeID portID original live a u slot packet origin gap f hdr
    fields pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost sources site.epoch site.published
  simpa only [site.epochMemory] using raw

end PackedHistoryCircuit

namespace Packing.RoutingOutputs

/-- The edge endpoints and cable words precede the geometry controls. -/
theorem cableEnd_of_controls {origin cables cells entries ports bound : ℕ}
    (fits : controlsBase origin cables cells entries ports + 37 ≤ bound) :
    origin + 5 * cables ≤ bound := by
  dsimp only [controlsBase, bases] at fits
  omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateSlottedFrame.lean
section

/-! # The actual public frame of a registered placement and writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)


variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

/-- At the registered public operand the original middle memory carries both
placement tables and the published writer. The startup frame read is retained
as an equality, so the physical layout is indexed by the exact public word. -/
theorem PublishedPin.candidate_writer_at_operand
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
    (frameAt : (pub 0).val = a.frame) :
    let layout := privateLayout (pub 0).val origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let pp := Directory.ISA.placement (readings site.middle) layout.raw
    let lp := Directory.ISA.placement (readings site.middle) (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    site.published.val.2.2 = Directory.ISA.publish site.middle (pub 0).val a.next (dir.directory pp lp) ∧
    layout.Fits w (readings site.geometry) ∧ layout.Image (readings site.geometry) dir.entries (readings site.middle) ∧
    Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub site.middle a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  simpa only [frameAt] using (PublishedPin.candidate_writer_entry site sources)

end PackedHistoryCircuit

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA CellMacro.Generator Packing.RoutingOutputs
open BorderVNP.TeamContraction

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {u : Fin (R+1)}
    (boot : BootedPinStart gen G pub reg args pin ext u)

/-- The original returned prefix reads the physical team's public operand function. -/
theorem start_public_words : boot.start.pub = pub u := rfl

/-- Transfer the actual startup address to word zero of this returned prefix. -/
theorem start_frame_of_public {frame : ℕ} (h : (pub u 0).val = frame) :
    (boot.start.pub 0).val = frame := h

/-- Read the routing header at word zero of this very returned prefix. -/
theorem start_routing_header {origin edges cells entries : ℕ} {mem : ℕ → ℕ}
    (h : Header (pub u 0).val origin edges cells entries mem) :
    Header (boot.start.pub 0).val origin edges cells entries mem := h

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateOriginalHostTables.lean
section

/-! # Host-source arguments on a returned processor's own published directory -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

variable {w R X : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

private theorem receipt_at_published {m m' : Memory w} {s : Bank w}
    (receipt : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac s m)
    (same : m=m') :
    ∃ issued : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac s m',
      issued.history.sharedInput=receipt.history.sharedInput := by
  subst m'
  exact ⟨receipt,rfl⟩

/-- On an attained site, the processor's source, slotted writer, raw header
input and issued writer all use its own native publication. The receipt at
that memory retains the complete shared input of the original writer. -/
theorem CandidateSite.onReturnHostInputs
    (site : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      pub mac reg mem host key sizes N cell recv amount)
    {old : Fin 81 → Word w} {fresh gates outputs width off ell controls : ℕ}
    {profile : List Bool} {claims : List (List Bool)} {padding : ℕ}
    {preRegs : Bank w} {preMem : Memory w} {used charged : ℕ}
    (attained : site.OnReturn old fresh gates outputs width off ell controls profile claims padding
      preRegs preMem used charged) :
    let published := Directory.ISA.publish site.middle (pub 0).val base (D.directory pp lp)
    ProfileRouteInputs fields f pub guess published ∧
      Nonempty (SlottedWriter ar D pp lp pins pub site.middle base host key sizes) ∧
      PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=site.middle) (base:=base)
        f old fresh gates outputs width off ell controls profile claims padding word R X ∧
      site.published.val.2.2=published ∧
      ∃ issued : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac site.published.val.2.1 published,
        issued.history.sharedInput=site.receipt.history.sharedInput := by
  intro published
  have raw := site.input
  rw [attained.oldWords,attained.first,attained.gateCount,attained.outputCount,attained.fieldWidth,attained.stripeOffset,
    attained.stripeLength,attained.controlBase,attained.copiedProfile,attained.copiedClaims,attained.padding] at raw
  have source := site.sources
  rw [site.actual] at source
  exact ⟨source,⟨site.placement⟩,raw,site.actual,receipt_at_published site.receipt site.actual⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidatePublicBank.lean
section

/-! # The same signed candidate under its observed public registers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

variable {w R X : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

/-- Express the returned candidate under the public words and macro table
recorded in the physical team's history. -/
noncomputable def CandidateSite.rebankPublic (s : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      pub mac reg mem host key sizes N cell recv amount) {front : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    (hpub : front=pub) (hmac : routines=mac) : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      front routines reg mem host key sizes N cell recv amount := by
  cases hpub
  cases hmac
  exact s

variable (s : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      pub mac reg mem host key sizes N cell recv amount) {front : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    (hpub : front=pub) (hmac : routines=mac)

/-- Reindexing a processor leaves all original and shared memory observations
available at their attained addresses. -/
theorem CandidateSite.rebankPublic_fields :
    let a := s.rebankPublic hpub hmac
    a.geometry=s.geometry ∧ a.middle=s.middle ∧ a.old=s.old ∧ a.control=s.control ∧
    a.receipt.history.dataInput=s.receipt.history.dataInput ∧
    a.receipt.history.sharedInput=s.receipt.history.sharedInput := by
  cases hpub
  cases hmac
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The original cost, geometry return, and all copied header fields still
belong to this processor after identifying its public registers. -/
theorem CandidateSite.rebankPublic_onReturn {old : Fin 81 → Word w} {fresh gates outputs width off ell controls : ℕ}
    {profile : List Bool} {claims : List (List Bool)} {pad : ℕ} {preRegs : Bank w} {preMem : Memory w}
    {used charged : ℕ} (attained : s.OnReturn old fresh gates outputs width off ell controls profile claims pad
      preRegs preMem used charged) :
    (s.rebankPublic hpub hmac).OnReturn old fresh gates outputs width off ell controls profile claims pad
      preRegs preMem used charged := by
  cases hpub
  cases hmac
  exact attained

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateFrameBuilders.lean
section

/-! # The observed report builders for one admitted broadcast's actual writer frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} [Fintype A] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d) (recv : A → Fin task.cube.cells) (amount : A → ℕ)

set_option quotPrecheck false
local_atom "ar" => task.cube
local_atom "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local_atom "grp" => declaredTeam ar decl label recv amount R
local_atom "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local_atom "count" => (D.directory pp lp).length
local_atom "total" => count+task.cube.header.d.choose 2
local_atom "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local_atom "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000 in
/-- The common-frame calibration and every required shared scanner word are
read from the selected candidate's own pinned history. The minimum follows
from its admitted broadcast. A single choice retains both the mathematical
row agreement and the actual scanner runs on every matching raw exterior. -/
theorem signedCandidateFrameBuilders
    (site : ∀ (x : X) u, CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount)
    (F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back))
    (proj : PreparationFrame.WriterProjection G wire ar D pp lp owner decl grp frame header pin guess dst ib hb sb
      (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
      (fun x u => (site (back x) u).published) (fun x u => (site (back x) u).receipt.endReg) (fun x u => (site (back x) u).receipt.out)
      (fun x u => (site (back x) u).receipt.events) (fun x u => (site (back x) u).receipt.history) F)
    (fixed : Block (R+1)) (template : Frame) (S : SourceReports ar own)
    (signed : ∀ (x : X) u, ∃ (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ),
      (site x u).old=routingExtension (task.extension pinned u.val subtotal old) D origin edges cells)
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R volume task.cube.header.blocks task.cube.b task.cube.K task.cube.h label recv amount word)
    (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w)
    (values : CubeConstants.valueBound task.id<2^w) (room : task.cube.ReplayRoom w frame)
    (copies : 1≤task.cube.K) (afterOwned : F.AfterOwned task fixed label recv amount template count S) :
    ∃ B : F.Builders fixed task.id own, F.SourceAgreement fixed S B ∧
      F.ObservedBuilders fixed task.id own template total B := by
  have shared (x : HeaderExterior wire header) (u : Fin (R+1)) :
      SharedCubeWords task decl F.group u.val (readings ((pub ∘ back) x u)) (F.source x u) count := by
    let z := site (back x) u
    obtain ⟨old,origin,edges,cells,pinned,subtotal,installed⟩ := signed (back x) u
    have boot := z.input
    rw [show z.old=routingExtension (task.extension pinned (BF u).team subtotal old) D origin edges cells from installed] at boot
    rw [proj.groupNumber]
    exact z.receipt.shared_cube_words task z.placement (BF u) old origin edges cells pinned subtotal z.fresh z.gates
      z.outputs z.width z.off z.ell z.control z.profile z.claims z.pad word z.actual boot valid axes space (proj.image x u)
  have least : (decl).1=firstMinimum (fun j => ∑ pair,(decl).2 pair j) := by
    apply Fin.ext
    simpa only [Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt valid.1,declaredMinimum] using allowed.1
  exact F.signedReportBuilders task fixed label recv amount template frame count S proj.shared proj.table
    (fun x u => (site (back x) u).origin) space values room shared proj.groupNumber least copies afterOwned

variable {α ξ : ℝ} {scale : ℕ}
local notation3 (prettyPrint := false) "siteAt(" x "," u ")" =>
  CandidateSite («X»:=TeamScales.exterior ξ r scale) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount

set_option maxHeartbeats 2600000 in
/-- From independently attained pin sites, select the common layout and
construct its observed signed builders for the admitted raw header. The
physical reports on that frame can refer to every site's retained evidence. -/
theorem signedAdmittedCandidate (len : header.length=skeleton.header)
    (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (P₀ : (x : X) → (u : Fin (R+1)) → siteAt(x,u) → Prop) (perPin : ∀ x u, ∃ z, P₀ x u z)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count≤task.cube.header.header)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val skeleton w)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α scale) (headRoom : (skeleton.header:ℝ)≤r*(scale:ℝ)^(24/25:ℝ))
    (fixed : Block (R+1)) (template : Frame) (S : SourceReports ar own)
    (signed : ∀ (x : X) (u : Fin (R+1)) (z : siteAt(x,u)), P₀ x u z →
      ∃ (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ),
        z.old=routingExtension (task.extension pinned u.val subtotal old) D origin edges cells)
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R (TeamScales.exterior ξ r scale) task.cube.header.blocks task.cube.b task.cube.K task.cube.h
      label recv amount word)
    (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w)
    (values : CubeConstants.valueBound task.id<2^w) (room : task.cube.ReplayRoom w frame) (copies : 1≤task.cube.K)
    (after : ∀ z : (x : X) → (u : Fin (R+1)) → siteAt(x,u), (∀ x u, P₀ x u (z x u)) →
      ∀ (wire₀ : WireLayout (R+1) r link) (h : wire₀.header=skeleton.header),
      let previous := (HeaderExterior.changeLayout skeleton wire₀ h header).symm
      ∀ F : PreparationFrame G wire₀ ar decl header pin (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous),
        PreparationFrame.WriterProjection G wire₀ ar D pp lp owner decl grp frame header pin guess dst ib hb sb
          (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous) (fun x u => (z (previous x) u).epoch)
          (fun x u => (z (previous x) u).published) (fun x u => (z (previous x) u).receipt.endReg)
          (fun x u => (z (previous x) u).receipt.out) (fun x u => (z (previous x) u).receipt.events)
          (fun x u => (z (previous x) u).receipt.history) F → F.AfterOwned task fixed label recv amount template count S) :
    ∃ (wire₀ : WireLayout (R+1) r link) (h : wire₀.header=skeleton.header),
      let previous := (HeaderExterior.changeLayout skeleton wire₀ h header).symm
      ∃ (F : PreparationFrame G wire₀ ar decl header pin (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous))
        (B : F.Builders fixed task.id own), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed task.id own template total B ∧
          ∃ z : (x : X) → (u : Fin (R+1)) → siteAt(x,u), (∀ x u, P₀ x u (z x u)) ∧
            PreparationFrame.WriterProjection G wire₀ ar D pp lp owner decl grp frame header pin guess dst ib hb sb
              (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous) (fun x u => (z (previous x) u).epoch)
              (fun x u => (z (previous x) u).published) (fun x u => (z (previous x) u).receipt.endReg)
              (fun x u => (z (previous x) u).receipt.out) (fun x u => (z (previous x) u).receipt.events)
              (fun x u => (z (previous x) u).receipt.history) F := by
  obtain ⟨z,paid,wire₀,h,F,proj⟩ := signed_selected_candidates G skeleton header len ar D pp lp pin guess dst ib hb sb
    frame receivingBase owner grp word pub mac reg mem fit host key sizes N cell recv amount P₀ perPin subRoom copied
    processors literal teams literalRoom headRoom valid
  obtain ⟨B,source,observed⟩ := signedCandidateFrameBuilders G skeleton header task D pp lp pin guess dst ib hb sb frame
    receivingBase owner word pub mac reg mem host key sizes N cell label recv amount wire₀ h z F proj fixed template S
    (fun x u => signed x u (z x u) (paid x u)) valid allowed axes space values room copies (after z paid wire₀ h F proj)
  exact ⟨wire₀,h,F,B,source,observed,z,paid,proj⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateSignedBootReadback.lean
section

/-! # The signed lookup and actual copied subtotal at the declared candidate writer -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.SignedTaskArena
open VPVNP.BurstRAM TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader Packing
open PackedHistoryCircuit RoutingISA.LocalRow

/-- The published boot fields and copied header suffice for the subtotal reader at
this memory. They need no copy of unrelated bootstrap registers. -/
theorem headerSeed_ofPublishedPins {w reserve axes groups cap width : ℕ} (l : Layout)
    (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width) (pub : Arg → Word w)
    (raw team : ℕ) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells fresh profile gates outputs geomWidth off ell : ℕ) {f : BroadcastFrame} {mem : Memory w}
    (rawAt : raw=f.dst+1+reserve+Cube.DeclarationBits.length axes groups cap)
    (boot : BootPins pub f (signedProfileExtension l old D origin edges cells raw team width fresh profile gates
      outputs geomWidth off ell) p.bits mem)
    (dimFit : l.dim<2^w) (localFit : l.after.localBase<2^w) (rawFit : raw<2^w)
    (teamsFit : l.cube.teams<2^w) (member : team<l.cube.teams) (widthFit : width ≤ w) (wpos : 0<w) :
    HeaderSeed l p pub raw team mem := by
  let previous := fun k => (l.cube.extension old ⟨min (k-31) 80,by omega⟩).val
  have atField (i : Fin 81) (h : i.val+31 ∈ [33,34,35,36,38,39,40,44,45,46,71,80,89,90,95])
      (fit : l.reportFields raw team width previous (31+i.val)<2^w) :
      (mem ((pub 0).val+(31+i.val))).val=l.reportFields raw team width previous (31+i.val) := by
    rw [←Nat.add_assoc,boot.extension]
    exact signedProfileExtension_report l old D origin edges cells raw team width fresh profile gates outputs geomWidth off ell i h fit
  have machine : (mem ((pub 0).val+101)).val=w := by
    change (mem ((pub 0).val+31+(70 : Fin 81).val)).val=w
    rw [boot.extension,signedProfileExtension_geometry]
    exact Nat.mod_eq_of_lt Nat.lt_two_pow_self
  have addr : l.after.descriptors < 2^w := by
    apply lt_of_le_of_lt _ localFit
    unfold DiagonalTallyAllocation.AfterTasks.localBase DiagonalTallyAllocation.AfterTasks.fresh
    omega
  refine ⟨⟨⟨atField 2 (by decide) dimFit,atField 3 (by decide) localFit⟩,
    ⟨atField 5 (by decide) rawFit,atField 7 (by decide) teamsFit,atField 8 (by decide) (member.trans teamsFit),
      atField 9 (by decide) (widthFit.trans_lt Nat.lt_two_pow_self)⟩,⟨atField 13 (by decide) addr,machine⟩⟩,?_,?_⟩
  · exact atField 64 (by decide) ((Nat.le_add_right l.p.parameters l.p.report.gadgets).trans_lt dimFit)
  · exact rawAt ▸ (p.copied wpos boot.copy).2.2

end RoutingISA.SignedTaskArena

namespace RoutingISA.Evaluator.SignedPrep
open VPVNP.BurstRAM TeamContraction JointHeader ProcessorSlots Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing SignedTaskArena DiagonalTallyPacketEmit Transmission

variable {w R X : ℕ} (sa : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast sa.cube.n sa.cube.header.d sa.cube.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin sa.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin sa.cube.cells}
    {recv : A → Fin sa.cube.cells} {amount : A → ℕ}


local_atom "Site₀" => CandidateSite (X:=X) sa.cube D pp lp word owner decl group
  frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount

set_option maxHeartbeats 900000
set_option maxRecDepth 6500

/-- Every count uses the descriptor, ID destination and fixed lookup dimensions
of this candidate site's own signed packet and returned writer. -/
theorem CandidateSite.sharedLookup (site : Site₀) (previous : Fin 81 → Word w)
    (origin raw team subtotal visits : ℕ)
    (installed : site.old=routingExtension (sa.extension raw team subtotal previous) D origin sa.cube.cables sa.cube.cells)
    (room : sa.after.packed ≤ 2^w) :
    LookupPointers (sa.lookupFrame visits) sa.after.ids (pub 0).val (readings site.receipt.history.sharedInput) := by
  have loaded := site.input.boot
  rw [←site.actual,installed] at loaded
  exact site.receipt.done.signed_lookup sa site.receipt.history previous origin sa.cube.cables sa.cube.cells
    raw team subtotal site.fresh site.profile.length site.gates site.outputs site.width site.off site.ell visits
    loaded room site.input.frameSpace

/-- The selected candidate's real published claims survive the signed scheduler
and its data writer, on the same shared RAM used by the native lookup. -/
theorem CandidateSite.sharedHeaderSeed (site : Site₀) (A₀ : StartupArena)
    {res side blocks cap width : ℕ} (p : PositiveFields res side blocks cap sa.cube.teams sa.dim width)
    (previous : Fin 81 → Word w) (origin team : ℕ)
    (installed : site.old=routingExtension (sa.extension (rawAddress A₀ res side blocks cap) team width previous)
      D origin sa.cube.cables sa.cube.cells)
    (header : padded (spelling (site.profile++DeclarationBits.spelling word) site.claims) site.pad=p.bits)
    (head : (pub 0).val=A₀.frame) (dest : f.dst=A₀.broadcastBase)
    (size : A₀.header=PositiveFields.width res side blocks cap sa.cube.teams sa.dim width)
    (secondary : A₀.next ≤ sa.cube.header.header) {query guesses gates : ℕ}
    (endFit : sa.endAddress w query guesses gates<2^w)
    (teamsFit : sa.cube.teams<2^w) (member : team<sa.cube.teams) (widthFit : width≤w) (wordPos : 0<w) :
    HeaderSeed sa p pub (rawAddress A₀ res side blocks cap) team site.receipt.history.sharedInput := by
  have loaded := site.input.boot
  rw [←site.actual,installed,header] at loaded
  obtain ⟨_,_,_,_,dimFit,localFit,rawFit⟩ := finishSeedRoom sa A₀ size secondary endFit
  have seed := headerSeed_ofPublishedPins sa p pub (rawAddress A₀ res side blocks cap) team previous D
    origin sa.cube.cables sa.cube.cells site.fresh site.profile.length site.gates site.outputs site.width
    site.off site.ell (by rw [dest]; rfl) loaded dimFit localFit rawFit teamsFit member widthFit wordPos
  exact HeaderSeed.sharedInput sa A₀ p team head size site.receipt.history site.receipt.done seed secondary

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateReturnedScan.lean
section

/-! # The typed candidate on the actual returned directory scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM Crossing Packing RoutingISA RoutingISA.Transmission TeamContraction
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally LabelIndex PackedHistoryCircuit LocalRow

variable {w R dim X : ℕ} {Port I : Type*} [Fintype I] {bits : Port → ℕ}
    {ar : CubeArena.Layout} {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {code : Code} {regs : Bank w} {ram : Memory w} {saved ret : Returns code pub mac regs ram}
    {pinRegs : Bank w} {pinMem : Memory w} {used frame base : ℕ}
    {host : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ} {old : Fin 81 → Word w}
    {fresh gates outputs field off ell ctl : ℕ} {profile : List Bool} {claims : List (List Bool)} {pad : ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {N : Network dim Port bits}
    {cell : N.Site → Fin ar.cells} {recv : Fin (dir.directory pp lp).length → Fin ar.cells}
    {size : Fin (dir.directory pp lp).length → ℕ} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)} {owner : ℕ → Fin (R+1)}

/-- On an admitted broadcast the saved directory scan yields a native candidate
whose registers, RAM, and charge are those of the supplied geometry return. -/
theorem CandidateSite.of_returned_writer_scan
    (source : Diagonal.ReturnedWriterScan ar dir (dir.directory pp lp) pp lp fields f guess pub mac saved ret
      pinRegs pinMem used frame base host key widths old fresh gates outputs field off ell ctl profile claims pad
      word X N cell recv size label decl group owner)
    (origin : (pub 0).val=frame) (space : f.Fits w (pub 0).val) (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word) :
    ∃ site : CandidateSite (X:=X) ar dir pp lp word owner decl group frame base pins fields f guess pub mac pinRegs pinMem
        host key widths N cell recv size,
      site.OnReturn old fresh gates outputs field off ell ctl profile claims pad ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1) := by
  obtain ⟨rfl,checked⟩ := source
  exact CandidateSite.of_checked_scan old fresh gates outputs field off ell ctl profile claims pad _ _ used _
    origin space valid allowed checked

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

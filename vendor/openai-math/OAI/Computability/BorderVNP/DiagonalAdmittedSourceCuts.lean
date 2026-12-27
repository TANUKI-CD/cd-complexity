-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalCalendarCheckedOperation
import OAI.Computability.BorderVNP.DiagonalOriginalOwnedLow
import OAI.Computability.BorderVNP.DiagonalRegisteredPacketReports
import OAI.Computability.BorderVNP.DiagonalCalendarPairCapacity
import OAI.Computability.BorderVNP.DiagonalRoutedHostAtPacket
import OAI.Computability.BorderVNP.DiagonalReturnedVisitTail
import OAI.Computability.BorderVNP.DiagonalEmittedReportFrame
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalRoutedReportCutSupport
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.DiagonalCalendarArgumentScalars
import OAI.Computability.BorderVNP.DiagonalRoutedOriginalOwnerWords
import OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.DiagonalOwnedReportReconstruction
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsBundle
import OAI.Computability.BorderVNP.PackedGridSelectedNames
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalSelectedRegisteredPrefixRuns.lean
section

/-! # Original prefix runs for every source on the selected admitted report routes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "budget" => boundaryBudget S mass
local_atom "word₀" => 60*logWidth r (k+1)
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local_atom "gap" => parameters.privateGap
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frameBase outputBase : ℕ) (physicalFrames : Fin (R+1) → ℕ)
local_atom "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (physicalFrames u)
    (RoutingOutputs.controlsBase ((fun _ : Fin (R+1) => outputBase) u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM TeamContraction.ProcessorSlots Routing CellMacro.Generator RoutingISA.CompactMachine
local_atom "Hist" => (packHistory leaf plan.compiled.machine.epoch T).Index
local notation3 (prettyPrint := false) "core(" h ")" => plan.signedCoreDirectory (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "rsrc(" h ")" => plan.signedReportSources (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits physicalFrames (fun _ : Fin (R+1) => outputBase)
local notation3 (prettyPrint := false) "rowsAt(" fs "," h "," v ")" => plan.signedReceivedRows (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits (fs) (fun _ : Fin (R+1) => outputBase) v
local notation3 (prettyPrint := false) "recv(" h "," v ")" => plan.signedReceivedRows (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits physicalFrames (fun _ : Fin (R+1) => outputBase) v
local_atom "routes" => fun h : Hist => (core(h)).Route cube.width
local_atom "proposals" => fun (_ : Fin pins → Bool) (h : Hist) (v : (core(h)).Route cube.width) =>
  (u : Fin (R+1)) → ReportAssignments ((recv(h,v.val)).cells u)

variable {clockWidth tallyWidth : ℕ} (pub : Fin (R+1) → Arg → Word clockWidth)
    (reg : Fin (R+1) → Bank clockWidth) (args : Fin (R+1) → UnitAddresses) (readerPin : Fin pins → Bool)
    (layout : WireLayout (R+1) r link) (fixed : Block (R+1)) (hw : 0<clockWidth)
    (agreeWidth : ∀ u, (args u).header = layout.header) (base : Fin (R+1) → ℕ)
local_atom "claims" => Fin ((R+1)*(parameters.parameters+parameters.report.gadgets)*tallyWidth) → Bool

/-- The common selected arena used by the report and startup indices. -/
private noncomputable abbrev reportArena := arena

/-- The history index of this installed epoch plan. -/
private noncomputable abbrev reportHist := Hist

variable (hdr : layout.header=JointHeader.PositiveFields.width profileBits cube.pred (BorderVNP.Cube.alphabet α (k+1))
      (declarationCap cube.pred (BorderVNP.Cube.alphabet α (k+1))
        (blocksFor (((R+1)*exterior ξ r (k+1)) : ℕ) (cube.h*cube.b) ((BorderVNP.Cube.alphabet α (k+1))^(cube.pred+1)))
        cube.b cube.h cube.width) (R+1) (parameters.parameters+parameters.report.gadgets) tallyWidth)
    (room : ∀ u, ((SewnTape.wiring p fit free pins).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u))
    (enc : (reportHist (pins:=pins) (order:=order) plan p fit position table words good) ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior (SewnTape.wiring p fit free pins) args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver (SewnTape.wiring p fit free pins) pub reg args readerPin z.val u)
local_atom "U" => fun z u => (B₀ z u).start
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "rawPins" => Fin pins → Bool

variable (allowed : (Fin pins → Bool) → (reportHist (pins:=pins) (order:=order) plan p fit position table words good) →
      (Fin ((R+1)*(parameters.parameters+parameters.report.gadgets)*tallyWidth) → Bool) → RawBroadcast
      (reportArena (S:=S) (R:=R) (r:=r) (link:=link) (k:=k) (d:=d) (a:=a) (T:=T) (header:=header) (cells:=cells)
        p cube α ξ arenaBase profileBits) → Prop)
    (template : (Fin pins → Bool) → (reportHist (pins:=pins) (order:=order) plan p fit position table words good) →
      (Fin ((R+1)*(parameters.parameters+parameters.report.gadgets)*tallyWidth) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin pins → Bool) → (reportHist (pins:=pins) (order:=order) plan p fit position table words good) →
      (Fin ((R+1)*(parameters.parameters+parameters.report.gadgets)*tallyWidth) → Bool) → ℕ)
    (frames :
      let ar := reportArena (S:=S) (R:=R) (r:=r) (link:=link) (k:=k) (d:=d) (a:=a) (T:=T) (header:=header) (cells:=cells)
        p cube α ξ arenaBase profileBits
      ∀ i h c, AdmittedPinnedFrames (SewnTape.wiring p fit free pins) args readerPin layout fixed hw agreeWidth base room ar hdr
        (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
      (fun _ _ => rfl) (cube.cubeID e)
        (plan.signedCoreDirectory (R:=R) (r:=r) (pins:=pins) (link:=link)
          (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s) (copies:=copies)
          (T:=T) (header:=header) (work:=work) p fit W position code sites edges ports table
          words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters.privateGap).owners
        (plan.signedReportSources (R:=R) (r:=r) (pins:=pins) (link:=link)
          (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s) (copies:=copies)
          (T:=T) (header:=header) (work:=work) p fit W position code sites edges ports table
          words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
          arenaBase profileBits physicalFrames (fun _ : Fin (R+1) => outputBase)) i (enc h) c (allowed i h c)
        (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall (SewnTape.wiring p fit free pins) args readerPin layout fixed hw agreeWidth base room hdr
        (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
      (fun _ _ => rfl) (cube.cubeID e) i ⟨enc h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest :
      let ar := reportArena (S:=S) (R:=R) (r:=r) (link:=link) (k:=k) (d:=d) (a:=a) (T:=T) (header:=header) (cells:=cells)
        p cube α ξ arenaBase profileBits
      ∀ i h c,
        let owners := (plan.signedCoreDirectory (R:=R) (r:=r) (pins:=pins) (link:=link)
          (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s) (copies:=copies)
          (T:=T) (header:=header) (work:=work) p fit W position code sites edges ports table
          words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters.privateGap).owners
        ∀ v : Routed (b:=cube.b) (s:=cube.width) owners, allowed i h c (routeBroadcast ar owners v).val)
    (decoder : BootedPinStart.PreparedHistoryDecoder SparseExterior.driver (cube.cubeID e) (SewnTape.wiring p fit free pins) pub reg readerPin layout
      hdr enc args fixed hw agreeWidth base room B₀)
open _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger _root_.OAI.Computability.BorderVNP.Cube.Physical
open TeamContraction.ProcessorSlots.BootedPinStart

variable (limit burst : ℕ) (privateRoom : TeamScales.width (k+1) (1/2) ≤ burst)
    (next : ∀ (z : {ext // PositiveExterior (SewnTape.wiring p fit free pins) args readerPin clockWidth ext ∧
        PinStart.preCallSupport (fun x team => (B₀ x team).start) (cube.cubeID e) ext})
      (u : Fin (R+1)), let node := B₀ ⟨z.val,z.property.1⟩ u
      PositiveContinuation (cube.cubeID e) SparseExterior.driver (k+1) (pub u)
        (TeamSiteEvents.macros (w:=clockWidth) (siteLibrary SparseExterior.driver) (nativeClock (k+1)))
        node.start.bank node.memory node.pins node.used limit)
local_atom "teams" => BootedPinStart.supportedTeam (cube.cubeID e) B₀ limit burst privateRoom next
local_atom "sourceRoutes" => fun hist : Hist =>
  {v : Routed (b:=cube.b) (s:=cube.width) (core(hist)).owners // (rsrc(hist)).pins v}
local_atom "control" =>
  RoutingOutputs.controlsBase outputBase (arena).cables cells (deliveries).entries ((R+1)*tiles)
variable (gid : _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width → Fin parameters.report.gadgets)
    {reserve groups cap : ℕ} (headerData : JointHeader.PositiveFields reserve cube.pred groups cap (R+1)
      (parameters.parameters+parameters.report.gadgets) tallyWidth) (startup : Fin (R+1) → StartupArena)
variable (alignment : physicalFrames = fun _ => frameBase)

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
/-- Each locally registered chosen-frame prefix yields the complete family of
original runs required at this term: every original report word, every subtotal
and every team, with the hidden cable bank of this same term. -/
noncomputable def signedRegisteredOriginalPrefixRunsAtFrames (i : rawPins) (h : Hist) (v : (core(h)).Route cube.width × (core(h)).Bank) : OriginalReportRule :=
  let padded : (rsrc(h)).pins v.1.val :=
    (plan.signedReportSources_pins p fit W position code sites edges ports table words good seeds free count
      pos num hp h cube α ξ calibrated lit hd number parameters arenaBase profileBits physicalFrames
      (fun _ => outputBase) v.1.val).mpr v.1.property
  let nativeRoute : sourceRoutes h := ⟨v.1.val,padded⟩
  decoder.originalReportRule SparseExterior.driver G₁ pub reg readerPin layout args fixed hw
    agreeWidth base room task hdr enc B₀ (fun hist => (core(hist)).owners) (fun hist => rsrc(hist)) allowed
    template entries frames checked honest limit burst privateRoom next i h nativeRoute
    (plan.originalAtRestoredFrames p fit W position code sites edges ports table words good seeds free
      count pos num hp cube α ξ calibrated lit hd number parameters arenaBase profileBits frameBase outputBase
      physicalFrames pub reg args readerPin B₀ limit burst privateRoom next gid headerData startup alignment h v)


end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarRegisteredSourceRunner.lean
section

/-! # Universal signed-prefix completion from the retained calendar registrations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 14000
set_option maxHeartbeats 13000000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local_atom "n₁" => l+1
local_atom "r₁" => stretch b.ρ (l+1)
local_atom "size₁" => stretch b.σ (l+1)
local_atom "R₁" => b.physical.teamsPred (l+1)
local_atom "w₁" => b.physical.word (l+1)
local_atom "ξ₁" => (scales.τ:ℝ)/5
local_atom "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local_atom "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local_atom "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local_atom "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local_atom "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes (d₁)
local_atom "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local_atom "geo₁" => cal.sites.choose
local_atom "prog₁" => cube.signedSiteProgram paid
local_atom "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local_atom "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local_atom "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local_atom "T₁" => epochs scales.τ (l+1)
local_atom "copies₁" => TeamScales.width (l+1) scales.α
local_atom "J₁" => (fan S)^T₁*tiles
local_atom "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local_atom "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local_atom "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local_atom "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local_atom "layout₁" => cal.frozenLayout chart reader chargeFit
local_atom "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local_atom "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local_atom "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local_atom "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local_atom "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local_atom "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local_atom "bounds₁" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

local_atom "sourceWords" => (geoSeed).eval x₁
local_atom "seedNumbers" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val
local notation3 (prettyPrint := false) "allowed(" vs "," hist ")" =>
  (plan₁).signedBroadcastAllowed prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs
    sourceWords (leaf(vs)).property free₁ grid.count (bounds₁).2.1 hist cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁

/-- On this actual decoder the reported states are the ones reached by the
selected positive-team inverse. The returned rule consumes one local
registration for every original report, subtotal and team. -/
noncomputable def SignedCalendarAt.frozenSourceRegistrationRunner
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (cc : Fin ((R₁+1)*qdim*w₁) → Bool),
      CheckedRouteInputs (cal.frozenRoutedAt grid qpos position chart reader chargeFit values j i hist cc
        ((selectedTask).lookupFrame 0) (entries hist))) :=
  let decoder := cal.frozenIssuedHistoryDecoder grid qpos position chart reader chargeFit values (fullPin j)
  let admitted : (plan₁).AdmitsSignedPackets cube scales.α ξ₁ grid.count (bounds₁).1 := by
    intro dim pinCount inner Edge finite G
    exact cal.frozenRouteAdmission grid G
  let honest := fun (hist : history(values)) =>
    (plan₁).signedBroadcastAllowed_honest prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ values
      sourceWords (leaf(values)).property seedNumbers free₁ grid.count (Sum.inl : paid.Entry → identifiers) numberIDs
      (bounds₁).2.1 hist cube scales.α ξ₁ (bounds₁).1
      (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁ admitted
  let infos := cal.frozenDecoderHeaderWidth grid qpos position chart reader chargeFit
  fun next i hist v =>
    (plan₁).signedRegisteredOriginalPrefixRunsAtFrames (D:=D) (m:=«m») (e:=paid) (S:=S) (R:=R₁)
      (r:=r₁) (pins:=pins₁) (link:=ℓ₁) (k:=l) (d:=d₁) (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁)
      (width:=w₁+1) (s:=size₁) (copies:=copies₁) (T:=T₁) (header:=header) (work:=Q)
      (clockWidth:=w₁) (tallyWidth:=w₁)
      prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ values sourceWords (leaf(values)).property
      seedNumbers free₁ grid.count (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 cube scales.α ξ₁
      (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁
      (initial₁).frame origin₁ (fun u => ((selectedSites).publicWords u 0).val) (selectedSites).publicWords
      (selectedSites).registers addresses (fullPin j) layout₁ hold₁
      (grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos) (fun _ => rfl) (fun u => ((selectedSites).publicWords u 0).val)
      infos (fun u => ((boots₁).1 u).1.physical) (codec(values)) ((boots₁).2.choose (fullPin j))
      (fun _ h _ => allowed(values,h)) (fun _ _ _ => (selectedTask).lookupFrame 0) (fun _ h _ => entries h)
      (fun raw h cc => (valid raw h cc).sites) (fun raw h cc => (valid raw h cc).survives)
      (fun _ h _ => honest h) decoder (selectedSites).limit.val (selectedSites).burst.val le_rfl next
      (fun e => Fintype.equivFin identifiers (Sum.inr e)) (cal.frozenOriginalHeader grid qpos position chart reader chargeFit values hist v) (fun _ => initial₁) (cal.frozenSites_frames grid qpos position chart reader chargeFit)
      i hist v

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarRegistrationAtNativeNext.lean
section

/-! # Original report registrations on the continuation issued by the native calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 14000
set_option maxHeartbeats 13000000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))


local_atom "r₁" => stretch b.ρ (l+1)
local_atom "size₁" => stretch b.σ (l+1)
local_atom "R₁" => b.physical.teamsPred (l+1)
local_atom "w₁" => b.physical.word (l+1)
local_atom "ξ₁" => (scales.τ:ℝ)/5
local_atom "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local_atom "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local_atom "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local_atom "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local_atom "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local_atom "axes" => Fintype.card (Cube D)

local_atom "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local_atom "geo₁" => cal.sites.choose
local_atom "prog₁" => cube.signedSiteProgram paid
local_atom "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local_atom "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local_atom "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local_atom "T₁" => epochs scales.τ (l+1)
local_atom "copies₁" => TeamScales.width (l+1) scales.α

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding

local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit

local_atom "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local_atom "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁

local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index

local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width

local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

set_option cleanup.letToHave false in
/-- Run the original-registration decoder on the selected native continuation.
The continuation passed to the supported prefix is the one supplied by the caller. -/
noncomputable def SignedCalendarAt.frozenRegistrationAtNativeNext
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (cc : Fin ((R₁+1)*qdim*w₁) → Bool),
      CheckedRouteInputs (cal.frozenRoutedAt grid qpos position chart reader chargeFit values j i hist cc
        ((selectedTask).lookupFrame 0) (entries hist)))
    (next : BootedPinStart.NativeNext (selectedTask).id ((boots₁).2.choose (fullPin j)) (selectedSites).limit.val) :=
  cal.frozenSourceRegistrationRunner grid qpos position chart reader chargeFit values j entries valid
    (fun z u => next z u)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedProtectedCompletion.lean
section

/-! # Protected native completion on the canonical guarded routed bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "pins" => (pairedTableParameters (k+1) s+2)*pin
local_atom "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local_atom "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "M" => plan.compiled.machine
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "G₁" => SewnTape.wiring p fit free pins
local_atom "Y" => chart.gadgets ∘ Sum.inl
local_atom "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (parameters : RoutingISA.SignedTaskArena.Parameters)
local_atom "gap" => parameters.privateGap

attribute [local instance] selectedBatchFinite

local_atom "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local_atom "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local_atom "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local_atom "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local_atom "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local_atom "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

local_atom "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

local_atom "decode" => selectedSignedDecode plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
    {reserve groups capacity : ℕ}
    {gen : CellMacro.Generator.Fragment IO}
    (X : UncheckedCandidate (cube.cubeID e) gen (k+1) (b.physical.word (k+1)) (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.tally (k+1)))
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.tally (k+1)))
    (layout : Fin (R+1) → SignedTaskArena.Layout) (startup : Fin (R+1) → StartupArena)

local_atom "counts" => signedTermCounts plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap
local_atom "totals" => signedTermTotals plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ) (frame origin : Fin (R+1) → ℕ)
local_atom "charge" => S.publicProgramFactor^T*initialMass (D:=D) (k+1) r d copies header
local_atom "seedCap" => DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))
local_atom "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(Packing.BankCharges.bound e+1)*(S.populationFactor+2)) charge
local_atom "prRows" => 16*(e.count+1)
local_atom "fifth" => TeamScales.width (k+1) (1/5)
local_atom "fourth" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "Bq" q => dir q cube α ξ calibrated lit hd number gap
local_atom "selectedPath" => signedDecodedPath plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedCells" q => signedAssignedCells plan p fit W position code sites edges ports table words good seeds
  free count Sum.inl num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

include room batchEq stateEq teamsEq alpha fraction fields cover small bound time in
/-- A surviving routed bank on the canonical frozen chart has a checked native
finish on its precise original numbered term. The actual prepared report rows
supply the sole directory transport, and all retained cells meet the measured
schedule. The selected words and the certificate for their preservation come
from the same physical return. -/
theorem signedReceived_protectedCompletion (hm : 0 < m) (hr : 0 < r)
    (short : GridHosts.inputBlockWidth r (k+1) axes d ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z : e.Entry, (num (Sum.inl z))≤parameters.report.gadgets-1)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth parameters.report.countWidth parameters.report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (idBound : (parameters.report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (wordEq : parameters.report.countWidth=b.physical.word (k+1))
    (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist)
    (v : {v : (Bq q).Route cube.width × (Bq q).Bank // (Bq q).Guard (banks raw) v})
    (owner : Fin (Bq q).siteRows → ℕ) (owners : ∀ x, owner ((Bq q).siteID x)=((Bq q).cell x).val)
    (same : X.UsesRows ((selectedCells q) (banks raw) v.val owner))
    (returned : X.ReturnedFinish hdr (counts raw (selectedPath raw q v)) layout startup) :
    let path := selectedPath raw q v
    ∃ H : X.Completion hdr, H.rows=counts raw path ∧ (∀ proposal t,H.Protected X proposal t (layout t) (startup t)) ∧
      ∀ c,(∑ t,H.rows t c) = totals raw path c := by
  intro path
  have rounded : fifth ≤ k+1 := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k : (1:ℝ) ≤ ((k+1:ℕ):ℝ))
      (by norm_num : (1/5:ℝ) ≤ 1))
  have actual := plan.signedReceivedRows_guarded p fit W position code sites edges ports table words good seeds
    free count Sum.inl num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    hm hr short gpos fits (banks raw) v.val owner owners scale scheduled (scale.wordFit.trans rounded) idBound v.property
  rw [wordEq] at actual
  have passing := passing_of_same_rows same.1 same.2 actual
  exact plan.exists_signedTermCompletion cube φ ord chart p fit W position sites edges ports table words good free count
    hp α ξ calibrated lit hd number gap scales b room batchEq stateEq teamsEq alpha fraction fields cover small bound time
    X hdr layout startup raw path passing returned

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourceLookupWords.lean
section

/-! # Signed table pointers on the actual reference-writer source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally PackedHistoryCircuit
open BorderVNP.Cube.Physical TeamContraction DiagonalTallyPacketEmit LocalRow Transmission

variable {w R : ℕ} (task : SignedTaskArena.Layout)
    {D : Packing.Directory.Layout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {pins : Pins.Layout}
    (H : WriterHistory task.cube.n (selectorWidth task.cube.n task.cube.K task.cube.h) pub mac s m es t mt)
    (writer : ReturnedWriters task.cube D pp lp owner decl group pins H)

include writer

/-- Every lookup control is below the secondary arena and distinct from the
data-count word changed by the publishing writer. Its real shared input
therefore still contains the lookup controls of its actual starting memory. -/
theorem ReturnedWriters.shared_lookup {visits : ℕ}
    (primary : (pub 0).val+112 ≤ task.cube.header.header)
    (initial : LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings m)) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings H.sharedInput) := by
  apply initial.transfer
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  have low : (pub 0).val+j < task.cube.header.header := by omega
  have dest : (pub 0).val+j < (DataWriter.layout (readings pub) (readings H.dataInput)).output :=
    writer.emission.demand.records ▸ low.trans_le (secondary_le_records task.cube)
  have other : (pub 0).val+j ≠ (pub 0).val+13 := by omega
  apply congrArg Fin.val
  rw [H.dataImage writer.emission.demand.ready,DataWriter.publish,Function.update_of_ne other,
    Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl dest)]
  exact writer.low _ low

open private joint_operand from OAI.Computability.BorderVNP.CubeRouteCompletedPreparation

/-- Decode the five lookup controls from the signed extension of the
published packet. No new run of the routing prefix is needed. -/
theorem ReturnedWriters.signed_lookup (old : Fin 81 → Word w)
    (origin edges cells raw team subtotal fresh profile gates outputs bits off ell visits : ℕ)
    {f : BroadcastFrame} {copy : List Bool}
    (signed : BootPins pub f (signedProfileExtension task old D origin edges cells raw team subtotal
      fresh profile gates outputs bits off ell) copy m)
    (room : task.after.packed ≤ 2^w) (primary : (pub 0).val+112 ≤ task.cube.header.header) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings H.sharedInput) := by
  apply writer.shared_lookup task H primary
  apply (task.lookupPointers_at_boot visits (pub 0).val raw team subtotal m old room).transfer
  intro j hj
  apply joint_operand task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell signed j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj ⊢
  tauto

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit DiagonalTallyPacketEmit RoutingISA.LocalRow

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {wire : WireLayout (R+1) r link} (task : SignedTaskArena.Layout) {D : Packing.Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {frame : ℕ} {header : List Bool}
    {pin : Fin d → Bool} {guess : Fin (R+1) → ℕ → Bool} {dst ib hb sb : Fin (R+1) → ℕ}

variable {pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w} {mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior wire header → Fin (R+1) → Bank w} {mem : HeaderExterior wire header → Fin (R+1) → Memory w}
    {epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u)}
    {published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2}
    {endReg : HeaderExterior wire header → Fin (R+1) → Bank w} {out : HeaderExterior wire header → Fin (R+1) → Memory w}
    {events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w)}
    {W : ∀ x u, WriterHistory task.cube.n (selectorWidth task.cube.n task.cube.K task.cube.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u)}
    {F : PreparationFrame G wire task.cube decl header pin pub mac reg mem}
    (chosen : PreparationFrame.WriterProjection G wire task.cube D pp lp owner decl group frame header pin guess dst ib hb sb
      pub mac reg mem epoch published endReg out events W F)

include chosen in
/-- The table descriptor base, ID destination, reference base, width and
vertex count of a signed packet are read at the reference frame's actual
source for this exterior and this team. -/
theorem PreparationFrame.WriterProjection.sourceLookup (x : HeaderExterior wire header) (u : Fin (R+1))
    (writer : ReturnedWriters task.cube D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u)) (W x u)) (old : Fin 81 → Word w)
    (origin edges cells raw team subtotal fresh profile gates outputs bits off ell visits : ℕ)
    {f : BroadcastFrame} {copy : List Bool}
    (signed : BootPins (pub x u) f (signedProfileExtension task old D origin edges cells raw team subtotal
      fresh profile gates outputs bits off ell) copy (published x u).val.2.2)
    (room : task.after.packed ≤ 2^w) (primary : (pub x u 0).val+112 ≤ task.cube.header.header) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub x u 0).val (F.source x u) := by
  rw [chosen.image]
  exact writer.signed_lookup task (W x u) old origin edges cells raw team subtotal fresh profile gates outputs
    bits off ell visits signed room primary

open ProcessorSlots CellMacro.Generator

/-- The original boot snapshot of a deployed signed packet supplies every
lookup and table-deck entry through its actual packet extension. -/
theorem JointHeader.BootHeaderState.lookupFields
    {w d : ℕ} {L : Pins.Layout} {input : Pins.ProcessorFields L} {f : BroadcastFrame}
    {adv : AdviceLayout} {ref : ReferencePacket w d} {p : Arg → Word w} {hdr : List Bool}
    {bank : Bank w} {bootMem : Memory w}
    (boot : JointHeader.BootHeaderState input f adv ref p hdr bank bootMem)
    (l : SignedTaskArena.Layout) (base : Fin 81 → Word w) (dir : Packing.Directory.Layout)
    (origin edges cells raw owner subtotal fresh reserve gates outputs width off ell : ℕ)
    (literal : ref.extension=signedProfileExtension l base dir origin edges cells raw owner subtotal
      fresh reserve gates outputs width off ell) (j : Fin 81) (hj : j.val ∈ [14,40,49,52,53,16,48,50,51]) :
    bootMem ((p 0).val+31+j.val)=l.extension raw owner subtotal base j := by
  rw [boot.extension,literal]
  exact signedProfileExtension_lookupWord l base dir origin edges cells raw owner subtotal fresh reserve gates
    outputs width off ell j hj

include chosen

set_option maxRecDepth 6500 in
set_option maxHeartbeats 950000 in
/-- At the frozen positive startup the complete signed extension is known
before any pin guess. The very pin, geometry execution, private placement and
publication keep the five lookup slots until the shared writer reads them. -/
theorem PreparationFrame.WriterProjection.sourceBootLookup (x : HeaderExterior wire header)
    (u : Fin (R+1)) (A : StartupArena)
    (writer : ReturnedWriters task.cube D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u)) (W x u))
    {gen : Fragment IO} (hardware : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (B : BootedPinStart gen G (pub x) hardware args pin x.val u)
    (sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    (memAt : mem x u=(B.pins sub).val.2.2)
    (head : (pub x u 0).val=A.frame) (row : (args u).ibase=A.ibase) (col : (args u).hbase=A.hbase)
    (old : Fin 81 → Word w) (raw team subtotal visits : ℕ)
    (stored : ∀ j : Fin 81, j.val ∈ [14,40,49,52,53,16,48,50,51] →
      B.memory ((pub x u 0).val+31+j.val)=task.extension raw team subtotal old j)
    {o clock fresh dest : ℕ} {output : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {after : Bank w} {geo : Memory w}
    (geometry : GeometryReturn (pub x u) (mac x u) (reg x u) (mem x u) fresh dest clock output trace after geo)
    (sourceRoom : A.next ≤ fresh) (outputRoom : A.next ≤ dest)
    {edgeCap cellCap gap : ℕ}
    (placement : (Packing.RoutingOutputs.privateLayout A.frame dest edgeCap cellCap D.entries D.description gap).Image
      (readings geo) D.entries (readings (epoch x u).val.2.2))
    (publishedAt : (published x u).val.2.2=Packing.Directory.ISA.publish (epoch x u).val.2.2 A.frame A.next
      (D.directory pp lp))
    (room : task.after.packed ≤ 2^w) (secondary : A.next ≤ task.cube.header.header) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub x u 0).val (F.source x u) := by
  have lowI : A.frame+112≤A.ibase := by
    dsimp only [StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega
  have lowH : A.ibase≤A.hbase := Nat.le_add_right ..
  have lowN : A.hbase≤A.next := Nat.le_add_right ..
  rw [chosen.image]
  apply writer.shared_lookup task (W x u) (by rw [head]; omega)
  apply (task.lookupPointers_at_boot visits (pub x u 0).val raw team subtotal B.memory old room).transfer
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  let i : Fin 81 := ⟨j-31,by omega⟩
  have addr : (pub x u 0).val+31+i.val = (pub x u 0).val+j := by dsimp only [i]; omega
  have lo : (pub x u 0).val+j < A.ibase := by omega
  have core : (published x u).val.2.2 ((pub x u 0).val+j)=B.memory ((pub x u 0).val+j) := by
    rw [publishedAt,directoryPublished_low (D.directory pp lp) placement outputRoom _ (by omega) (by omega),
      geometry.preserved _ (by omega),memAt,(B.outputs sub).2.2.2.2]
    apply Pins.preparedMemory_other
    · intro k _
      change _ ≠ (args u).ibase+k
      omega
    · intro k _ _
      change _ ≠ (args u).hbase+k
      omega
  apply congrArg Fin.val
  rw [core,←addr,ExtendedFrame.installed_at]
  apply stored
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  dsimp only [i]
  omega

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalWriterResidentWords.lean
section

/-! # The original writer and its complete cell-owner array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit

variable {R r teams d link inner n w : ℕ} {Edge : Type} {G : Wiring R r teams d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {F : PreparationFrame G L ar decl header pin pub mac reg mem}
    {fixed : Block (R+1)} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {registered resident : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)} {template : Frame} {count : ℕ}
    {raw : SharedWords ar decl} {scan after : TeamRows.Returns (Fin (R+1)) ar w}


/-- Retain the observed original transmission at the resident owner and identify
all its owner words, for the same routed payload and physical scan. -/
theorem PreparationFrame.originalWriterAndWords {q : Matching ar registered decl raw.val}
    {packetLabel residentLabel : Fin ar.cells → Label (ar.n+1) ar.header.d}
    (physical : F.OwnedRouteOn fixed id registered template count raw q scan ∧ after=scan)
    (names : registered=resident) (labels : packetLabel=residentLabel) :
    let real := originalMatchAtOwner (raw:=raw) q names
    (F.OwnedRouteOn fixed id resident template count raw real scan ∧ after=scan) ∧
      (real.val.1=q.val.1 ∧ HEq real.val q.val) ∧
      routedOwnerWord ar registered packetLabel q.val=routedOwnerWord ar resident residentLabel real.val := by
  let data := PreparationFrame.originalWriterAtOwner physical names
  exact ⟨data.1, data.2, SignedPrep.routedOwnerWord_of_original (packet:=q.val)
    (resident:=(originalMatchAtOwner (raw:=raw) q names).val) names labels data.2.1.symm⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSparseReportOrdinals.lean
section

/-! # The signed receiving-cell roster at the real fragment bucket output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
open private tape_map from OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

/-- Changing the physical layout type or sampling new digits preserves the complete
ordered list of global cell numbers in the received directory. -/
theorem SameReportCells.numbers {l l' : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell l')}
    (h : SameReportCells cs ds) : cs.map ReportCell.number=ds.map ReportCell.number := by
  obtain ⟨rfl,same⟩ := h
  have ids (xs : List (ReportCell l)) : (eraseReportBits xs).map ReportCell.number=xs.map ReportCell.number :=
    tape_map (fun _ => false) _ (fun _ _ => rfl) xs 0
  exact (ids cs).symm.trans ((congrArg (List.map ReportCell.number) same).trans (ids ds))

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local_atom "head" => (pub 0).val
local_atom "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local_atom "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local_atom "cols" => a.controlRows team head offsets ctl live ports

/-- The original schedule's owner number remains in the real cell-control row
through report sampling and the stable bucket. No typed task output is used. -/
theorem Visits.owners_at_emission (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (who : ℕ → ℕ) (source : ∀ c : Fin a.cube.cells,readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=who c.val) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=who c.val := by
  intro c
  let x := a.cube.hostDirectory+2*c.val
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have lt := c.isLt
  have bankEnd := a.open_table_order.2.1
  have floor := room.primary
  have above := room.controlEnd
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have order := a.sparse_order room.cells
  have cover : (f).control=ctl := ptr
  have cut := e.original x (by rw [cover]; dsimp only [x]; omega) (.inl (inside.trans_le (order.1.trans order.2.1)))
  have frame : l.frame=head := seed.framePointer.symm
  have reports := ScheduleClock.report_return_before_cells seed alloc V.reports (x:=x) inside (by dsimp only [x]; omega)
  have image : readings V.controls.val.2.2=(H).image head (readings V.owned.val.2.2) :=
    ((OpenSuffix.run (H) ready).sound V.controls.property).2
  have clear := a.open_image_low owner header position x inside (by dsimp only [x]; omega)
  exact cut.trans ((congrArg Fin.val reports).trans ((congrFun image x).trans (clear.trans (source c))))

/-- If the original source lists these real cells in increasing global order,
each returned sparse row is the original cell with exactly that local ordinal. -/
theorem emitted_roster_order {label : ReportLayout} {cs : List (ReportCell label)}
    (rows : CellControlRows.Layout) (mem who : ℕ → ℕ) (C u : ℕ)
    (size : rows.cells=C) (processor : rows.team=u)
    (owners : ∀ c : Fin C, rows.owner mem c.val=who c.val)
    (listed : cs.map ReportCell.number=(List.range C).filter (fun c => decide (who c=u))) :
    ∃ roster : rows.before mem C=cs.length,
      ∀ i : Fin (rows.before mem C), (cs.get (Fin.cast roster i)).number=globalCell rows.toLayout mem i.val := by
  let ids := List.ofFn fun i : Fin (rows.before mem C) => globalCell rows.toLayout mem i.val
  have ord : ids=cs.map ReportCell.number := by
    rw [listed]
    have physical := globalCell_prefix rows.toLayout mem rows.cells le_rfl
    rw [size] at physical
    refine physical.trans ?_
    apply List.filter_congr
    intro c hc
    rw [owners ⟨c,List.mem_range.mp hc⟩,processor]
  have roster : rows.before mem C=cs.length := by simpa only [ids,List.length_ofFn,List.length_map] using congrArg List.length ord
  refine ⟨roster,fun i => ?_⟩
  have same := List.getElem_of_eq ord (i:=i.val) (by simpa only [ids,List.length_ofFn] using i.isLt)
  simpa only [ids,List.getElem_ofFn,List.getElem_map,List.get_eq_getElem,Fin.val_cast,Fin.eta] using same.symm


open Cube.Physical Cube.Physical.NativeAssignments DiagonalTallyCellReports.ReportDirectory

/-- The global identifier in the routed received roster equals the task builder's
cell at that compact ordinal. The first cast reindexes the actual scanner's
physical cells and the second one those of the selected source history. -/
theorem routed_emitted_ordinals {R bundles : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (label : Fin ar.cells → Cube.Label (ar.n+1) ar.header.d) (charts : Fin (R+1) → ReportLayout)
    (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle) (supply wire : ℕ → ℕ)
    (q : Routed (b:=ar.b) (s:=ar.s) owners) (u : Fin (R+1)) (rows : CellControlRows.Layout) (mem : ℕ → ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) :
    let issued := routedReceivedRows ar owners label charts home bodies supply wire q
    SameReportCells cs (issued.cells u) → rows.cells=ar.cells → rows.team=u.val →
    (∀ c : Fin ar.cells, rows.owner mem c.val=(owners q.1 (label c (chosen ar.b ar.s q.1))).val) →
    ∃ physical : rows.before mem ar.cells=cs.length, ∃ source : cs.length=(issued.cells u).length,
      ∀ i : Fin (rows.before mem ar.cells), (issued.order ⟨u,Fin.cast source (Fin.cast physical i)⟩).val=
        globalCell rows.toLayout mem i.val := by
  intro issued same size processor stored
  let who := routedOwnerWord ar owners label q
  have named : (issued.cells u).map ReportCell.number=(List.range ar.cells).filter (fun c => decide (who c=u.val)) := by
    change (((List.range ar.cells).filter _).map _).map _=_
    simp only [List.map_map,Function.comp_def,sourceCell]
    exact List.map_id _
  have names : ∀ c : Fin ar.cells, rows.owner mem c.val=who c.val :=
    fun c => (stored c).trans (routedOwnerWord_at ar owners label q c).symm
  obtain ⟨roster,pos⟩ := emitted_roster_order rows mem who ar.cells u.val size processor names named
  have len : cs.length=(issued.cells u).length := by simpa only [List.length_map] using congrArg List.length same.numbers
  refine ⟨roster.trans len.symm,len,fun i => ?_⟩
  exact ((issued.number u (Fin.cast roster i)).symm.trans (pos i))

/-- On a genuine physical report and stable fragment return, the received
selector's ordered cells are the actual sparse tasks. Only the original
owner word from the public owned scan is needed to recover their order. -/
theorem Visits.routed_roster_on_emission {R J : ℕ} (u : Fin (R+1)) (axis : Fin (a.cube.n+1))
    (owners : (Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h) →
      Fin a.cube.header.d → Fin (R+1))
    (label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin a.cube.cells) (bodies : Fin J → ReportBundle)
    (supply wire : ℕ → ℕ) (route : Routed (b:=a.cube.b) (s:=a.cube.s) owners)
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (source : ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      (owners route.1 (label c (chosen a.cube.b a.cube.s route.1))).val)
    (teamIndex : team=u.val) :
    let issued := routedReceivedRows a.cube owners label charts home bodies supply wire route
    let count := (cols).before (readings e.output) a.cube.cells
    SameReportCells cs (issued.cells u) →
    ∃ physical : count=cs.length, ∃ source : cs.length=(issued.cells u).length,
      ∀ i : Fin count, (issued.order ⟨u,Fin.cast source (Fin.cast physical i)⟩).val=
        globalCell (cols).toLayout (readings e.output) i.val := by
  intro issued count same
  let who := routedOwnerWord a.cube owners label route
  have kept := V.owners_at_emission a owner header axis room position ready seed alloc e ptr who
    (fun c => (source c).trans (routedOwnerWord_at a.cube owners label route c).symm)
  exact routed_emitted_ordinals a.cube owners label charts home bodies supply wire route u (cols) (readings e.output)
    cs same rfl teamIndex (fun c => (kept c).trans (routedOwnerWord_at a.cube owners label route c))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReceivedOriginalVisits.lean
section

/-! # Original cell numbers are independent of every guessed report bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports

/-- Recover the physical original-cell occurrence from its semantic row number. -/
theorem SameReportCells.originalVisit {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) (number : ℕ) (found : ∃ d∈ds, d.number=number) :
    ∃ c∈cs, number=c.number := by
  have stored : number∈ds.map ReportCell.number := List.mem_map.mpr found
  rw [←same.numbers] at stored
  obtain ⟨c,hc,equal⟩ := List.mem_map.mp stored
  exact ⟨c,hc,equal.symm⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEmittedOwnerTable.lean
section

/-! # The real call owner table after the emitted sparse and typed arguments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
open CellDispatch ScheduleClock

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local_atom "head" => (pub 0).val
local_atom "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local_atom "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local_atom "cols" => a.controlRows team head offsets ctl live ports

/-- All global owners selected by the physical scanner survive the genuine fragment, supplemental,
compressed and typed task writers. The intermediate owner table and the produced roster use the
same chronological fragment return for the very same prefix. -/
theorem Visits.ownerTable_after_emission {teams : ℕ} (who : Fin a.cube.cells → Fin teams)
    (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (source : ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(who c).val)
    {Site : Type} (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    e.output=parts.1.val.2.2 → ∀ (packet : SparseCallInput pub parts.2.1.val.2.2),
      ProducedRoster a cols (readings e.output) placed geom extra packet →
      OwnerTable pub (visitsEquiv id pub mac s m V).val.2.2 ⟨team,a.before.limit,a.cube.cells⟩
        (PositiveTeam.ownerWord who) := by
  intro parts banked packet produced
  have observed := V.owners_at_emission a owner header axis room position ready seed alloc e ptr (PositiveTeam.ownerWord who)
    (fun c => (source c).trans (by simp only [PositiveTeam.ownerWord, dite_eq_left c.isLt]))
  rw [banked] at observed produced
  have roster := ownerTable_on_arguments V.arguments (cols) a ctl placed geom extra packet rfl
    produced.fields produced.room produced.span produced.frameLow.1 produced.frameLow.2
    produced.callsHigh.1 produced.callsHigh.2 produced.merge produced.count produced.layout
    produced.globals produced.widths produced.early rfl le_rfl
  rw [visitsEquiv_outState id pub mac V]
  exact ⟨roster.frame,fun i hi => (roster.atRow i hi).trans (observed ⟨i,hi⟩)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEmittedPrefixOwner.lean
section

/-! # The complete sparse owner table on the original native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open CellDispatch FiniteEvaluator DiagonalTallyCellReports SignedPrep TeamContraction
open VPVNP.BurstRAM BorderVNP.Cube ScheduleClock SignedTaskArena FragmentRows CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {T n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (T+1) → PinStart SparseExterior.driver n w) {u : Fin (T+1)} (p : (U u).Prefix id)
    {qin qgu qg team offsets ctl live ports bundles bound : ℕ} {Site : Type}
    (home : Fin bundles → Fin a.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
local_atom "pub" => (U u).pub
local_atom "mac" => CompactMachine.install SparseExterior.driver n (U u).routines
local_atom "V" => visits id U p
local_atom "s" => (V).reports.val.2.1
local_atom "m" => (V).reports.val.2.2
local_atom "mem" => readings m
local_atom "head" => readings pub 0
local_atom "f" => FragmentRows.Layout.fromFrame head mem
local_atom "R" => a.controlRows team head offsets ctl live ports
local_atom "parts" => (argumentVisitsEquiv pub mac s m).symm (V).arguments

/-- Keep the real sparse task source fixed while transporting all its owners through the native
argument return of this very prefix. -/
theorem ownerTable_at_prefix {who : Fin a.cube.cells → Fin (T+1)} (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^bound) w)
    (position : OpenSuffix.Placement (a.openInputs team head offsets ctl live ports bundles bound home headers)
      a.cube a.before head (readings (V).owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs team head offsets ctl live ports bundles bound home headers) head
      (readings (V).owned.val.2.2) w)
    {description : ℕ} (seed : PreparedReportInput pub (V).controls.val.2.2 cs cursor description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs cursor)
    {fit : (f).Fits w mem} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f m fit cells) (ptr : mem (head+92)=ctl) (banked : e.output=(parts).1.val.2.2)
    (placed : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (native : SparseSource id U p) (produced : ProducedRoster a (R) (readings e.output) placed geom extra native.source)
    (source : ∀ c : Fin a.cube.cells, readings (V).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(who c).val) :
    OwnerTable pub p.2.val.2.2 ⟨team,a.before.limit,a.cube.cells⟩ (PositiveTeam.ownerWord who) := by
  have table := (V).ownerTable_after_emission a home headers who axis room position ready seed alloc e ptr source
    placed geom extra banked native.source produced
  simpa only [visits,Equiv.apply_symm_apply] using table

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeDispatchReceivingOwners.lean
section

/-! # Original receiving owners on the actual native sparse emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local_atom "head" => (pub 0).val
local_atom "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local_atom "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local_atom "cols" => a.controlRows team head offsets ctl live ports

/-- The first column of the original directory passes through grouping,
report sampling and emission before the sparse tasks are dispatched. -/
theorem Visits.receivingOwners_at_native_emission (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    {R : ℕ} {profile initial written : ℕ → ℕ}
    (entry : NativeEntry a.cube head ctl axis R profile initial written)
    (keep : CubeAllocation.HostRetention a.cube head initial written (readings V.owned.val.2.2)) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val =
      (a.cube.receivingOwner head axis R profile c.val).val := by
  apply V.owners_at_emission a owner header axis room position ready seed alloc e ptr
    (fun j => (a.cube.receivingOwner head axis R profile j).val)
  intro c
  obtain ⟨scheduled,_,image⟩ := entry.image
  have atWord := (image.hostRows c.val c.isLt).1
  have sized := c.isLt
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := a.cube.writer_order
  exact (keep.tables _ (by omega) (by omega)).trans (by simpa only [Nat.mul_comm 2 c.val] using atWord)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalMatchedOriginalBundles.lean
section

/-! # Original deliveries retained by a matching report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation

/-- Transfer the delivered original words and their room from the actual
sampled report to matching owner rows, including rows restored from the
packet's cell labels. -/
theorem SameReportCells.originalBundles {C sites w description : ℕ}
    {observed chosen : ReportLayout} {cells : List (ReportCell observed)} {reports : List (ReportCell chosen)}
    {host : Fin sites → Fin C} {header : Fin sites → BundleHeader}
    {payload factors : Fin sites → List CellSparse.Factor} {bits : Fin sites → ℕ → Bool} {ram : ℕ → ℕ}
    (same : SameReportCells cells reports)
    (received : ∀ j, (∃ c∈cells, (host j).val=c.number) →
      (physicalBundle (header j) (payload j) (factors j) (bits j)).delivered observed description ram ∧
      (physicalBundle (header j) (payload j) (factors j) (bits j)).SiteRoom observed w description) :
    ∀ j, (∃ c∈reports, c.number=(host j).val) →
      (physicalBundle (header j) (payload j) (factors j) (fun _ => false)).delivered chosen description ram ∧
      (physicalBundle (header j) (payload j) (factors j) (fun _ => false)).SiteRoom chosen w description := by
  obtain ⟨layout,rows⟩ := same
  subst chosen
  intro j visited
  have actual := (show SameReportCells cells reports from ⟨rfl,rows⟩).originalVisit _ visited
  obtain ⟨word,room⟩ := received j actual
  exact ⟨word,room.body,room.descriptionRoom,room.values,room.marked,room.padding,room.translated⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedSourceCuts.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The report observations of the selected admitted writer frames -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 500000
set_option maxRecDepth 7000

/-- The source reports are the ones read by the chosen writer frame, on
its own preparation inverse. This statement ranges over every source
proposal, including those later rejected by private computation. -/
def PreparationFrame.ReportCutsOn (agree : F.SourceAgreement fixed S B) : Prop :=
  ∀ (q : {v : Declared ar owners decl // S.pins v.val}) (r : S.actual q.val.val) (u : Fin (R+1)),
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,r⟩
    let visit := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    ∃ cursor description, Nonempty (ReportArgumentCut visit.reports (r u) cursor description)

/-- Observing the original physical source inverse supplies the cut for
every team, uniformly in the proposed report tape. -/
theorem PreparationFrame.reportCutsOn (agree : F.SourceAgreement fixed S B) :
    F.ReportCutsOn fixed S B agree := by
  intro q r u
  exact ⟨_,_,F.sourceEquiv_report_cut fixed S B agree q r u⟩

end TeamContraction

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local_atom "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local_atom "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local_atom "head" => fun c : RawBroadcast ar => (p(c)).bits
local_atom "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
local notation3 (prettyPrint := false) "PF(" c "," wire "," same ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit ar width U ib hb sb pinWidth rawPin profile claim c wire same
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)

set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

/-- Select the implementation, its extra writer properties, and the actual
unscreened report cuts simultaneously. Source observations use precisely
the builder and agreement proofs retained by the chosen frame. -/
theorem admittedPinnedFrames_with_report_cuts
    (Q : ∀ (c : CheckedBroadcast ar) (_ : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header) (F : PF(c.val,wire,same)), F.Builders fixed id owners → Prop)
    (real : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧
        Q c a wire same F B) :
    ∃ chosen : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries,
      ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
        Q c a (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c a) (chosen.builder c a) ∧
        (chosen.frame c a).ReportCutsOn fixed S (chosen.builder c a) (chosen.source c a) := by
  obtain ⟨chosen,held⟩ := admittedPinnedFrames_with G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries Q real
  exact ⟨chosen,fun c a => ⟨held c a,(chosen.frame c a).reportCutsOn fixed S (chosen.builder c a) (chosen.source c a)⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalAdmittedSourceCuts
import OAI.Computability.BorderVNP.DiagonalSelectedLookupWriterLabel
import OAI.Computability.BorderVNP.DiagonalCalendarCheckedOperation
import OAI.Computability.BorderVNP.DiagonalCalendarSourceCellMarks
import OAI.Computability.BorderVNP.DiagonalSignedCalibratedWriters
import OAI.Computability.BorderVNP.DiagonalCandidateReturnedScan
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerTask
import OAI.Computability.BorderVNP.DiagonalEmittedReportFrame
import OAI.Computability.BorderVNP.DiagonalSignedCorePacketOwners
import OAI.Computability.BorderVNP.DiagonalChargedPostProjection
import OAI.Computability.BorderVNP.DiagonalFundedWriterCableIndex
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.DiagonalCalendarSortedOutputWords
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerNetwork
import OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom
import OAI.Computability.BorderVNP.DiagonalCalendarMeanPairCapacity

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalPinnedLookupSiteSelection.lean
section

/-! # A single lookup publication for each member of the admitted broadcast family -/

namespace OAI
namespace Computability
namespace BorderVNP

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

/-- Select lookup publications over all admitted raw broadcasts. Each source
readback and unscreened report cut uses the actual builder on the same
chosen wire, and the typed publication keeps the corresponding site family. -/
theorem admittedPinnedFrames_with_publications
    (Publication : ∀ (c : CheckedBroadcast ar) (_ : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header), PF(c.val,wire,same) → Type*)
    (K : ∀ (c : CheckedBroadcast ar) (ok : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header) (F : PF(c.val,wire,same)), F.Builders fixed id owners →
        Publication c ok wire same F → Prop)
    (real : ∀ (c : CheckedBroadcast ar) (ok : allowed c.val),
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧
          ∃ sites : Publication c ok wire same F, K c ok wire same F B sites) :
    ∃ chosen : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries,
      ∃ sites : ∀ (c : CheckedBroadcast ar) (ok : allowed c.val), Publication c ok (chosen.wire c.val)
        (chosen.extent c.val) (chosen.frame c ok), ∀ (c : CheckedBroadcast ar) (ok : allowed c.val),
        K c ok (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c ok) (chosen.builder c ok) (sites c ok) ∧
        (chosen.frame c ok).ReportCutsOn fixed S (chosen.builder c ok) (chosen.source c ok) := by
  classical
  let retain c ok wire same F B := ∃ sites : Publication c ok wire same F, K c ok wire same F B sites
  obtain ⟨chosen,valid⟩ := admittedPinnedFrames_with_report_cuts G args live L fixed hw size base fit ar width U ib hb sb
    pinWidth id owners S rawPin profile claim allowed template entries retain real
  exact ⟨chosen,fun c ok => (valid c ok).1.choose,fun c ok => ⟨(valid c ok).1.choose_spec,(valid c ok).2⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPinnedRouteReadback.lean
section

/-! # A checked route with the exact chosen native publication at every admitted broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    {G : Wiring R r t d link inner n Edge} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {L : WireLayout (R+1) r link} {fixed : Block (R+1)}
    {hw : 0<w} {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    {ar : CubeArena.Layout}
local_atom "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable {width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally}
    {gen : Fragment IO}
    {U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w}
    {ib hb sb : Fin (R+1) → ℕ}
    {pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {S : SourceReports ar owners} {rawPin : Fin d → Bool}
    {profile : Fin reserve → Bool} {claim : Fin ((R+1)*dim*tally) → Bool}

local_atom "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local_atom "head" => fun c : RawBroadcast ar => (p(c)).bits
local_atom "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
local notation3 (prettyPrint := false) "PF(" c "," wire "," same ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit ar width U ib hb sb pinWidth rawPin profile claim c wire same
variable {allowed : RawBroadcast ar → Prop} {template : DiagonalTallyPacketEmit.Frame} {entries : ℕ}


set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

/-- A decoder supplied with its own per-broadcast native builders and its
successful public tests. Each returned publication and report cut belongs to
the frame selected once for that very broadcast. -/
noncomputable def checkedReadbackOfPinnedBuilders {Passed : Prop} {Result : Sort*}
    (route : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries → Passed → Result)
    {Publication : ∀ (c : CheckedBroadcast ar) (_ : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header), PF(c.val,wire,same) → Type*}
    {K : ∀ (c : CheckedBroadcast ar) (ok : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header) (F : PF(c.val,wire,same)), F.Builders fixed id owners →
        Publication c ok wire same F → Prop}
    (real : ∀ (c : CheckedBroadcast ar) (ok : allowed c.val),
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧
          ∃ sites : Publication c ok wire same F, K c ok wire same F B sites) (checks : Passed) :
    Diagonal.CheckedRouteReadback route
      (fun chosen => ∀ (c : CheckedBroadcast ar) (ok : allowed c.val),
        Publication c ok (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c ok))
      (fun chosen sites => ∀ (c : CheckedBroadcast ar) (ok : allowed c.val),
        K c ok (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c ok) (chosen.builder c ok) (sites c ok) ∧
        (chosen.frame c ok).ReportCutsOn fixed S (chosen.builder c ok) (chosen.source c ok)) := by
  exact Diagonal.CheckedRouteReadback.ofReturns route
    (admittedPinnedFrames_with_publications G args live L fixed hw size base fit ar width U ib hb sb pinWidth
      id owners S rawPin profile claim allowed template entries Publication K real) checks

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarCandidateEmissionInputs.lean
section

/-! # The emitted address, gate count and original header on a returned calendar candidate -/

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
open scoped Classical BorderVNP.Epoch.Cube

attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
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

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype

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

local_atom "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "names₁" => (cal.frozenWitness).routedFine position
local_atom "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "route₁" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u route₁
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local_atom "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))

open CellMacro.Generator RoutingISA.CompactMachine

local_atom "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local_atom "board₁" => Fintype.card (Board.Physical (pairedTableParameters (l+1) (size₁))
  (budget₁+6) w₁ (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local_atom "guessBoard" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) (size₁)))
  reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
local_atom "ordinary₁" => SignedTaskArena.withOrdinary blank₁ (fun _ => selectedTask) initial₁
  (fun _ => origin₁) (fun _ => 0) (fun _ => board₁) (fun _ => guessBoard) (fun _ => reader.gates)
local_atom "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)

open Packing.RoutingOutputs


open RoutingISA.Evaluator.SignedPrep BorderVNP.Cube Physical

private theorem zero_suffix_le (cables cells entries live payload spare : ℕ) :
    TerminalCells.signedGridOutputCount cables cells entries live 37 0 ≤
      TerminalCells.signedGridOutputCount cables cells entries live 37 payload+spare := by
  dsimp only [TerminalCells.signedGridOutputCount]
  omega

/-- At a candidate retained by the selection of the real geometry return,
its own recorded gate packet supplies the public origin and all native tables.
This gives the initial address and emission capacity for the reporter before
the report allocation and the argument return are inspected. -/
theorem SignedCalendarAt.frozenCandidateEmissionInputs
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) (u : Fin (R₁+1))
    {copy : BroadcastFrame} {advice : AdviceLayout} {headerBits : List Bool}
    {machine : TeamOpcode.Macros w₁ 8} {reg : Bank w₁} {before after : Memory w₁}
    {size : ℕ} {g : Fin size → Bool}
    {fields : Pins.ProcessorFields ((initial₁).operands u ad₁ (packet₁ u)).layout}
    (held : BootResidence (F:=fields) initial₁ u ad₁ (packet₁ u) copy advice
      ((physical₁).publicWords u) machine headerBits before reg g after)
    {ar : CubeArena.Layout} {D₀ : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {budget dim : ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R₁+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R₁+1)}
    {pins : Pins.Layout} {cellFields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w₁} {mac : TeamOpcode.Macros w₁ 8}
    {bank : Bank w₁} {mem : Memory w₁} {I : Type*} [Fintype I]
    {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {Port Operand : Type*} {widths : Port → ℕ} {net : Network dim Port widths}
    {cell : net.Site → Fin ar.cells} {recv : Operand → Fin ar.cells} {span : Operand → ℕ}
    (site : CandidateSite (X:=budget) ar D₀ pp lp word owner decl group (initial₁).frame (initial₁).next pins
      cellFields f guess pub mac bank mem host key sizes net cell recv span)
    {old : Fin 81 → Word w₁} {offset stride ctrl pad used cost : ℕ} {claims : List (List Bool)}
    {profile : Fin cap₁ → Bool} {out : Bank w₁}
    (attained : site.OnReturn old fresh₁ (table₁).size (located₁).outputs w₁ offset stride ctrl
      (List.ofFn profile) claims pad out after used cost) :
    let t := selectedTask
    let d := dir₁
    let fresh := (initial₁).next+7*d.candidates
    let origin := origin₁
    site.fresh=fresh ∧
      origin = Allocation.dest fresh site.profile.length site.gates site.outputs site.width ∧
      TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ site.outputs ∧
      Header (pub 0).val origin t.cube.cables t.cube.cells d.entries (readings site.geometry) := by
  intro t d fresh origin
  have dirs : directory₁=d := (cal.frozenSourceRoom grid qpos position chart reader chargeFit).1
  have same : fresh₁=fresh := congrArg (fun v : Directory.Layout => (initial₁).next+7*v.candidates) dirs
  refine ⟨attained.first.trans same,?_,?_,?_⟩
  · rw [attained.copiedProfile,List.length_ofFn,attained.gateCount,attained.outputCount,attained.fieldWidth]
    exact congrArg (fun base => Allocation.dest base cap₁ (table₁).size (located₁).outputs w₁) same
  · rw [attained.outputCount]
    obtain ⟨wp,wd,chunks,arity,_⟩ := cal.locatedGateTable_finishShape grid qpos position initial₁
    have nc : t.cube.cells=CoverScale.sites (Cube D) (EnrichedOuter.depth S ((d₁)+1) T₁) := by
      change CoverScale.sites (Cube D) (EnrichedOuter.depth S _ T₁)=_
      rw [grid.depth_eq]
    have ne : t.cube.cables=(boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles := by
      change (boundary S _ T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) _)=_
      rw [grid.depth_eq,grid.tiles_eq,Nat.mul_assoc]
      rfl
    rw [ne,nc,arity]
    change TerminalCells.signedGridOutputCount _ _ J₁ ((R₁+1)*tiles) 37 0 ≤ _
    exact zero_suffix_le ..
  · rw [site.origin,attained.geometryMemory]
    exact (cal.frozenResidence_routingHeader grid qpos position chart reader chargeFit routing u held).1

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPlannerReportGeometryInputs.lean
section

/-! # The registered geometry header and range on the signed planner -/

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
open scoped Classical BorderVNP.Epoch.Cube

attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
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

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype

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

local_atom "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "names₁" => (cal.frozenWitness).routedFine position
local_atom "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "route₁" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u route₁
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local_atom "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))

open CellMacro.Generator RoutingISA.CompactMachine

local_atom "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local_atom "board₁" => Fintype.card (Board.Physical (pairedTableParameters (l+1) (size₁))
  (budget₁+6) w₁ (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local_atom "guessBoard" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) (size₁)))
  reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
local_atom "ordinary₁" => SignedTaskArena.withOrdinary blank₁ (fun _ => selectedTask) initial₁
  (fun _ => origin₁) (fun _ => 0) (fun _ => board₁) (fun _ => guessBoard) (fun _ => reader.gates)
local_atom "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)

open Packing.RoutingOutputs


open RoutingISA.Evaluator.SignedPrep BorderVNP.Cube Physical

/-- The original candidate's geometry return supplies the destination,
output capacity and header for the planner's own cable and cell rectangle. -/
theorem SignedCalendarAt.frozenPlannerReportGeometryInputs
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) (u : Fin (R₁+1))
    {copy : BroadcastFrame} {advice : AdviceLayout} {headerBits : List Bool}
    {machine : TeamOpcode.Macros w₁ 8} {reg : Bank w₁} {before after : Memory w₁}
    {size : ℕ} {g : Fin size → Bool}
    {fields : Pins.ProcessorFields ((initial₁).operands u ad₁ (packet₁ u)).layout}
    (held : BootResidence (F:=fields) initial₁ u ad₁ (packet₁ u) copy advice
      ((physical₁).publicWords u) machine headerBits before reg g after)
    {ar : CubeArena.Layout} {D₀ : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {budget dim : ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R₁+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R₁+1)}
    {pins : Pins.Layout} {cellFields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w₁} {mac : TeamOpcode.Macros w₁ 8}
    {bank : Bank w₁} {mem : Memory w₁} {I : Type*} [Fintype I]
    {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {Port Operand : Type*} {widths : Port → ℕ} {net : Network dim Port widths}
    {cell : net.Site → Fin ar.cells} {recv : Operand → Fin ar.cells} {span : Operand → ℕ}
    (site : CandidateSite (X:=budget) ar D₀ pp lp word owner decl group (initial₁).frame (initial₁).next pins
      cellFields f guess pub mac bank mem host key sizes net cell recv span)
    {old : Fin 81 → Word w₁} {offset stride ctrl pad used cost : ℕ} {claims : List (List Bool)}
    {profile : Fin cap₁ → Bool} {out : Bank w₁}
    (attained : site.OnReturn old fresh₁ (table₁).size (located₁).outputs w₁ offset stride ctrl
      (List.ofFn profile) claims pad out after used cost) :
    let t := cal.frozenPlannerTask grid qpos position chart reader chargeFit
    let d := dir₁
    let origin := origin₁
    origin=Allocation.dest site.fresh site.profile.length site.gates site.outputs site.width ∧
      TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ site.outputs ∧
      Header (pub 0).val origin t.cube.cables t.cube.cells d.entries (readings site.geometry) := by
  have inputs := cal.frozenCandidateEmissionInputs grid qpos position chart reader chargeFit routing u held site attained
  let geometric := cal.frozenEarlyTask grid qpos position chart reader chargeFit
  let planned := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  let equal := geometric.symm.trans planned
  exact ⟨inputs.2.1.trans (congrArg (fun start => Allocation.dest start site.profile.length
    site.gates site.outputs site.width) inputs.1.symm),
    (congrArg (fun t : SignedTaskArena.Layout => TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells
      (dir₁).entries ((dir₁).teams*(dir₁).sites) 37 0 ≤ site.outputs) equal).mp inputs.2.2.1,
    (congrArg (fun t : SignedTaskArena.Layout => Header (pub 0).val origin₁ t.cube.cables t.cube.cells
      (dir₁).entries (readings site.geometry)) equal).mp inputs.2.2.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarFundedWriterInputs.lean
section

/-! # The named writer inputs of the funded signed seed plan -/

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
set_option maxRecDepth 8200
set_option maxHeartbeats 4400000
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

local_atom "tiles" => GridHosts.tileCount axes (d₁)
local_atom "J₁" => (fan S)^T₁*tiles
local_atom "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local_atom "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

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
local_atom "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

local_atom "scalarIDs" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "ids" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "labelIDs" => (ParseTable.numberedLabelEquiv ord l size₁).toEmbedding.trans Fin.valEmbedding
local_atom "bounds" => cal.frozenSpliceBounds grid
local_atom "seeds" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val
local_atom "words" => (geoSeed).eval x₁
local_atom "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F
local notation3 (prettyPrint := false) "leafAt(" vs ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs x₁
local notation3 (prettyPrint := false) "histAt(" vs ")" => (packHistory (leafAt(vs)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "coreAt(" vs "," h ")" =>
  (plan₁).signedCoreDirectory prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p.privateGap
local notation3 (prettyPrint := false) "netAt(" vs "," h ")" =>
  EnrichedTape.network (pins := pins₁) prog₁ (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (leafAt(vs)) rfl h
open Packing.RoutingOutputs Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
/-- The terminal cable names index precisely the planner's padded array. -/
theorem SignedCalendarAt.frozenFundedCableCount (values : matrices) (hist : histAt(values)) :
    (coreAt(values,hist)).edgeRows=(cal.frozenPlannerTask grid qpos position chart reader chargeFit).cube.cables :=
  congrArg (fun task : SignedTaskArena.Layout => task.cube.cables)
    (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
/-- The topology, numerical field bound and routing image at the funded seed
use its actual core cell and site rows, including the original host and live-port maps. -/
noncomputable def SignedCalendarAt.frozenFundedWriterInputs (values : matrices) (hist : histAt(values))
    (ram : ℕ → ℕ) (packet : cal.frozenPacketImage grid qpos position chart reader chargeFit values hist ram) :=
  let N := netAt(values,hist)
  let core := coreAt(values,hist)
  let original := originalDescriptionRows (plan₁).compiled.machine (leafAt(values)) hist dir₁ rfl order₁
  let live := (Equiv.refl (FreeBlock R₁ tiles)).toEmbedding
  let topology := (cal.frozenWriterTopology grid qpos position chart reader chargeFit values hist).down
  let same := cal.frozenFundedCableCount grid qpos position chart reader chargeFit values hist
  let restored := (plan₁).frozen_routing_image tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ values
    x₁ hist dir₁ grid.sites_pos _ _ _ _ packet.1
  PLift.up (fundedWriterCableIndex (N:=N) (cell:=core.cell) (sites:=core.siteID) (edges:=core.edgeID)
    (ports:=core.portID) (old:=core.siteID ∘ original) (live:=core.portID ∘ live ∘ finProdFinEquiv.symm)
    same topology.1 (fun _ => rfl) topology.2 restored)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPlannerReportRankInputs.lean
section

/-! # The six ranked report fields at the planner's installed control address -/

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
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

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


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local_atom "plan₁" => cal.seed.choose
local_atom "wr₁" => cal.seed.choose_spec.choose
local_atom "inputs₁" => grid.packet_inputs φ q adv c charge factor coeff cal.output
  (tape₁) (grid.template_directory (pins₁) (geo₁)).1 grid.link_eq.symm (order₁) position description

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
local_atom "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories


local_atom "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "emission₁" late => cal.locatedEmitter grid position (initial₁) late
local_atom "names₁" => (cal.frozenWitness).routedFine position
local_atom "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false
local_atom "base₁" => (plan₁).frozenStart (tape₁) (order₁) position Unit
local_atom "widths₁" => fun i => Fintype.card (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local_atom "slots₁" => fun i => Fintype.equivFin (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local_atom "head₁" => WorkWords.grouped (CoverScale.sites (Cube D) (d₁+1))
  (copies₁*GridHosts.inputBlockWidth (r₁) (l+1) axes d₁)
local_atom "key₁" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d₁))
local_atom "fmt₁" => Boundary.seedFormat (tape₁) (order₁) position copies₁
local_atom "steps₁" => (plan₁).compiled.tapeSteps (fmt₁) (head₁) (key₁) wr₁ hm
local_atom "hist₁" => compile steps₁ T₁ le_rfl (repeatLeaf (fan S) base₁ T₁)
local_atom "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local_atom "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local_atom "readOrder" => broadcastOrder (fan S) widths₁ slots₁ T₁
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁
local_atom "geoSeed" => ((plan₁).execute (tape₁) (order₁) position Unit).choose
local notation3 (prettyPrint := false) "code₁" v => (plan₁).compiled.machine.nativeCode (seed₁ v) geoSeed x₁ rfl widths₁ slots₁ fit₁

local_atom "num₁" => (fun z : paid.Entry => cube.scalarNumber paid (.inl z))

open Packing.RoutingOutputs BottomReports CellPacketGeometry TerminalCells

local_atom "hooks₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local_atom "fresh₁" => (initial₁).next+7*(dir₁).candidates
local_atom "dest₁" => Allocation.dest fresh₁ cap₁ ceiling₁ (located₁).outputs w₁
local_atom "short₁" => 60*logWidth (r₁) (l+1)
local_atom "live₁" => (R₁+1)*tiles
local_atom "shape₁" => boundaryShape S (d₁+1) T₁
local_atom "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local_atom "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local_atom "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local_atom "tpl₁" =>
  CellPacketGeometry.History.template sources₁ last₁ (scheduledBoxes dir₁ rfl num₁ grid.sites_pos)
    (cal.frozenPacketTags grid position).1 (cal.frozenPacketTags grid position).2
    (FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))
    (FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))

local_atom "controlBase₁" => controlsBase dest₁ cables₁ cells₁ J₁ live₁
local_atom "sortedBase₁" => descriptorBank (controlBase₁+37) (tpl₁).publicDepth


open CellPacketGeometry.History.Native

local_atom "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
local_atom "reported" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "origin" => Allocation.dest ((initial₁).next+7*(reported).candidates)
  cap₁ ((located₁).raw.reserve ceiling₁).size (located₁).outputs w₁
local_atom "ctl" => controlsBase origin (planner).cube.cables (planner).cube.cells
  (dir₁).entries ((dir₁).teams*(dir₁).sites)

/-- The selected argument readback and the emitted marker layout reach the
same control address on the original published report. -/
theorem SignedCalendarAt.frozenPlannerReportControl : ctl=controlBase₁ := by
  have goalOrigin := (cal.frozenIssuedPlacement grid qpos position chart reader chargeFit).2.2.1
  have cableCount : (planner).cube.cables=cables₁ := by
    rw [←cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit]
    rfl
  have cellCount : (planner).cube.cells=cells₁ := by
    rw [←cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit]
    rfl
  rw [goalOrigin,cableCount,cellCount]
  rfl

/-- Read the original sorted and padded spans, all stop markers, the native
inverse ranks and their order at the control address loaded by the planner. -/
theorem SignedCalendarAt.frozenPlannerReportRankInputs
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {ram : ℕ → ℕ}
    (marked : cal.frozenIssuedMarkers grid qpos position chart reader chargeFit values history ram) :
    let dir := cal.frozenIssuedDirectory grid qpos position chart reader chargeFit values history
    let ptr := fun i : Fin J₁ => (Sum.inl (Sum.inr i) : (tpl₁).Fields)
    ∀ team frame offsets live ports,
      let rows := (planner).controlRows team frame offsets ctl live ports
      let sorted := descriptorBank (ctl+37) (tpl₁).publicDepth
      rows.sorted=sorted ∧ rows.padded=2^(tpl₁).chunkDepth ∧
        rows.stops=(planner).cube.cells+1+(Schema.coords (dir.referenceRows ptr).length).length ∧
        sorted+2*(2^(tpl₁).chunkDepth)≤(planner).cube.header.header ∧
        (∀ j : Fin (2^(tpl₁).chunkDepth), ram (sorted+(2^(tpl₁).chunkDepth+j.val))<2^(tpl₁).chunkDepth) ∧
        DescriptorRanks ((planner).cube.cells+1) rows.stops (tpl₁).chunkDepth rows.sorted ram := by
  have same : task₁=planner := (cal.frozenEarlyTask grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)
  rw [cal.frozenPlannerReportControl grid qpos position chart reader chargeFit,←same]
  exact cal.frozenIssuedRankInputs_of_markers grid qpos position chart reader chargeFit values history marked

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarLookupHostCapacity.lean
section

/-! # Cell capacity on the installed planner's selected history -/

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
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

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
local_atom "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter Diagonal.CellEntries

attribute [local instance] portFintype
local_atom "plan₁" => cal.seed.choose
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local_atom "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "names₁" => (cal.frozenWitness).routedFine position
local_atom "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag₁ sites₁ edges₁ ports₁ v x₁
local_atom "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "free₁" => (physical₁).enrichedFree (prog₁) (program₁) (l+1) ec₁ ℓ₁
local_atom "task₁" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)

local_atom "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit

/-- The supplied words, private gap, and all original descriptions assigned to
one cell of the selected history fit its allocated stride in the lookup planner. -/
theorem SignedCalendarAt.frozenLookupHostCapacity
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    ∀ c, Packing.CellAddresses.suppliedSize (netAt[values,history]) (cellsAt[values,history]) c+
      (task₁).p.privateGap+(∑ j : Fin (dir₁).entries,
        if (cellsAt[values,history]) ((hostsAt[values,history]) j)=c then (dir₁).description else 0)
        ≤ (planner).cube.cellStride := by
  intro c
  exact ((cal.frozenSites_publish_cells grid qpos position chart reader chargeFit values history c).1).trans_eq
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cellStride)
      (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarSlottedWriterRoom.lean
section

/-! # Cable and publication bounds before the frozen candidate runs -/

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
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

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
local_atom "X₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)

open Packing.RoutingOutputs


/-- The original seven-word publication lies before the geometry destination,
and all five cable words per edge lie before the cube header. These ranges
hold at the fixed calendar before a candidate exterior is selected. -/
theorem SignedCalendarAt.frozenSlottedWriterRoom
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) :
    let ar := (cal.frozenTask grid qpos position chart reader chargeFit).cube
    let dir := cal.frozenDirectory
    let tab := located₁
    let fresh := (initial₁).next+7*dir.candidates
    let dest := Allocation.dest fresh cap₁ (tab.raw.reserve ceiling₁).size tab.outputs w₁
    fresh ≤ dest ∧ dest < 2^w₁ ∧ dest + 5*ar.cables ≤ ar.header.header := by
  intro ar dir tab fresh dest
  have dimensions := cal.frozenArgumentPublicationRoom grid qpos position chart reader chargeFit routing
  have controls := (cal.locatedGateTable_routing grid qpos position chart reader chargeFit routing).2.2.1
  exact ⟨dimensions.1, dimensions.2.1, RoutingOutputs.cableEnd_of_controls controls⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarFundedDirectoryRoom.lean
section

/-! # Bounds for the issued writer at the startup geometry address -/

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
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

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
local_atom "X₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)

open Packing.RoutingOutputs


/-- The numeric guards for the original sparse report use the directory of
the recorded program and the address produced from its startup arena. -/
structure FundedDirectoryRoom (dir : Packing.Directory.Layout) (task : SignedTaskArena.Layout)
    (loadBase issued reportOrigin w : ℕ) : Prop where
  /-- Both literal descriptions give the same allocated geometry address. -/
  origin : issued = reportOrigin
  /-- The seven words for each directory candidate fit before the emitted geometry. -/
  reserved : loadBase + 7 * dir.candidates ≤ issued
  /-- The geometry destination fits in one native word. -/
  originFit : issued < 2^w
  /-- The cable records at that destination precede the native cube header. -/
  low : issued + 5 * task.cube.cables ≤ task.cube.header.header
  /-- At least one half-literal word is available to each private row. -/
  literalPos : 0 < dir.literal / 2
  /-- Each stored description fits inside that half-literal. -/
  shortDescription : dir.description ≤ dir.literal / 2
  /-- The planner's cell count fits in one word. -/
  wordCells : task.cube.cells ≤ 2^w
  /-- Each planner cell's stride fits in one word. -/
  wordStride : task.cube.cellStride ≤ 2^w

set_option maxHeartbeats 3200000 in
/-- Reconcile the issued geometry's startup literal with the program literal
and transfer both word bounds to the same planner used by the report. -/
theorem SignedCalendarAt.frozenFundedDirectoryRoom
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) :
    let issued := freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
      (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
    let report := cal.frozenDirectory
    let dest := fun d : Packing.Directory.Layout => Allocation.dest ((initial₁).next+7*d.candidates)
      cap₁ ((located₁).raw.reserve ceiling₁).size (located₁).outputs w₁
    FundedDirectoryRoom report (cal.frozenPlannerTask grid qpos position chart reader chargeFit)
      (initial₁).next (dest issued) (dest report) w₁ := by
  intro issued report dest
  have spans := cal.frozenSourceRoom grid qpos position chart reader chargeFit
  have same : issued = report := spans.1
  have physical := cal.frozenSlottedWriterRoom grid qpos position chart reader chargeFit routing
  have limits := (cal.frozenArgumentPublicationRoom grid qpos position chart reader chargeFit routing).2.2
  have planner := (cal.frozenEarlyTask grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)
  have literal : 0 < report.literal / 2 :=
    (congrArg (fun d : Packing.Directory.Layout => 0 < d.literal / 2) same).mp spans.2.2.2.2.2.1
  have width : report.description ≤ report.literal / 2 :=
    (congrArg (fun d : Packing.Directory.Layout => d.description ≤ d.literal / 2) same).mp
      spans.2.2.2.2.2.2.2.2.1
  have planRoom : FundedDirectoryRoom report (cal.frozenTask grid qpos position chart reader chargeFit)
      (initial₁).next (dest report) (dest report) w₁ :=
    ⟨rfl, physical.1, physical.2.1, physical.2.2, literal, width,
      limits.2.2.2.2.1, limits.2.2.2.2.2.1⟩
  exact (congrArg₂ (fun (t : SignedTaskArena.Layout) (addr : ℕ) =>
    FundedDirectoryRoom report t (initial₁).next addr (dest report) w₁) planner
    (congrArg dest same).symm).mp planRoom

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarLookupHostAddressBounds.lean
section

/-! # The attained writer's host directory and five physical cable words -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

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
local_atom "task₁" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "issued" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "cubeEntries" => BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width

local_atom "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
local_atom "origin" => Allocation.dest ((initial₁).next+7*(issued).candidates)
  cap₁ (table₁).size (located₁).outputs w₁
local_atom "resolved" => Allocation.dest ((initial₁).next+7*(dir₁).candidates)
  cap₁ (table₁).size (located₁).outputs w₁

open Packing.RoutingOutputs

/-- The shared host source has room for every stamped ordinal before the
geometry destination. The entire five-word cable rectangle ends by the cube
header, at a word-representable starting address. -/
theorem SignedCalendarAt.frozenLookupHostAddressBounds
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) :
    (initial₁).next+7*(dir₁).candidates≤origin ∧
      origin+5*(planner).cube.cables≤(planner).cube.header.header ∧ origin<2^w₁ := by
  have data := cal.frozenSlottedWriterRoom grid qpos position chart reader chargeFit routing
  change (initial₁).next+7*(dir₁).candidates≤resolved ∧ resolved<2^w₁ ∧
    resolved+5*(task₁).cube.cables≤(task₁).cube.header.header at data
  have directory := (cal.frozenIssuedPlacement grid qpos position chart reader chargeFit).1
  have destination : origin=resolved := by rw [directory]
  have dim : task₁=planner :=
    (cal.frozenEarlyTask grid qpos position chart reader chargeFit).symm.trans
      (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)
  rw [destination,←dim]
  exact ⟨data.1,data.2.2,data.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarLookupHostWords.lean
section

/-! # Word widths of the host on the selected frozen calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit.Fields

variable {s e p cells depth k w : ℕ} {σ : Type*}

/-- The bit width of an owner in this physical field. -/
abbrev ownerWidth (_ : Fields s e p cells depth k w σ) : ℕ := k

/-- The bit width of a cable, auxiliary, or port width in this physical field. -/
abbrev fieldWord (_ : Fields s e p cells depth k w σ) : ℕ := w

end Packing.CellAddressCircuit.Fields

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule TeamScales TeamContraction ProcessorSlots
open VPVNP FieldProcessor RoutingISA GeometryAdvice GeometryFrameEncoding
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 8200
set_option maxHeartbeats 4000000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))
    (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

/-- The issued geometry's owner and field words fit the native machine. The
original directory and planner arena use the same word for every host index. -/
theorem SignedCalendarAt.frozenLookupHostWordBounds (values : _) (hist : _) :
    let field := (cal.frozenReportGeometry oper.grid qpos position chart reader chargeFit values hist).1
    let w := b.physical.word (l+1)
    let dir := cal.frozenDirectory
    let arena := (cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit).cube
    field.ownerWidth ≤ field.fieldWord ∧ field.fieldWord ≤ w ∧ b.physical.teamsPred (l+1)+1 ≤ 2^w ∧
      stretch b.ρ (l+1) ≤ 2^w ∧ dir.fields ≤ 2^w ∧ dir.literal < 2^w ∧
      arena.cells ≤ 2^w ∧ arena.cellStride ≤ 2^w := by
  intro field w dir arena
  have short := (cal.frozenPacketInputs oper.grid position oper.grid.sites_pos).2.1.2.2.2.1
  have room := cal.frozenArgumentPublicationRoom oper.grid qpos position chart reader chargeFit oper.routing
  have layout := (cal.frozenEarlyTask oper.grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit)
  obtain ⟨_, _, teams, processors, fields, literal, cells, stride, _, _⟩ := room
  exact ⟨short, le_rfl, teams, processors, fields, literal,
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cells) layout) ▸ cells,
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cellStride) layout) ▸ stride⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

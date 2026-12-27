-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Porting.Calendar
import OAI.Computability.BorderVNP.DiagonalCalendarPhysicalLookup
import OAI.Computability.BorderVNP.DiagonalPublishedWriterApplication
import OAI.Computability.BorderVNP.DiagonalRecordedGeometryTerm
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerNetwork
import OAI.Computability.BorderVNP.DiagonalSelectedLookupProjections
import OAI.Computability.BorderVNP.DiagonalIssuedEnumerations
import OAI.Computability.BorderVNP.DiagonalReturnedVisitTail

set_option cleanup.letToHave false

/-! # The physical writer of a returned calendar candidate

The native pin and the directory and shared writer returns determine the
published writer for the request issued at that prefix. The calculation
applies to every retained frame on the original calendar sites. -/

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

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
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
local_atom "located₁" => cal.locatedGateTable oper.grid qpos position (initial₁)
local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites oper.grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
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
local_atom "bounds₁" => cal.frozenSpliceBounds oper.grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
local_atom "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "elig(" vs "," hist ")" =>
  (plan₁).signedBroadcastAllowed prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property free₁ oper.grid.count (bounds₁).2.1 hist cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁

local notation3 (prettyPrint := false) "packet(" vs "," hist ")" =>
  (plan₁).signedPackets oper.grid.count tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property cube scales.α ξ₁ (bounds₁).1
    (geo₁).literalSize (bounds₁).2.2 (bounds₁).2.1 number₁ (selectedTask).p.privateGap hist

open VPVNP.BurstRAM RoutingISA.CompactMachine
local_atom "wired₁" => CellEntries.SewnTape.wiring prog₁ (geo₁).fits free₁ pins₁
local notation3 (prettyPrint := false) "digits(" bits ")" => ((wired₁).jointGuess (fun u => (addresses u).ibase)
  (fun u => (addresses u).hbase) (fun u => (addresses u).starbase)).symm bits

open Lean Meta Elab Term in
/-- Read the site or cable enumeration stored in this returned lookup. -/
elab (name := retainedSiteInventory) "retainedInventory%" index:num source:term:max : term => do
  let chosen ← elabTerm source none
  let some stored ← whnfUntil (← inferType chosen) ``PreparationFrame.SelectedLookupSites |
    throwError "expected the selected lookup sites"
  let mut rest := (← getConstInfo ``PreparationFrame.SelectedLookupSites).type
  let mut records := #[]
  for arg in stored.getAppArgs do
    let .forallE _ domain body binder := rest | throwError "unexpected lookup parameters"
    if binder.isInstImplicit && domain.isAppOf ``Fintype then records := records.push arg
    rest := body
  let some record := records[index.getNat]? | throwError "missing selected inventory {index}"
  return record

set_option cleanup.letToHave false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 36000000 in
calendar_theorem SignedCalendarAt.publishedWriterForReturnedSites
    "Reconstruct the calendar post writer from a returned family of physical sites,
at each exterior and team, when its signed prefix has the originally issued digits." := fun
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (_allowed : (elig(values,hist)) raw.val) =>
  let p : PositiveFields cap₁ (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap
      (R₁+1) (selectedTask).dim (b.physical.tally (l+1)) := ⟨(codec(values)) hist,raw.val,claim⟩
  let shape := frameSelectionLike% (cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw _allowed)
  let live := fullPin h
  let B := (cal.frozenSites_boots oper.grid qpos position chart reader chargeFit hold₁).2.choose live
  let post := cal.frozenPlannerPostAt oper.grid qpos position chart reader chargeFit oper.post live
  fun wire same frameAt (selected : shape wire same frameAt) =>
    letI := retainedInventory% 0 selected
    letI := retainedInventory% 1 selected
    let sites := originalLookupSites% selected
    let reached := originalLookupStages% selected
    fun (origin : HeaderExterior wire p.bits) (u : Fin (R₁+1)) =>
      let site := sites origin u
      let stages := reached origin u
      let attained := stages.1.choose_spec
      let onReturn := attained.1
      let native := attained.2
      let old : HeaderExterior layout₁ p.bits := (HeaderExterior.changeLayout layout₁ wire same p.bits).symm origin
      let x := Subtype.mk old.val (cal.frozenSites_header_boot oper.grid qpos position chart reader chargeFit hold₁ live p old).choose
      let T := fun v => (B x v).start
      fun (active : PinStart.JointPrefix (planner₁).id T) (digitsAt : ∀ v, (active v).1=digits(i) v) =>
        let request := post x active u p (old.property hold₁).symm
        have originalPin : digits(i) u = (active u).1 := (digitsAt u).symm
        let geometry := (geometryFromNative% (cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit)
          oper.routing values hist u native.2.2.1 native.2.2.2.1 native.2.2.2.2.1 onReturn).down
        let receipt := issuedField% receipt site
        show Nonempty (FragmentRows.WriterPostRequest.PublishedWriter frameAt origin request.1) from
          ⟨writerAtGuess% originalPin request.2.1.symm
            (show old.val = x.val from rfl) (by rfl) (issuedField% geometryMemory onReturn) native.2.2.1
            (issuedField% directory (issuedField% projection selected)) geometry.2.2
            (issuedField% epoch site) (issuedField% published site) (issuedField% history receipt)
            ((recordedWriters% selected) origin u) stages.2.2.2.2⟩


set_option cleanup.letToHave false in
set_option maxHeartbeats 12000000 in
calendar_theorem SignedCalendarAt.publishedWriterForPhysicalLookup
    "The specific installed calendar lookup has its original physical post writer
on every returning prefix with those digits." := fun
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val) =>
  let original := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let all := cal.publishedWriterForReturnedSites oper qpos position chart reader chargeFit values h i hist claim raw allowed
  atOriginalFrame% all original

end Diagonal

end BorderVNP
end Computability
end OAI

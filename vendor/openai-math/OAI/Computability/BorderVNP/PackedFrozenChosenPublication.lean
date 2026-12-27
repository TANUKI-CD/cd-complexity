-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalCalendarPacketNumerals
import OAI.Computability.BorderVNP.PackedFrozenDirectoryPublication
import OAI.Computability.BorderVNP.PackedRetainedFields

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/PackedFrozenChosenPublication.lean
section

/-! # Publishing the chosen frozen packet on its original signed physical pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet SiteWords
set_option quotPrecheck false
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
open Diagonal DiagonalResidueRAM Branch TeamContraction.ProcessorSlots RoutingISA.Pins GeometryAdvice GeometryFrameEncoding
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

private theorem before_publication_room (a : StartupArena) {gap reserve gates outputs bits hw : ℕ}
    (room : Allocation.stop (a.next+gap) reserve gates outputs bits hw<2^hw) : a.next<2^hw ∧ 1<2^hw := by
  have head_le (fresh u k o b w : ℕ) : fresh ≤ Allocation.stop fresh u k o b w := by
    unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp
    omega
  have first := (Nat.le_add_right a.next gap).trans_lt ((head_le _ _ _ _ _ _).trans_lt room)
  exact ⟨first,(show 1≤a.next by rw [StartupArena.next_eq]; omega).trans_lt first⟩

private theorem header_positive {reserve c group cap teams num bits n : ℕ}
    (p : JointHeader.PositiveFields reserve c group cap teams num bits) (length : p.bits.length=n) : 0<n := by
  rw [←length,p.bits_length]
  unfold JointHeader.PositiveFields.width
  omega

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "w" => 60*logWidth r n
local_atom "mass" => initialMass (D:=D) n r d copies headerFactor
local_atom "V" => CoverScale.sites (Cube D) (d+1)
local_atom "extent" => copies*GridHosts.inputBlockWidth r n axes d
local_atom "header" => WorkWords.grouped V extent
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "geom" => (plan.execute G order position σ).choose.eval x
local_atom "a₀" => Boundary.seedState S G d order position copies table geom
local_atom "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local_atom "fmt" => Boundary.seedFormat G order position copies
local_atom "source" => plan.frozenStart G order position σ

local_atom "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local_atom "compiled" => plan.compiled
local_atom "steps" => (compiled).tapeSteps fmt header key wr hm
local_atom "names" => (compiled).privateSiteRows key seeds

variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local_atom "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local_atom "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local_atom "base" => (plan.execute G order position σ).choose

variable {rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local_atom "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local_atom "N₀" => (flattenPack T (s₁).pack).layout
local_atom "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local_atom "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local_atom "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local_atom "offs" => flatOffset (compiledOffset S (d+1)) T
local_atom "g₁" => inputBlockWidth r n axes d
local_atom "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local_atom "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local_atom "h₁" => attachedHosts actual Fintype.card_pos count N₀
local_atom "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local_atom "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local_atom "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local_atom "oldPort" => Flat.portRows T (privatePorts S key T)
local_atom "finalN" => finalLayout p₁ h₁
local_atom "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local_atom "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local_atom "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local_atom "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local_atom "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local_atom "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local_atom "source₂" => stagedSource F₁ source₁
local_atom "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local_atom "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local_atom "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local_atom "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local_atom "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

open private oldWire staged_old from OAI.Computability.BorderVNP.PackedNativeDemandDestination
open private profilePaths_eq from OAI.Computability.BorderVNP.PackedHistoryChosenProjectedReserved

variable (hardwareTemplate : SignedTaskArena.Layout) (desc : ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells) (ownerFits : k ≤ packetWidth)
local_atom "H₁" => boundaryShape S (d+1) T
local_atom "J₁" => (fan S)^T*tiles
local_atom "live₁" => (R+1)*tiles
local_atom "dir₁" => freeDirectory R r (actual.program.length+rTime) ell tiles g₁ J₁ desc
local_atom "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local_atom "publicDir" => {(dir₁) with sites := tiles, entries := J₁}
local_atom "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local_atom "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local_atom "roles₁" => (⟨(s₁).rows.site,edge₁⟩ : Rows actualShape finalN)
local_atom "channels" => (groupedGridRows G axes d order position copies).edge
local_atom "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local_atom "body₁" => fun j : Fin J₁ => W.seedStored position tag sites edges ports channels groups
  (order (finProdFinEquiv.symm j).2)
local_atom "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
local_atom "keep₁" => Retained.Terminal.saved (X := σ) (reserve := reserve) epochFormat

local_atom "task₁" => hardwareTemplate.withNetwork cells ((H₁).edges+(p₁).slots)
variable {qbits tagCap : ℕ} (gadgets digits : ℕ)
    (ctrlFit : ∀ i : Fin 37, (hardwareTemplate.withNetwork cells ((boundaryShape S (d+1) T).edges+
      4*(R+1)*(GridHosts.tileCount (Fintype.card (Cube D)) d))).controls i.val < 2^packetWidth)
local_atom "ctrl₁" => fun i : Fin 37 => (⟨(task₁).controls i.val,ctrlFit i⟩ : Fin (2^packetWidth))
local_atom "dataArena" => (task₁).cube.cellBank
local_atom "dataStride" => (task₁).cube.cellStride
local_atom "dataGap" => (task₁).p.privateGap
local_atom "hosts₁" => originalDescriptionRows plan.compiled.machine seed₀ q dir₁ rfl order
local_atom "livePorts" => Function.Embedding.refl (Fin (R+1) × Fin tiles)

local_atom "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local_atom "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local_atom "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local_atom "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ dataArena dataStride dataGap desc gadgets digits
local_atom "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
local_atom "tpl₁" => template scp final₁ boxes₁ hs hf priv₁ reports₁
local_atom "ptr₁" => (fun i : Fin J₁ => Sum.inl (Sum.inr i) : Fin J₁ → (tpl₁).Fields)
variable (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits)
    (dest hdr : ℕ)
local_atom "at₁" => Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁ 37
local_atom "packet₁" => (feeds₁).ordered scp final₁ boxes₁ hs hf priv₁ reports₁ keyFits keyFits sitesFit
  (Nat.lt_trans (Nat.lt_succ_self cells) keysFit) sw (fun _ => le_rfl) (fun _ => Fin.last cells) ptr₁ pad at₁ hdr
local_atom "out₁" => frozenPacketEmitter (reserve := reserve) S G order position σ actual
  count cellNumber vf cf hg short extend (dir₁) number sitePos ownerFits dataArena dataStride dataGap desc gadgets digits ctrl₁
  hs hf keyFits sitesFit keysFit sw pad dest hdr
local_atom "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local_atom "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local_atom "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local_atom "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local_atom "args₁₀" => (feeds₁).arguments read₁
local_atom "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁₀ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁
local_atom "field₁" => fun (i : Fin (roster (H₁).sites scp final₁).length) =>
  scalarArgs (cap := tagCap) scp final₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) bit₁ box₁ ((roster (H₁).sites scp final₁).get i)

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ) (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local_atom "banks" => ({bankLayout with cells := cells} : CellBanks.Layout)
local_atom "bankValid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local_atom "bankSource" => BottomReports.BundleSort.source cells bundleBits
  (BottomReports.BundleSort.geometryHeaders F₂ old₁ desc (BottomReports.BundleSort.bankConfig banks dataGap bankValid) shapes)
local_atom "packetSize" => signedGridOutputCount ((H₁).edges+4*(R+1)*tiles) cells J₁ live₁
  37 (Total (tpl₁).publicDepth (tpl₁).chunkDepth)

variable {scalar : Type} [Fintype scalar] {supplement : scalar → K} {characteristic lenPred candidate : ℕ}
    {order₂ : Fin (lenPred+1) × Bool ≃ Fin (2*(lenPred+1))}
    {field : CommonField e supplement characteristic lenPred candidate order₂} {chart : AdvisedBranch field}
    [Fact field.p.Prime] [Algebra (ZMod field.p) chart.E] {mult tally wordBits pinWidth pc routines spare sortExp : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally wordBits pinWidth)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (data : SiteData R r 64 32 wordBits spare) (fitSite : fitsWith physical 64 32 r wordBits spare R ell n sortExp)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word wordBits)
    (wireLayout : Routing.WireLayout (R+1) r ell) (ceiling : ℕ)
    (bootStripe : GeometryAdvice.Stripe) (bootBits : Fin (R+1) → List Bool)
    (descriptors : Fin ((fan S)^T*(GridHosts.tileCount (Fintype.card (Cube D)) d)) → Fin desc → Bool)
    {cubeAxes symbols cap claimsDim : ℕ} (rawHeader : JointHeader.PositiveFields reserve cubeAxes symbols cap (R+1) claimsDim tally)
local_atom "pinCount" => (pairedTableParameters (lenPred+1) candidate+2)*pinWidth
local_atom "early" => reader.startupArenaWith (n:=n) (reg:=64) physical spare ell wireLayout.header
local_atom "fresh" => (early).next+7*(dir₁).candidates
local_atom "order₁" => broadcastOrder (fan S) widths ord T
local_atom "off" => (early).literal/4

open CellMacro.Generator RoutingISA.CompactMachine
variable (gen : Fragment CellMacro.Generator.IO) (operandBase : Arg → Word wordBits) (previous : Fin 81 → Word wordBits)
    (raw team subtotalWidth bufferExtent : ℕ)
local_atom "mac₀" => install gen n (TeamSiteEvents.macros («w»:=wordBits) (siteLibrary gen) (nativeClock n))
local_atom "slot₁" => adviceOffsetWith physical r 32 64 wordBits n
local_atom "portB" => bases dest (task₁).cube.cables cells J₁
local_atom "placeB" => privateLayout (early).frame dest (task₁).cube.cables cells J₁ desc dataGap
local_atom "ctlB" => controlsBase dest (task₁).cube.cables cells J₁ live₁

local_atom "loaded₁" => S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor
local_atom "birth₁" => max 2 (max copies (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local_atom "coefficient₁" => (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
local_atom "scalar₁" => max (15*loaded₁) (H₁).sites +
    max (max birth₁ (coefficient₁*(loaded₁+1))) (max 1 (15*loaded₁))+1

include pw room hook in
set_option maxHeartbeats 64000000 in
/-- On a positive shared input bearing the original history code, the concrete
emitted cell and bundle packet drives the real directory publication. The
chosen trace, stored descriptions, receiver keys and all physical controls
refer to the same initial verifier and the same returned pin. -/
theorem frozen_chosen_publication {slope power coeff : ℕ}
    (digitsChoice : digits=packetWidth) (capChoice : tagCap=ProgramSchemas.signedTagCapacity (e:=e))
    (inputBounds : Diagonal.SignedPacketInputBounds S (d+1) T cells live₁ w packetWidth slope power coeff gadgets fmt publicDir rfl number)
    (numerals : Diagonal.FrozenPacketNumerals e number gadgets hdr packetWidth scalar₁ loaded₁)
    (installedGrid : (seed₀).val.pack.layout = (wiredGrid actual axes d order position).groupedRepeat
      (fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d) order copies) :
    let «fullSize» := packetSize+(2^bundleBits+2^bundleBits)
    let «fullEmit» := frozenPacketWithBundles (reserve := reserve) S G order position σ actual
      count cellNumber vf cf hg short extend (dir₁) number sitePos ownerFits dataArena dataStride dataGap desc gadgets digits ctrl₁ hs hf
      keyFits sitesFit keysFit sw pad dest hdr bankLayout bundleBits shapes
    let «tab» := reservedGeometryTable aug order₁ fit «fullEmit» x ceiling
    let «stripeWidth» := GeometryAdviceRate.stripeWidth
      (GeometryOutput.packetCount reserve (Table.size «tab») «fullSize» packetWidth*wordBits) r
    let «stripe» := Allocation.stripe fresh reserve (Table.size «tab») «fullSize» packetWidth off «stripeWidth»
    let «ext» := fun u : Fin (R+1) =>
      Allocation.fields (old u) fresh reserve (Table.size «tab») «fullSize» packetWidth off «stripeWidth»
    let «place» := fun u : Fin (R+1) =>
      ReaderPlacement.inArena early (valuation u) (entry u) (totals u) («ext» u)
    let «geomBits» := fun _ : Fin (R+1) => GeometryAdvice.serialized (GeometryAdvice.packet («w» := wordBits)
      fresh (Allocation.packed fresh reserve (Table.size «tab») «fullSize» packetWidth wordBits) «tab»
      (fun i => (early).broadcastBase+1+Fin.val i))
    let «site» := reader.startupSitesWith physical P data «place» fitSite (dir₁) bootStripe «stripe»
      bootBits «geomBits» descriptors wireLayout.header
    let «linkWiring» := wiringWith physical P «site» pinCount ell n sortExp fitSite
    let «args₁» := fun z : Fin (R+1) => (early).unitAddresses slot₁ (reader.packetAt («place» z))
    ∀ (packetAddress : Allocation.stop fresh reserve ceiling «fullSize» packetWidth packetWidth<2^packetWidth)
    (gateFit : (geometryTable aug order₁ fit «fullEmit» x).size≤ceiling)
    (geometryDest : Allocation.dest fresh reserve ceiling «fullSize» packetWidth=dest)
    (lenFits : rawHeader.bits.length=wireLayout.header) (wire : HeaderExterior wireLayout rawHeader.bits)
    (u : Fin (R+1)) (pin : Fin pinCount → Bool)
    (regions : JointRoom (dir₁) (freeStartWith physical r 32 64 wordBits n) spare bootStripe «stripe»)
    (copiesFit : reader.packetBitCount≤r) (wfit : packetWidth≤wordBits)
    (endFits : Allocation.stop fresh reserve ceiling «fullSize» packetWidth wordBits<2^wordBits) (encoded : code₁=rawHeader.profile)
    (hardwareLit : actual.program.length+rTime=(early).literal)
    (node : BootedPinStart gen «linkWiring» («site»).publicWords («site»).registers «args₁» pin wire.val u)
    (guess : Fin ((«linkWiring»).pinLayout u («args₁» u).ibase («args₁» u).hbase («args₁» u).starbase).guessWidth → Bool)
    (pubEq : («site»).publicWords u=((early).operands u slot₁ (reader.packetAt («place» u))).bank
      (core (withDemandBase ((task₁).routeBank (early).frame operandBase) (early).next) dest (task₁).cube.cables cells))
    (installed : (reader.packetAt («place» u)).extension=signedProfileExtension task₁ previous (dir₁) dest (task₁).cube.cables cells
      raw team subtotalWidth fresh reserve ceiling «fullSize» packetWidth off «stripeWidth»)
    (room₀ : (task₁).cube.stop<2^wordBits) (cellsFit : cells≤2^wordBits)
    (span : (early).next+7*(dir₁).candidates≤dest) (rawRoom : (early).next+7*(dir₁).candidates≤(task₁).cube.header.header)
    (rs : r≤tiles) (posR : 0<r) (positiveTail : 0<(actual.program.length+rTime)/2)
    (tail : J₁*desc≤(R+1)*r*((actual.program.length+rTime)/2))
    (localRoom : ∀ c,suppliedSize finalN cells₁ c+dataGap+(∑ j,if cells₁ (hosts₁ j)=c then desc else 0)≤(task₁).cube.cellStride)
    (globalRoom : ∀ c,suppliedSize finalN cells₁ c+dataGap+J₁*desc≤bufferExtent)
    (ctl : ctlB+8<2^wordBits)
    (wordRoom : Directory.ISA.wordBound (Directory.ISA.placementBound (dir₁) (placeB).raw (portB).livePairs bufferExtent)<2^wordBits),
    let op := reader.siteOperandsWith physical P data «place» fitSite wireLayout.header u
    let pk := reader.packetAt («place» u)
    let pub := («site»).publicWords u
    let fs := («linkWiring»).processorFields u pin wire.val op.layout.ibase op.layout.hbase op.layout.starbase
    let bc := («linkWiring»).transferFrame u wireLayout.header op.broadcastBase
    let initial := RAMMemory.initialMemory fs.header.length (TeamTapeInputEmit.headerWord wordBits fs.header)
    let timeBound := jointBudget pk.bits.length wordBits+bc.readTicks+2+
      ((pinSetup.slots+17*op.layout.count+1)+GeometryAdviceRate.ticks ceiling reserve «fullSize» packetWidth wordBits)
    let arg := adviceOffsetWith physical r 32 64 wordBits n
    ∃ pf : Pins.ProcessorFields ((early).operands u arg pk).layout, HEq pf fs ∧
      ProfilePaths (withStartup pinGeometry) op.layout.guessWidth pub mac₀ ((«site»).registers u) initial True timeBound dest
        (emittedWords aug order₁ fit «fullEmit» x code₁) (BootResidence (F:=pf) early u arg pk bc op.advice pub mac₀
          rawHeader.bits initial ((«site»).registers u)) ∧
      ∃ ret : Returns (withStartup pinGeometry) pub mac₀ ((«site»).registers u) initial,
        ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn guess ∧ traceCost ret.val.1≤timeBound ∧
        BootResidence (F:=pf) early u arg pk bc op.advice pub mac₀ rawHeader.bits initial ((«site»).registers u) guess ret.val.2.2 ∧
        (∀ i : Fin 37, readings ret.val.2.2 (ctlB+i.val)=(task₁).controls i.val) ∧
        PublishedPin task₁ dir₁ finalN cells₁ edge₁ port₁ hosts₁ livePorts early u arg pk dest dataGap bc rawHeader.bits pf
          pub mac₀ guess (node.pins guess).val.2.1 (node.pins guess).val.2.2 ret.val.2.1 ret.val.2.2
          (node.used+traceCost (node.pins guess).val.1) (traceCost ret.val.1) ∧
        let ram := readings ret.val.2.2
        Image F₂ ((s₁).rows.site ∘ hosts₁) (port₁ ∘ livePorts ∘ finProdFinEquiv.symm)
          ((source₂).eval input₁) dest ram ∧
          Published directory₁ (tpl₁).publicDepth (tpl₁).chunkDepth at₁ hdr ptr₁ ((tpl₁).arguments args₁₀ field₁) ram ∧
          (∀ i : Fin (2^bundleBits+2^bundleBits), ram (dest+packetSize+i.val) = value (fun h =>
            (CellPacketGeometry.geometry bankSource).eval ((source₂).eval input₁) (.inl (i,h)))) ∧
          ∀ c : Fin cells,
            ((directory₁).privateWires c.castSucc = FinalCell.privateBits finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val ∧
             (directory₁).reports c.castSucc = DiagonalTallyCellReports.countFields
               (FinalCell.countBase finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val) gadgets digits) ∧
            ∀ slot pb db eb scratch burst bytes,
              ((directory₁).placed c.castSucc hdr slot body₁ pb db eb scratch burst bytes).directory =
                FinalCell.directory (fun i => (cell₁ i).val) finalN (fun v => (cells₁ v).val) (s₁).rows.site edge₁ port₁
                  (fun v => (rawState v).program) c.val ((directory₁).reports c.castSucc) := by
  intro «fullSize» «fullEmit» «tab» «stripeWidth» «stripe» «ext» «place» «geomBits» «site» «linkWiring» «args₁»
    packetAddress gateFit geometryDest lenFits wire u pin regions copiesFit wfit endFits encoded hardwareLit
    node guess pubEq installed room₀ cellsFit span rawRoom rs posR positiveTail tail localRoom globalRoom ctl wordRoom
  intro op pk pub fs bc initial timeBound arg
  -- Projections avoid constructing a nested dependent eliminator for the
  -- full publication goal at each of the sixteen operand bounds.
  have packets :=
    plan.frozen_packet_operands G order position W tag sites edges ports table x wr hm seeds number widths ord fit
      actual count cellNumber vf cf hg short pw extend room hook q dir₁ sitePos cellPos
      dataArena dataStride dataGap desc gadgets digits hs hf dest hdr
      digitsChoice capChoice rfl inputBounds numerals installedGrid fresh ceiling bundleBits geometryDest packetAddress
  have sizeFit := packets.1
  have boxesFit := packets.2.2.2
  have rowsFit := boxesFit.2.2.2.2
  have addresses := rowsFit.2.2.2
  have allocated := addresses.choose_spec
  have chosen := plan.frozen_chosen_packet G order position W tag sites edges ports table x wr hm seeds number
    widths ord fit actual count cellNumber vf cf hg short pw extend room hook q dir₁ sitePos cellPos ownerFits
    dataArena dataStride dataGap desc gadgets digits ctrl₁ hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout
    bundleBits shapes reader physical P data fitSite valuation entry totals old wireLayout ceiling bootStripe bootBits
    descriptors rawHeader sizeFit packets.2.1 packets.2.2.1 boxesFit.1 boxesFit.2.1 boxesFit.2.2.1
    boxesFit.2.2.2.1 rowsFit.1 rowsFit.2.1 rowsFit.2.2.1 addresses.choose allocated.1 allocated.2.1
    allocated.2.2.1 allocated.2.2.2.1 allocated.2.2.2.2 gateFit geometryDest lenFits wire u pin mac₀
    ((«site»).registers u) regions copiesFit wfit endFits encoded
  have read := chosen.choose_spec.2
  have physicalPaths := reader.frozen_profile_chosen_paths_physical physical P data fitSite valuation entry totals old
    wireLayout plan G order position W tag sites edges ports table x wr hm widths ord fit «fullEmit» dir₁ ceiling
    bootStripe bootBits descriptors rawHeader gateFit lenFits wire u pin mac₀ ((«site»).registers u)
    regions copiesFit wfit endFits q encoded
  let pf := physicalPaths.choose
  have sameF := physicalPaths.choose_spec.1
  have all := profilePaths_eq physicalPaths.choose_spec.2 Iff.rfl rfl geometryDest rfl
  have space := before_publication_room (gap := 7*(dir₁).candidates) (reserve := reserve)
    (gates := ceiling) (outputs := «fullSize») (bits := packetWidth) early endFits
  have positive := header_positive rawHeader lenFits
  have actualOps := reader.siteOperands_arenaWith physical P data fitSite valuation entry totals «ext» wireLayout u
  have opFits := (reader.arena_fitsWith physical P data fitSite valuation entry totals «ext» wireLayout u positive
    copiesFit space.1).1
  have ready := (congrArg (fun a : PacketOperands => a.Fits wordBits) actualOps).mp opFits
  -- The two layouts have the same team and pin count. Comparing these
  -- projections avoids expanding the literals for both initialized sites.
  let widthAtPin := ((«linkWiring»).pinLayout u («args₁» u).ibase
    («args₁» u).hbase («args₁» u).starbase).guessWidth
  have sameWidth : widthAtPin = op.layout.guessWidth :=
    (show widthAtPin = (if u.val = 0 then pinCount else 0) from rfl).trans
      (show (if u.val = 0 then pinCount else 0) = op.layout.guessWidth from rfl)
  let safeAt (k : ℕ) := ProfilePaths (withStartup pinGeometry) k pub mac₀ ((«site»).registers u)
    initial True timeBound dest (emittedWords aug order₁ fit «fullEmit» x code₁)
    (BootResidence (F:=pf) early u arg pk bc op.advice pub mac₀ rawHeader.bits initial ((«site»).registers u))
  have nativePaths : safeAt widthAtPin := (congrArg safeAt sameWidth).mpr all
  have publication := plan.frozen_profile_publication G order position W tag sites
    edges ports table x wr hm seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q
    hardwareTemplate desc node early u arg pk rawHeader.bits pf op.advice operandBase previous dest dataGap bufferExtent
    raw team subtotalWidth fresh reserve ceiling «fullSize» packetWidth off «stripeWidth» guess sitePos sizeFit nativePaths
    (fun ret => ⟨(read ret).1,(read ret).2.1⟩) pubEq installed ready room₀ space.2 ownerFits wfit cellPos cellsFit span
    rawRoom rfl rfl hardwareLit rfl rs posR positiveTail tail localRoom globalRoom ctl wordRoom rfl lenFits
    (SignedTaskArena.Layout.consumer_words task₁).2.1
  let ret := publication.choose
  have recorded := publication.choose_spec
  have actualImage := plan.frozen_routing_image G order position W tag sites edges ports table x q dir₁ sitePos F₂
    ((source₂).eval input₁) dest (readings ret.val.2.2) (read ret).1
  exact ⟨pf,sameF,all,ret,recorded.1,recorded.2.1,recorded.2.2.1,recorded.2.2.2.1,
    recorded.2.2.2.2,actualImage,(read ret).2.2⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.DiagonalRoutingHeaderOperands
import OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.CubeScatterTransmissionInventory
import OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows
import OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder

-- OAI/Computability/BorderVNP/PackedFrozenPacketEmitterCharge.lean
section

/-! # Cost of the fixed signed emitter before every private verifier input -/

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
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies : ℕ}
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ] {reserve : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

local notation "w" => 60*logWidth r n
local notation "sh" => boundaryShape S (d+1) T
local notation "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) w fmt T
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "J" => (fan S)^T * tiles
local notation "g₁" => inputBlockWidth r n axes d
variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (extend : 60*logWidth r n ≤ packetWidth)
    (dir : Directory.Layout) (number : e.Entry → ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (ownerFits : k ≤ packetWidth)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J → Fin (sh).sites)
local notation3 (prettyPrint := false) "schema₁" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((sh).edges+4*(R+1)*tiles) ((R+1)*tiles) packetWidth

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ) (controls : Fin control → Fin (2^packetWidth))
    (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
    (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits) (dest hdr : ℕ)

local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "tpl₁" => template schema₁ final₁ boxes₁ hs hf priv₁ reports₁

open private oldWire from OAI.Computability.BorderVNP.PackedNativeDemandDestination

local notation3 (prettyPrint := false) "rep₀" => FinalReports.Spare.reports (C:=cells) (g:=gadgets)
  (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "priv₀" => FinalReports.Spare.priv (C:=cells) (g:=gadgets)
  (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "tpl₀" => template schema₁ final₁ boxes₁ hs hf priv₀ rep₀
local notation3 (prettyPrint := false) "packet₀" => frozenPacketEmitter (reserve:=reserve) S G order position σ
  actual count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits
  controls hs hf keyFits sitesFit keysFit sw pad dest hdr
local notation "liveCount" => (R+1)*tiles
local notation3 (prettyPrint := false) "written" => signedGridOutputCount ((sh).edges+4*(R+1)*tiles)
  cells J liveCount control (Total (tpl₀).publicDepth (tpl₀).chunkDepth)

omit [Fintype Edge] in
/-- The fixed signed emitter and all bits of its native output satisfy the
reservation charge, with the real original descriptor slots, spare cell,
absolute directory marks and widened source. The native clock is independent
of the later chart or any potentially malformed profile word. -/
theorem frozenPacketEmitter_charge (E A controlsCap : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2))
    (keyRoom : Cover.AddressCircuit.keyWidth axes (EnrichedOuter.depth S (d+1) T+1) ≤ packetWidth)
    (logs : Nat.clog 2 (routingRows sh cells J liveCount) ≤ packetWidth)
    (qFit : qbits ≤ packetWidth) (wp : (tpl₀).publicDepth ≤ packetWidth)
    (wd : (tpl₀).chunkDepth ≤ packetWidth) (wb : (tpl₀).recordDepth ≤ packetWidth)
    (wh : Nat.clog 2 ((roster (sh).sites schema₁ final₁).length+(cells+1)) ≤ packetWidth)
    (wl : Nat.clog 2 (((sh).sites+1)+(roster (sh).sites schema₁ final₁).length) ≤ packetWidth)
    (volume : sourceVolume schema₁ final₁ boxes₁ rep₀ ≤
      A*routingRows sh cells J liveCount*(logWidth r n)^(max 2 (E+2)))
    (controlsFit : control ≤ controlsCap) :
    (packet₀).size+written*packetWidth ≤
      (8*(11920000+16008100*A+controlsCap))*routingRows sh cells J liveCount*(logWidth r n)^(4*(E+2)) := by
  exact signedGridEmitter_charge (X := σ) (reserve := reserve) (Move := allowedMoves (Cube D) S.budget)
    actual (show 0 < tiles from Fintype.card_pos) count hg short sh (factorEnum D) cellNumber cf epochFmt id
    vf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁) (attachedName offs copies) FinalTies.routePresent
    extend ownerFits old₁ controls boxes₁ arena stride gap desc gadgets digits
    (fun i => oldWire (FinalTies.sewnPresent (fieldSewParams actual axes d) FinalTies.routePresent i))
    (fun _ => true) (.inr true) hs hf keyFits sitesFit (Nat.lt_trans (Nat.lt_succ_self cells) keysFit)
    sw (fun _ => le_rfl) (fun _ => Fin.last cells) (fun j => .inl (.inr j)) pad
    (Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J liveCount control) hdr
    (logWidth r n) E A controlsCap hpos nv keyRoom logs qFit wp wd wb wh wl volume controlsFit

local notation3 (prettyPrint := false) "pre" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "raw" => FieldExport.fields pre (fieldSewParams actual axes d) (attachedName offs copies)
local notation3 (prettyPrint := false) "route₀" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFmt
local notation3 (prettyPrint := false) "extent₀" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFmt true
local notation3 (prettyPrint := false) "primary" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₀ extent₀)
local notation3 (prettyPrint := false) "signedSource" => stagedSource raw primary
local notation3 (prettyPrint := false) "signedFields" => Fields.widenWidths (stagedFields raw) extend (Sum.inr false)

variable (bankLayout : CellBanks.Layout)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({ bankLayout with cells := cells } : CellBanks.Layout)
local notation3 (prettyPrint := false) "valid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "headers" => BottomReports.BundleSort.headerBanks banks signedFields (BottomReports.BundleSort.markedDepth cells J) old₁
  desc gap shapes valid


local notation3 (prettyPrint := false) "fullPacket" => frozenPacketWithBundles (reserve:=reserve) S G order position σ
  actual count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits
  controls hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout (BottomReports.BundleSort.markedDepth cells J) shapes

omit [Fintype Edge] in
/-- All gates and physical output bits of the actual signed terminal also
pay for its two marked-sort banks. The gate bound includes a further execution
of the staged source when the banks are appended to the first output frame. -/
theorem frozenPacketWithBundles_charge (E A controlsCap : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2))
    (keyRoom : Cover.AddressCircuit.keyWidth axes (EnrichedOuter.depth S (d+1) T+1) ≤ packetWidth)
    (logs : Nat.clog 2 (routingRows sh cells J liveCount) ≤ packetWidth)
    (qFit : qbits ≤ packetWidth) (wp : (tpl₀).publicDepth ≤ packetWidth)
    (wd : (tpl₀).chunkDepth ≤ packetWidth) (wb : (tpl₀).recordDepth ≤ packetWidth)
    (wh : Nat.clog 2 ((roster (sh).sites schema₁ final₁).length+(cells+1)) ≤ packetWidth)
    (wl : Nat.clog 2 (((sh).sites+1)+(roster (sh).sites schema₁ final₁).length) ≤ packetWidth)
    (volume : sourceVolume schema₁ final₁ boxes₁ rep₀ ≤
      A*routingRows sh cells J liveCount*(logWidth r n)^(max 2 (E+2)))
    (controlsFit : control ≤ controlsCap) :
    let b := BottomReports.BundleSort.markedDepth cells J
    let o := written+(2^b+2^b)
    (fullPacket).size+o*packetWidth ≤
      (8*(11920000+1500000+16008100*A+controlsCap))*routingRows sh cells J liveCount*(logWidth r n)^(4*(E+2)) := by
  intro b o
  let rows := routingRows sh cells J liveCount
  have prefixCost := frozenPacketEmitter_charge (reserve:=reserve) S G order position σ actual count cellNumber vf cf
    hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw
    pad dest hdr E A controlsCap hpos nv keyRoom logs qFit wp wd wb wh wl volume controlsFit
  have rowCap : 1+CellAddressCircuit.count (sh).sites ((sh).edges+(fieldSewParams actual axes d).slots) liveCount cells+J+liveCount ≤ rows := by
    dsimp only [rows,routingRows,fieldSewParams,Params.slots]
    rw [Nat.mul_assoc 4]
  have smallRows : 1+CellAddressCircuit.count (sh).sites ((sh).edges+(fieldSewParams actual axes d).slots) liveCount cells ≤ rows :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans rowCap)
  have sourceCost := direct_staged_cost (X:=σ) (reserve:=reserve) (Move:=allowedMoves (Cube D) S.budget)
    (factorEnum D) cellNumber cf epochFmt (fieldSewParams actual axes d) vf (@groupRow ((fan S)^T) tiles offs)
    (fun _ => copies*g₁) (attachedName offs copies) smallRows keyRoom ownerFits extend logs
  exact Retained.appendBundle_charge packet₀ signedSource banks signedFields old₁ desc gap shapes (Sum.inr true)
    hpos nv rowCap ⟨extend,ownerFits,logs⟩ prefixCost sourceCost

open Diagonal GeometryAdviceRate

variable {headerFactor multQ : ℕ} (plan : SeedPlan S n r d T copies headerFactor multQ)
    (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (widths : ℕ → ℕ)
    (ord : ∀ i, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) i ≃ Fin (widths i))

local notation "head" => grouped (CoverScale.sites (Cube D) (d+1)) (copies*g₁)
local notation3 (prettyPrint := false) "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "source₀" => plan.frozenStart G order position σ
local notation3 (prettyPrint := false) "top" => compile (plan.compiled.tapeSteps fmt head key₀ wr hm) T le_rfl
  (repeatLeaf (fan S) source₀ T)
local notation3 (prettyPrint := false) "ord₀" => broadcastOrder (fan S) widths ord T
local notation3 (prettyPrint := false) "target" => frozenPacketWithBundles (reserve:=profileReserve r n) S G order position σ
  actual count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits
  controls hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout (BottomReports.BundleSort.markedDepth cells J) shapes

/-- Lower and run the full named signed geometry program, with its selected
augmented chronological history, on the very same bounded physical table
used to compute its own absolute addresses. Both original-bundle banks,
the cell packet, the public profile and the delivery scan enter the clock. -/
theorem frozenPacketWithBundles_clock (E A controlsCap : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2)) (qpos : 1 ≤ multQ) (paid : plan.TapeWithin S wr hm)
    (keyRoom : Cover.AddressCircuit.keyWidth axes (EnrichedOuter.depth S (d+1) T+1) ≤ packetWidth)
    (logs : Nat.clog 2 (routingRows sh cells J liveCount) ≤ packetWidth)
    (qFit : qbits ≤ packetWidth) (wp : (tpl₀).publicDepth ≤ packetWidth)
    (wd : (tpl₀).chunkDepth ≤ packetWidth) (wb : (tpl₀).recordDepth ≤ packetWidth)
    (wh : Nat.clog 2 ((roster (sh).sites schema₁ final₁).length+(cells+1)) ≤ packetWidth)
    (wl : Nat.clog 2 (((sh).sites+1)+(roster (sh).sites schema₁ final₁).length) ≤ packetWidth)
    (volume : sourceVolume schema₁ final₁ boxes₁ rep₀ ≤
      A*routingRows sh cells J liveCount*(logWidth r n)^(max 2 (E+2)))
    (controlsFit : control ≤ controlsCap)
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+controlsCap)) (4*(E+2))
      n r packetWidth (R+1) tiles J (routingRows sh cells J liveCount)) (x : σ → Bool) :
    NativeGeometryReceipt (8*(11920000+1500000+16008100*A+controlsCap)) (4*(E+2)) n r packetWidth
      (R+1) tiles J top ord₀ (plan.profile_order_fits widths ord) target x := by
  let base := (plan.execute G order position σ).choose
  have measured := paid G order position base (plan.execute G order position σ).choose_spec.1
  have cardinal : Fintype.card (SeedSlot S n r d T) = broadcastWidth (fan S) widths T :=
    (Fintype.card_congr ord₀).trans (Fintype.card_fin _)
  change ((multQ*(top).size + Fintype.card (SeedSlot S n r d T) : ℕ) : ℝ) <
    r*(n:ℝ)^(92/100:ℝ) at measured
  rw [cardinal] at measured
  have packet := frozenPacketWithBundles_charge (reserve:=profileReserve r n) S G order position σ actual count cellNumber
    vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits
    sitesFit keysFit sw pad dest hdr bankLayout shapes E A controlsCap hpos nv keyRoom logs qFit wp wd wb wh wl volume controlsFit
  have size₀ : (top).size ≤ multQ*(top).size := Nat.le_mul_of_pos_left _ qpos
  have word : 1 ≤ packetWidth := nv.symm ▸ Nat.pow_pos hpos
  exact window top ord₀ (plan.profile_order_fits widths ord) target x word measured.le
    ((Nat.add_assoc ..).le.trans (Nat.add_le_add size₀ packet))

/-- Install the literal, descriptor directory, allocated byte lanes and true
branch time of the concrete scheduled packet. All serialized output words,
including the two marked-sort banks, refer to the same lowered table. -/
theorem frozenPacketWithBundles_startup (E A : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2)) (qpos : 1 ≤ multQ) (paid : plan.TapeWithin S wr hm)
    (tagFormat : tagCap=ProgramSchemas.signedTagCapacity (e:=e)) (digitFormat : digits=packetWidth)
    (qFit : qbits ≤ packetWidth)
    (inputs : SignedPacketInputBounds S (d+1) T cells liveCount w packetWidth (logWidth r n) E A gadgets
      fmt publicDir rfl number)
    (controlsFit : control ≤ 37)
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2))
      n r packetWidth (R+1) tiles J (routingRows sh cells J liveCount)) (x : σ → Bool)
    {K₀ : Type} [Field K₀] (cube : FixedCube K₀) (φ : K₀ →+* K) (char : ℕ)
    {extra degree Q a₀ b₀ j : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree Q a₀ b₀ j) (adv : ℕ → ℕ) (c adDeg factor : ℕ)
    (rEq : r=stretch b.ρ n) (wordEq : packetWidth=b.physical.word n)
    (install : SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=char) cube b (cube.signedSiteProgram e)
      adv c adDeg factor (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n) :
    let ceiling := geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
    let program := geometryTable top ord₀ (plan.profile_order_fits widths ord) target x
    let bits := BottomReports.BundleSort.markedDepth cells J
    SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=char) cube b (cube.signedSiteProgram e) adv c adDeg factor n
      program.size (program.reserve ceiling).size ceiling (written+(2^bits+2^bits)) packetWidth desc := by
  subst r packetWidth
  subst digits tagCap
  have selected := inputs sitePos
  dsimp only at selected
  rw [← Nat.mul_assoc 6 (R+1) tiles, ← Nat.mul_assoc 4 (R+1) tiles] at selected
  obtain ⟨volume,room,_,_,hs₁,hf₁,_,_,_,wp,wd,wb,wh,wl⟩ := selected
  have keyRoom := room.2.1
  have logs := room.2.2.1
  have receipt := frozenPacketWithBundles_clock S G order position σ actual count cellNumber
    vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets (b.physical.word n) controls hs hf
    keyFits sitesFit keysFit sw pad dest hdr bankLayout shapes plan wr hm widths ord E A 37 hpos nv
    qpos paid keyRoom logs qFit wp wd wb wh wl volume controlsFit window x
  have wp₀ : 1 ≤ b.physical.word n := nv.symm ▸ Nat.pow_pos hpos
  intro ceiling program bits
  unfold SignedTableStartupAt
  intro r W R₁ ξ link₁ lit start sites T₁ entries reserve cap₁ input first free l size₁ order₁ common chart _ _ reader small
  exact install.startup cube _ _ _ _ x wp₀ desc receipt chart reader small

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenSiteRealization.lean
section

/-! # The charged reader on one physical site table and one initialized signed seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing Packing.DeckGrid Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew GridHosts TeamContraction ProcessorSlots TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator ResiduePins ResidueIndex ResidueBox
open VPVNP.BurstRAM
open scoped Classical BigOperators
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K K₀ : Type} [Field K] [Field K₀] {paid : PaidIdentity K D m}
    {schedule : SiteSchedule paid} (cube : FixedCube K₀) (φ : K₀ →+* K)
    {extra E deg Q₀ A B j cut : ℕ} (scales : EpochScales schedule (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (E+1) deg Q₀ A B j)
    {R r k link rw ec a s copies T d header Q pinWidth pc char : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {common : CommonField paid (φ ∘ cube.table) char k s ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits (k+1)) (b.physical.tally (k+1)) rw pinWidth)
    (plan : SeedPlan schedule (k+1) r d T copies header Q)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 8)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
    (data : SiteData R r 64 32 rw a)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "h" => pairedTableParameters (k+1) s
local notation "pins" => (h+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)
local notation3 (prettyPrint := false) "G₀" => tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw)
  (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit pins
local notation3 (prettyPrint := false) "free" => data.enrichedFree physical P (k+1) ec link
local notation3 (prettyPrint := false) "G₁" => wiringWith physical P data pins link (k+1) ec fit

variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw)
      (e:=ec) (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
      physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k)
      (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k)
      (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fintype.card (Cube D)) d order position copies).Tables K) {σ : Type} [Fintype σ] (x : σ → Bool)
    (count : (fan schedule)^T*copies=R+1) (hg : 0 < inputBlockWidth r (k+1) (Fintype.card (Cube D)) d)

local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ order position W code sites edges ports table x
local notation3 (prettyPrint := false) "net" => EnrichedTape.network physical fit position free count plan.compiled.machine leaf rfl
local notation3 (prettyPrint := false) "bank" => canonicalBank (G:=G₁) hg (gridRoom G₁ (Fintype.card_pos : 0<tiles))
local notation3 (prettyPrint := false) "codec" => boxPinCodec h reader.rankFits reader.boxFits
local notation "Idx" => Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "alphabet" => BorderVNP.Cube.alphabet scales.α (k+1)
local notation "volume" => ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1) : ℕ)
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
/-- Team numbering of the original algebraic expansion. -/
noncomputable local instance runTeams {j : ℕ} : Fintype (Port (fan schedule) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan schedule) (Fin copies × Unit) j

/-- The expansion uses the chosen frozen verifier, the actual RAM literal and
the canonical substituted bank. On this same site, the two startup modes and
the weighted physical run give the complete residue column. All four numeric
reader conditions follow from the selected seed and the cube packet count. -/
noncomputable def realizationOfDeployedSite
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D:=D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))
    (packet : ∀ q, PacketPlacement (Port (fan schedule) (Fin copies × Unit) T)
      cube.pred alphabet cube.b cube.h cube.copies (net q))
    (packed : ∀ q, (packet q).blocks = BorderVNP.Cube.Physical.blocksFor volume (cube.h*cube.b) (alphabet^(cube.pred+1)))
    (args : Fin (R+1) → UnitAddresses) (mac : TeamOpcode.Macros rw 8)
    (modes : ∀ j : Idx, signedContraction (G₁).slot ((codec).encode j) =
      (if (codec).encode j = (codec).encode reader.star then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G₁ (signedBody (cube.cubeID paid)) mac data.publicWords data.registers args
          ((codec).encode j) data.limit.val data.burst.val ((k+1)^25) ext u)
    (reject : ∀ (j : Idx) ext, ¬ PositiveExterior G₁ args ((codec).encode j) rw ext →
      (∏ u, positiveMaskedNativeValue G₁ (signedBody (cube.cubeID paid)) mac data.publicWords data.registers args
        ((codec).encode j) data.limit.val data.burst.val ((k+1)^25) ext u)=0)
    (runs : ∀ j : Idx, reader.WiredPinExecution (cube.cubeID paid) SparseExterior.driver G₁ args mac
      data.publicWords data.registers data.limit.val data.burst.val
      (EnrichedTape.assignedPath (cs:=cube.width) physical fit W position free count plan.compiled.machine leaf rfl Y
        chart.preserves_paid Sum.inl hg packet Sum.inr bank)
      (EnrichedTape.assigned (cs:=cube.width) physical fit W position free count plan.compiled.machine leaf rfl Y
        chart.preserves_paid Sum.inl hg packet Sum.inr bank ord) j) :
    reader.Realization (TeamContraction.cutWidth (k+1)+tail) link (Wires.innerWidth r 64 rw ec (rw+1))
      (Wires.Edge r 64 rw ec (rw+1)) := by
  apply EnrichedTape.realizationOfWiredRuns cube φ ord chart reader physical fit W position free count
    plan.compiled.machine leaf rfl hg packet bank (canonical_read (G:=G₁) hg (gridRoom G₁ Fintype.card_pos))
    (cube.cubeID paid) SparseExterior.driver args mac data.publicWords data.registers data.limit.val data.burst.val modes reject runs
  intro raw u
  exact plan.frozen_assigned_reader_bounds physical fit W position code sites edges ports table x free count
    Y chart.preserves_paid Sum.inl hg cube scales b length room batch candidate groups depthEq time small packet
    Sum.inr packed ord raw u chart.degreeSum

local notation3 (prettyPrint := false) "frozenWords" => (plan.execute G₀ order position σ).choose.eval x

/-- The mean packet is the actual selected directory on the prewired rows.
Every later installed literal reads that same row network. The joint history,
substituted pin bank, source ownership and block count are shared. -/
noncomputable def realizationOfFrozenPacketRuns
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D:=D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) scales.α ((scales.τ:ℝ)/5))
    (lit : (G₀).program.length+(TeamContraction.cutWidth (k+1)+tail) = literal scales.α (k+1))
    (hd : 0 < alphabet) (hp : (fieldSewParams G₀ axes d).Valid)
    {cells : ℕ} (number : (Cube D → Deck (depth schedule (d+1) T+1)) ≃ Fin cells) (gap : ℕ)
    (args : Fin (R+1) → UnitAddresses) (mac : TeamOpcode.Macros rw 8) :=
  let physicalPackets := plan.signedPackets count G₀ order position W code sites edges ports table frozenWords (leaf).property
    cube scales.α ((scales.τ:ℝ)/5) calibrated lit hd hp number gap
  plan.realizationOfDeployedSite cube φ scales b ord chart reader physical P fit data W position code sites edges ports
    table x count hp.block length room batch candidate groups depthEq time small (fun q => physicalPackets q)
    (fun q => plan.signedPackets_blocks count G₀ order position W code sites edges ports table frozenWords (leaf).property
      cube scales.α ((scales.τ:ℝ)/5) calibrated lit hd hp number gap q) args mac

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedDemandLabels.lean
section

/-! # Selection of the signed cube placement on every attained public history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open TeamScales Filter ExternalSew ParseBatch ParseBatchVerifier Prewire
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- One threshold supplies all numerical and structural assumptions of the
native conditional-mean placement on the selected signed startup's own rows. -/
theorem JointSchedule.eventually_signed_label_rows (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs s.τ n
    let copies := width n s.α
    let R := b.physical.teamsPred n
    ∀ work : ℕ, ∀ plan : SeedPlan S n r d T copies header work,
      ∃ count : (fan S)^T*copies=R+1, plan.SignedLabelRows count (b.physical.link n) a s.α ((s.τ:ℝ)/5) := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have litPositive : 0 < 1-(s.α:ℝ)/3 := by linarith [s.alpha_small]
  have litLarge := ((tendsto_rpow_atTop litPositive).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [b.eventually_signedSewnWidths (1/2) (by norm_num),b.eventually_signedSewnCellLoads header,
    b.eventually_geometricSeedStorage header,b.eventually_signed_grid,
    RoutingOutputs.NativeDemands.eventually_rows_budget α0 a s.label_slack.1 s.label_slack.2.1,litLarge]
    with n wires loads storage grid budget literalBig
  intro r d T copies R work plan
  obtain ⟨count,wire⟩ := wires header work plan
  obtain ⟨_,load⟩ := loads work plan
  refine ⟨count,?_⟩
  intro time pins inner Edge _ G lit order pos g len st W tag ns ne np sites edges ports table words ready dir
  have two : 2 ≤ literal s.α n := Nat.le_floor literalBig
  have half : 0 < (G.program.length+time)/2 := by rw [lit]; omega
  have hr : 0 < r := stretch_one ..
  have bounds : dir.DestinationBounds := by
    refine ⟨half,grid.2.1,hr,le_rfl,?_⟩
    simpa only [dir,freeDirectory,Directory.Layout.stride,Nat.add_sub_cancel,publicWidth] using
      GridHosts.gridRoom G (show 0<GridHosts.tileCount (Fintype.card (Cube D)) d from Fintype.card_pos)
  refine ⟨bounds,?_⟩
  intro bottom M q cells number state N cell old live ce cp edge port gap list recv
  obtain ⟨paid,wc,lc⟩ := plan.signed_directory_resources count G order pos W tag sites edges ports table words
    ready wire load number q
  have allTeams := (Nat.mul_comm copies ((fan S)^T)).trans count
  have tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) := by
    change _ ≤ (R+1)*r*((G.program.length+time)/2)
    rw [←allTeams,lit]
    exact storage.2.2.2.2
  exact budget N cell edge port dir old live gap bounds _ _ (Nat.succ_pos R) (by decide : 0<2) tails lit
    paid (fun _ => rfl) wc lc

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveExteriorHeader.lean
section

/-! # Reindexing all positive physical exteriors by their exact received fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
variable (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
variable (hw : 0<w) (size : ∀ i, (args i).header = L.header) (base : Fin (R+1) → ℕ)
variable (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
variable (width : L.header = PositiveFields.width reserve axes groups cap (R+1) dim tally)
local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally

include fixed hw size base fit width

/-- The positive physical predicate tests exactly one common positive bit string
of the complete specified width. It has no dependency on subsequent run weights. -/
theorem positiveExterior_iff_fields (ext : Exterior R r link → Bool) :
    ProcessorSlots.PositiveExterior G args pin w ext ↔ ∃! p : Fields, ∀ b, observed L ext b = p.bits := by
  constructor
  · intro good
    obtain ⟨common,tag,_⟩ := observed_positive G args pin ext L hw size base fit (fun u => (good u).2) (good 0).1 fixed
    obtain ⟨p,parse,unique⟩ := PositiveFields.unique_parse (observed L ext fixed) ((observed_length ..).trans width) tag
    exact ⟨p,fun b => (congrArg List.ofFn (common b)).trans parse.symm,fun q h => unique q (h fixed).symm⟩
  · rintro ⟨p,common,_⟩ u
    let f := G.transferFrame u (args u).header (args u).dst
    let F := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
    obtain ⟨ne,lt⟩ := f.partner_spec L.three
    let partner : Fin (R+1) := ⟨f.partner,lt⟩
    have diff : u ≠ partner := fun eq => ne (congrArg Fin.val eq.symm)
    have read (v : Fin (R+1)) (different : u ≠ v) (i : Fin L.header) :
        readings (modeMemory (w:=w) G args pin ext u) (f.addr v i) =
          ((L.exteriorEquiv ext).broadcast (blockOf u v different) i).toNat :=
      G.read_message_header L u v different pin ext _ _ _ (processorMemory F w) (F.containsInput_initial w) hw i
    have room := (fit u).branch.trans_eq (size u)
    let block := blockOf u partner diff
    have start := congrArg List.head? (common block)
    change (List.ofFn ((L.exteriorEquiv ext).broadcast block)).head? = some true at start
    rw [List.head?_eq_some_head (by simp [room.ne']),List.head_ofFn,Option.some.injEq] at start
    refine ⟨?_,?_⟩
    · have tag := read partner diff ⟨0,room⟩
      change modeTag (w:=w) G args pin ext u = ((L.exteriorEquiv ext).broadcast block ⟨0,room⟩).toNat at tag
      rw [start] at tag
      exact tag.trans_ne (by decide)
    · intro v hv different j hj
      let v' : Fin (R+1) := ⟨v,hv⟩
      have vu : u ≠ v' := fun eq => different (congrArg Fin.val eq.symm)
      let i : Fin L.header := ⟨j,hj.trans_eq (size u)⟩
      have all : (L.exteriorEquiv ext).broadcast (blockOf u v' vu) = (L.exteriorEquiv ext).broadcast block :=
        List.ofFn_inj.mp ((common _).trans (common block).symm)
      exact (read v' vu i).trans ((congrArg Bool.toNat (congrFun all i)).trans (read partner diff i).symm)

/-- Every genuine positive exterior occurs once, indexed by its parsed fields
and its assignment to the remaining physical positions. -/
noncomputable def positiveExteriorFieldsEquiv :
    {ext : Exterior R r link → Bool // ProcessorSlots.PositiveExterior G args pin w ext} ≃
      (Σ p : Fields, HeaderExterior L p.bits) := by
  let domain := {ext : Exterior R r link → Bool // ProcessorSlots.PositiveExterior G args pin w ext}
  let back (z : Σ p : Fields, HeaderExterior L p.bits) : domain :=
    ⟨z.2.val,(positiveExterior_iff_fields G args pin L fixed hw size base fit width z.2.val).mpr
      ⟨z.1,z.2.property,fun q h => PositiveFields.bits_injective ((h fixed).symm.trans (z.2.property fixed))⟩⟩
  refine (Equiv.ofBijective back ⟨?_,?_⟩).symm
  · rintro ⟨a,x⟩ ⟨b,y⟩ same
    have actual : x.val = y.val := congrArg Subtype.val same
    have equal : a=b := PositiveFields.bits_injective ((x.property fixed).symm.trans
      ((congrArg (fun ext => observed L ext fixed) actual).trans (y.property fixed)))
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext actual)
  · intro x
    obtain ⟨p,common,_⟩ := (positiveExterior_iff_fields G args pin L fixed hw size base fit width x.val).mp x.property
    exact ⟨⟨p,⟨x.val,common⟩⟩,rfl⟩

/-- Forgetting the parsed fields preserves the original value of every physical wire. -/
theorem positiveExteriorFieldsEquiv_symm_val (z : Σ p : Fields, HeaderExterior L p.bits) :
    ((positiveExteriorFieldsEquiv G args pin L fixed hw size base fit width).symm z).val = z.2.val := rfl

/-- Reindex the actual accepted exterior and all its original dependent team
and private-cell witnesses by their parsed fields. Zero-valued continuations
stay in precisely the same acceptance fiber. -/
noncomputable def acceptedExteriorFieldsEquiv {box lanes selectors symbols : ℕ}
    {id : Cube.TableEntry axes box lanes selectors symbols → ℕ} {gen : CellMacro.Generator.Fragment CellMacro.Generator.IO}
    (S : {ext : Exterior R r link → Bool // ProcessorSlots.PositiveExterior G args pin w ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (joined : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a) :
    let E := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit width
    AcceptedExterior S joined ≃ Σ p : Fields, (x : HeaderExterior L p.bits) ×
      {a : PositiveAssignment (S (E.symm ⟨p,x⟩)) (joined (E.symm ⟨p,x⟩)) //
        positivePass (S (E.symm ⟨p,x⟩)) (joined (E.symm ⟨p,x⟩)) a} := by
  intro E
  let path (u : Σ p : Fields, HeaderExterior L p.bits) :=
    {a : PositiveAssignment (S (E.symm u)) (joined (E.symm u)) // positivePass (S (E.symm u)) (joined (E.symm u)) a}
  exact (Equiv.sigmaCongrLeft' E).trans (Equiv.sigmaAssoc fun p x => path ⟨p,x⟩)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryFrozenChosenPaths.lean
section

/-! # Returning choices and native packet memory on an encoded frozen history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Shortening Adaptive Packing Epoch.Round RoutingISA.Evaluator
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open Cover Packing.Inherited Packing.Inherited.FrozenTape PackedHistoryCircuit.Normalized.SelectedSchedule
open ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

open private sameWiringProgram samePinLayout from OAI.Computability.BorderVNP.PackedHistoryEvaluation

/-- The ordinary startup operand layout is the very one used by the packet
allocator. Transporting the layout also transports the pin-memory assertion
for the same returned path. -/
private theorem allocatedPaths {w d k time dest count : ℕ}
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (p : ReferencePacket w d)
    (op : PacketOperands) (same : op = a.operands u slot p)
    {L : Pins.Layout} (layout : L = op.layout) (F : Pins.ProcessorFields L)
    (f : BroadcastFrame) (hdr : List Bool) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (mem : Memory w) (words : Fin count → ℕ)
    (paths : ProfilePaths (Evaluator.withStartup pinGeometry) k pub mac bank mem True time dest words
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank mem trace z saved ∧
        JointHeader.BootHeaderState F f op.advice p pub hdr z saved ∧
        ∀ j < a.next, after j = Pins.preparedMemory op.layout (Pins.extendGuess guess) saved op.layout.count j)) :
    ∃ fields : Pins.ProcessorFields (a.operands u slot p).layout,
      HEq fields F ∧ ProfilePaths (Evaluator.withStartup pinGeometry) k pub mac bank mem True time dest words
        (BootResidence (F := fields) a u slot p f op.advice pub mac hdr mem bank) := by
  subst L
  subst op
  exact ⟨F,HEq.rfl,paths⟩

variable {K : Type} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable [NeZero dim] {sched : Normalized.SiteSchedule paid} {depth rounds copies headerFactor Q : ℕ}
    (plan : SelectedSchedule.SeedPlan sched n r depth rounds copies headerFactor Q)
    {time p₀ seedLink inner : ℕ} {Edge : Type} [Fintype Edge] (G₀ : Wiring teams r time p₀ seedLink inner n Edge)
    (tileOrder : Fin (ExternalSew.GridHosts.tileCount (Fintype.card (Epoch.Cube dim)) depth) ≃
      (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)))
    (position : (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)) →
      {v : EuclideanSpace ℝ (Fin dim) // ‖v‖ ≤ 1})
    {X : Type} [Fintype X] {g : ℕ} {len : Fin n} {state : Fin g}
    (witness : DeckGrid.WiredWitness G₀ len dim (Fintype.card (Epoch.Cube dim)) depth tileOrder state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (witness.routedFine position).Site ↪ Fin ns) (edgeID : (witness.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth G₀) ↪ Fin np)
    (tableData : (DeckGrid.seedBundle G₀ (Fintype.card (Epoch.Cube dim)) depth tileOrder position copies).Tables K)
    (x : X → Bool)
    (wr : SelectedSchedule.WidthRanges sched (depth+1) rounds (60*TeamScales.logWidth r n)) (hm : 0<labels)
    {reserve o b : ℕ} (widths : ℕ → ℕ)
    (order : ∀ j, EnrichedOuter.Machine.Guess sched (depth+1) (fun _ _ => 60*TeamScales.logWidth r n) j ≃ Fin (widths j))
    (fits : broadcastWidth (fan sched) widths rounds ≤ reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ ProgramSchemas.outerPins sched (depth+1) (60*TeamScales.logWidth r n)
      (Boundary.seedFormat G₀ tileOrder position copies) rounds) (Fin o × Fin b))

local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "bottom" => (plan.execute G₀ tileOrder position X).choose
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ tileOrder position witness tag siteID edgeID portID tableData x
local notation3 (prettyPrint := false) "source" => plan.frozenStart G₀ tileOrder position X
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ tileOrder position copies
local notation "hdrPorts" => WorkWords.grouped (CoverScale.sites (Epoch.Cube dim) (depth+1))
  (copies*ExternalSew.GridHosts.inputBlockWidth r n (Fintype.card (Epoch.Cube dim)) depth)
local notation "key" => Equiv.toEmbedding (finCongr (SelectedSchedule.seedPortCount (D:=dim) depth))
local notation3 (prettyPrint := false) "aug" => plan.compiled.tapeSteps fmt hdrPorts key wr hm
local notation3 (prettyPrint := false) "history" => PackedHistoryCircuit.compile aug rounds le_rfl (repeatLeaf (fan sched) source rounds)
local notation "slots" => broadcastOrder (fan sched) widths order rounds
local notation3 (prettyPrint := false) "nativeCode" => plan.compiled.machine.nativeCode leaf bottom x rfl widths order fits
variable (D : Packing.Directory.Layout)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + 7*D.candidates
variable (gateCeiling : ℕ)
local notation "table" => reservedGeometryTable history slots fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {axes groups cap claimsDim : ℕ} (physicalHeader : JointHeader.PositiveFields reserve axes groups cap (teams+1) claimsDim tally)
local notation "hdr" => JointHeader.PositiveFields.bits physicalHeader
local notation "word" => JointHeader.PositiveFields.profile physicalHeader

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2800000 in
/-- For an encoded original history the signed geometry prefix returns on
every private pin choice. Its actual emitted words and resident boot memory
are available together at the same return, in the chosen packet allocator. -/
theorem ChosenReader.frozen_profile_chosen_paths_physical
    (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling) (length : (hdr).length = L.header)
    (wire : HeaderExterior L hdr) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copiesFit : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W)
    (hist : (packHistory leaf plan.compiled.machine.epoch rounds).Index) (writes : (nativeCode hist).val = word) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let refPacket := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let F := G.processorFields u pin wire.val B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let time := jointBudget refPacket.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
      GeometryAdviceRate.ticks gateCeiling reserve o b W)
    let dest := Allocation.dest fresh reserve gateCeiling o b
    let slot := adviceOffsetWith physical r 32 reg W n
    ∃ fields : Pins.ProcessorFields ((arena).operands u slot refPacket).layout,
      HEq fields F ∧ ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial True time dest
        (emittedWords history slots fits emit x (nativeCode hist).val)
        (BootResidence (F := fields) arena u slot refPacket f B.advice pub mac hdr initial bank) := by
  intro T B refPacket pub G F f initial time dest slot
  have original := reader.siteOperands_arenaWith physical P S fit valuation entry totals extWords L u
  obtain ⟨paths,eff⟩ := (reader.frozen_profile_positive_sites physical P S fit valuation entry totals old L plan
    G₀ tileOrder position witness tag siteID edgeID portID tableData x wr hm widths order fits emit D gateCeiling
    boot bootBits strings physicalHeader gateFit length wire u pin mac bank regions copiesFit width endFits).2 hist writes
  let Gbase := wiringWith physical P S indexWidth link n e fit
  have prog : G.program = Gbase.program :=
    (sameWiringProgram physical P T indexWidth fit).trans
      (sameWiringProgram physical P S indexWidth fit).symm
  have hl : G.pinLayout u B.layout.ibase B.layout.hbase B.layout.starbase = B.layout :=
    (samePinLayout G Gbase prog u B.layout.ibase B.layout.hbase B.layout.starbase).trans
      (show Gbase.pinLayout u B.layout.ibase B.layout.hbase B.layout.starbase = B.layout from rfl)
  apply allocatedPaths arena u slot refPacket B original hl F f hdr pub mac bank initial
  constructor
  · exact iff_true_intro ⟨paths (fun _ => false)⟩
  · intro _
    refine ⟨paths,fun g => ⟨(eff g).1,(eff g).2.1,(eff g).2.2.1,fun i => ?_⟩⟩
    have read := plan.compiled.machine.projected_emittedWords leaf bottom x rfl widths order fits aug source emit
      (q := hist) rfl i
    rw [writes] at read
    rw [writes]
    exact ((eff g).2.2.2.2.2.2 i).trans read.symm
  · intro z g same
    obtain ⟨v,rfl⟩ := paths.surjective z
    obtain rfl : v=g := List.ofFn_injective ((eff v).1.symm.trans same)
    exact (eff v).2.2.2.1

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2800000 in
/-- Enumerate the native returns of the encoded history in the allocated pin layout. -/
theorem ChosenReader.frozen_profile_chosen_paths
    (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling) (length : (hdr).length = L.header)
    (wire : HeaderExterior L hdr) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copiesFit : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W)
    (hist : (packHistory leaf plan.compiled.machine.epoch rounds).Index) (writes : (nativeCode hist).val = word) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let refPacket := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let F := G.processorFields u pin wire.val B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let time := jointBudget refPacket.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
      GeometryAdviceRate.ticks gateCeiling reserve o b W)
    let dest := Allocation.dest fresh reserve gateCeiling o b
    let slot := adviceOffsetWith physical r 32 reg W n
    ∃ fields : Pins.ProcessorFields ((arena).operands u slot refPacket).layout,
      ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial True time dest
        (emittedWords history slots fits emit x (nativeCode hist).val)
        (BootResidence (F := fields) arena u slot refPacket f B.advice pub mac hdr initial bank) := by
  obtain ⟨fields,_,paths⟩ := reader.frozen_profile_chosen_paths_physical physical P S fit valuation entry totals old L plan
    G₀ tileOrder position witness tag siteID edgeID portID tableData x wr hm widths order fits emit D gateCeiling
    boot bootBits strings physicalHeader gateFit length wire u pin mac bank regions copiesFit width endFits hist writes
  exact ⟨fields,paths⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryFrozenHeaderSelection.lean
section

/-! # Physical selection of one history across arbitrary signed declarations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Shortening Adaptive Packing Epoch.Round RoutingISA.Evaluator
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open Cover Packing.Inherited Packing.Inherited.FrozenTape PackedHistoryCircuit.Normalized.SelectedSchedule
open ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {K : Type} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable [NeZero dim] {sched : Normalized.SiteSchedule paid} {depth rounds copies headerFactor Q : ℕ}
    (plan : SelectedSchedule.SeedPlan sched n r depth rounds copies headerFactor Q)
    {time p₀ seedLink inner : ℕ} {Edge : Type} [Fintype Edge] (G₀ : Wiring teams r time p₀ seedLink inner n Edge)
    (tileOrder : Fin (ExternalSew.GridHosts.tileCount (Fintype.card (Epoch.Cube dim)) depth) ≃
      (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)))
    (position : (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)) →
      {v : EuclideanSpace ℝ (Fin dim) // ‖v‖ ≤ 1})
    {X : Type} [Fintype X] {g : ℕ} {len : Fin n} {state : Fin g}
    (witness : DeckGrid.WiredWitness G₀ len dim (Fintype.card (Epoch.Cube dim)) depth tileOrder state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (witness.routedFine position).Site ↪ Fin ns) (edgeID : (witness.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth G₀) ↪ Fin np)
    (tableData : (DeckGrid.seedBundle G₀ (Fintype.card (Epoch.Cube dim)) depth tileOrder position copies).Tables K)
    (x : X → Bool)
    (wr : SelectedSchedule.WidthRanges sched (depth+1) rounds (60*TeamScales.logWidth r n)) (hm : 0<labels)
    {reserve o b : ℕ} (widths : ℕ → ℕ)
    (order : ∀ j, EnrichedOuter.Machine.Guess sched (depth+1) (fun _ _ => 60*TeamScales.logWidth r n) j ≃ Fin (widths j))
    (fits : broadcastWidth (fan sched) widths rounds ≤ reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ ProgramSchemas.outerPins sched (depth+1) (60*TeamScales.logWidth r n)
      (Boundary.seedFormat G₀ tileOrder position copies) rounds) (Fin o × Fin b))

local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "bottom" => (plan.execute G₀ tileOrder position X).choose
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ tileOrder position witness tag siteID edgeID portID tableData x
local notation3 (prettyPrint := false) "source" => plan.frozenStart G₀ tileOrder position X
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ tileOrder position copies
local notation "hdrPorts" => WorkWords.grouped (CoverScale.sites (Epoch.Cube dim) (depth+1))
  (copies*ExternalSew.GridHosts.inputBlockWidth r n (Fintype.card (Epoch.Cube dim)) depth)
local notation "key" => Equiv.toEmbedding (finCongr (SelectedSchedule.seedPortCount (D:=dim) depth))
local notation3 (prettyPrint := false) "aug" => plan.compiled.tapeSteps fmt hdrPorts key wr hm
local notation3 (prettyPrint := false) "history" => PackedHistoryCircuit.compile aug rounds le_rfl (repeatLeaf (fan sched) source rounds)
local notation "slots" => broadcastOrder (fan sched) widths order rounds
local notation3 (prettyPrint := false) "nativeCode" => plan.compiled.machine.nativeCode leaf bottom x rfl widths order fits
variable (D : Packing.Directory.Layout)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + 7*D.candidates
variable (gateCeiling : ℕ)
local notation "table" => reservedGeometryTable history slots fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {axes groups cap claimsDim : ℕ} (physicalHeader : JointHeader.PositiveFields reserve axes groups cap (teams+1) claimsDim tally)
local notation "hdr" => JointHeader.PositiveFields.bits physicalHeader
local notation "word" => JointHeader.PositiveFields.profile physicalHeader


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3600000 in
/-- One returning physical site determines the unique frozen history. Every
site on every positive declaration with the same profile then enumerates its
own pin choices and reads the same history's packet, with its own saved boot
fields and initial memory. -/
theorem ChosenReader.frozen_profile_header_selection
    (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling) (length : (hdr).length = L.header)
    (regions : JointRoom D start a boot st) (copiesFit : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W)
    (first : HeaderExterior L hdr) (team : Fin (teams+1)) (initialPin : Fin indexWidth → Bool)
    (ops : TeamOpcode.Macros W 8) (registers : Bank W) :
    let T := sites
    let G := wiringWith physical P T indexWidth link n e fit
    let op := reader.siteOperandsWith physical P S place fit L.header team
    let firstFields := G.processorFields team initialPin first.val op.layout.ibase op.layout.hbase op.layout.starbase
    let firstMem := RAMMemory.initialMemory firstFields.header.length (TeamTapeInputEmit.headerWord W firstFields.header)
    Nonempty (Returns (Evaluator.withStartup pinGeometry) (T.publicWords team) ops registers firstMem) ↔
      ∃! hist : (packHistory leaf plan.compiled.machine.epoch rounds).Index,
        (nativeCode hist).val=word ∧
        ∀ (p : JointHeader.PositiveFields reserve axes groups cap (teams+1) claimsDim tally),
          p.profile=word → ∀ (wire : HeaderExterior L p.bits) (u : Fin (teams+1))
            (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W),
          let B := reader.siteOperandsWith physical P S place fit L.header u
          let pk := reader.packetAt (place u)
          let pub := T.publicWords u
          let F := G.processorFields u pin wire.val B.layout.ibase B.layout.hbase B.layout.starbase
          let f := G.transferFrame u L.header B.broadcastBase
          let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
          let time := jointBudget pk.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
            GeometryAdviceRate.ticks gateCeiling reserve o b W)
          let dest := Allocation.dest fresh reserve gateCeiling o b
          let slot := adviceOffsetWith physical r 32 reg W n
          ∃ fields : Pins.ProcessorFields ((arena).operands u slot pk).layout, HEq fields F ∧
            ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial True time dest
              (emittedWords history slots fits emit x (nativeCode hist).val)
              (BootResidence (F:=fields) arena u slot pk f B.advice pub mac p.bits initial bank) := by
  intro T G op firstFields firstMem
  constructor
  · intro returned
    have read := reader.frozen_profile_positive_sites physical P S fit valuation entry totals old L plan G₀ tileOrder
      position witness tag siteID edgeID portID tableData x wr hm widths order fits emit D gateCeiling boot bootBits
      strings physicalHeader gateFit length first team initialPin ops registers regions copiesFit width endFits
    obtain ⟨hist,decoded,unique⟩ := read.1.mp returned
    refine ⟨hist,⟨decoded,?_⟩,fun other evidence => unique other evidence.1⟩
    intro p same wire u pin mac bank
    have copied := p.bits_length.trans (physicalHeader.bits_length.symm.trans length)
    exact reader.frozen_profile_chosen_paths_physical physical P S fit valuation entry totals old L plan G₀ tileOrder
      position witness tag siteID edgeID portID tableData x wr hm widths order fits emit D gateCeiling boot bootBits
      strings p gateFit copied wire u pin mac bank regions copiesFit width endFits hist (decoded.trans same.symm)
  · rintro ⟨hist,⟨_,paths⟩,_⟩
    obtain ⟨_,_,observed⟩ := paths physicalHeader rfl first team initialPin ops registers
    exact observed.passes.mpr trivial

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteNativePlacement.lean
section

/-! # Native descriptor placement in the physical pair-before-cell allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM RoutingISA.Transmission BorderVNP.Cube BorderVNP.TeamContraction
open Packing.Directory BorderVNP.Cube.Physical

variable {w R n bits q a blocks K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- All seven descriptor words fit. The team number and width are original machine words;
the new source and destination addresses have already been checked by the data writer. -/
theorem DataReady.record_fitted {m : Memory w} (ok : DataReady pub m) (i : ℕ)
    (hi : i < (DataWriter.layout (readings pub) (readings m)).count) (raw : Row)
    (atRow : DataWriter.demandAt (readings m) ((DataWriter.layout (readings pub) (readings m)).input+i*7) = raw) :
    ∀ x ∈ DataWriter.record (DataWriter.layout (readings pub) (readings m)) (readings m) raw, x < 2^w := by
  let d := DataWriter.layout (readings pub) (readings m)
  have fit := ok.rows i hi
  have dest := fit.destination
  have src := fit.source
  have lt (z : ℕ) : readings m z < 2^w := (m z).isLt
  have one : 1 < 2^w := by have := ok.frame; omega
  subst raw
  intro x hx
  simp only [DataWriter.record,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one
  · exact lt _
  · exact lt _
  · exact lt _
  · exact src
  · omega
  · exact dest

/-- The decoded populated demand prefix and true receiving bank of each record at the actual data-writer entry. -/
structure DemandInput (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (pub : Arg → Word w) (m : Memory w) : Prop where
  ready : DataReady pub m
  records : (DataWriter.layout (readings pub) (readings m)).output = ar.records
  count : (D.directory pp lp).length = (DataWriter.layout (readings pub) (readings m)).count
  raw : ∀ i : Fin (D.directory pp lp).length, DataWriter.demandAt (readings m)
    ((DataWriter.layout (readings pub) (readings m)).input+i.val*7) = (D.directory pp lp)[i.val]
  cells : ∀ i : Fin (D.directory pp lp).length, let emit := DataWriter.layout (readings pub) (readings m)
    let c := (D.directory pp lp)[i.val].cell
    readings m (emit.owners+c*2) = (owner c).val ∧ readings m (emit.owners+c*2+1) = ar.cellBank+c*ar.cellStride

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {g : SharedRows.Layout} {decl : LengthDeclaration a q}
variable {group : Fin q → Fin (R+1)} {frame : ℕ}
local notation "items" => D.directory pp lp
local notation "count" => g.dataCount+g.groups.choose 2
local notation "table" => ar.table frame (g.dataCount+g.groups.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner blocks K h decl group

/-- The actual seven-word writers determine both the common scheduler records and
the full cell placement read later by the evaluator's routing pass. -/
theorem WriterHistory.placed (H : WriterHistory n bits pub mac r m es t mt)
    (demand : DemandInput ar D pp lp owner pub H.dataInput)
    (base : (pub 0).val = frame) (gFrame : g.frame = frame) (gRecords : g.records = ar.records)
    (gCount : g.dataCount = (items).length) (gBanks : g.banks = ar.pairBase)
    (gStride : g.stride = ar.pairStride) (gGroups : g.groups = ar.header.d)
    (enough : 2 < ar.teams) (frameLow : frame+31 ≤ ar.records) (countFit : count ≤ ar.maxRows) (arenaFit : ar.stop < 2^w)
    (fields : g.Fields (readings H.sharedInput)) (fitted : g.Fits w (readings H.sharedInput))
    (symbols : SymbolFrame g (readings H.sharedInput) blocks K h decl group)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : BankPlacement D pp lp I cell id width) (bound : D.DestinationBounds)
    (cellRoom : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride)
    (procs : D.processors = (DataWriter.layout (readings pub) (readings H.dataInput)).pins.processors)
    (literal : D.literal = (DataWriter.layout (readings pub) (readings H.dataInput)).pins.literal)
    (inputLow : let p := (DataWriter.layout (readings pub) (readings H.dataInput)).pins; p.processors*p.stride ≤ ar.pairBase)
    (subLow : let p := (DataWriter.layout (readings pub) (readings H.dataInput)).pins; p.ibase+p.count ≤ ar.pairBase) :
    let emit := DataWriter.layout (readings pub) (readings H.dataInput)
    g.Emitted (readings H.sharedInput) (readings mt) ∧ (table).recordsMatch row (readings mt) ∧
      WrittenPlacement table row mt pub D pp lp (fun c => (owner c).val) ar.cellBank ar.cellStride emit.pins := by
  intro emit
  have im := H.dataImage demand.ready
  have shared := (((SharedRows.run_program pub mac g H.sharedRegs H.sharedInput fitted (base.trans gFrame.symm) fields).asTest
    (by decide)).sound H.sharedRun).2
  refine ⟨shared,?_⟩
  rw [im] at shared fitted symbols
  have fr := gFrame.trans base.symm
  have output := gRecords.trans demand.records.symm
  have sched : (table).records = emit.output := demand.records.symm
  have prefixCount := gCount.trans demand.count
  have sep : (pub 0).val+13 < emit.output := by rw [base,demand.records]; omega
  have recFit (i : Fin (items).length) := demand.ready.record_fitted i.val (demand.count ▸ i.isLt) (items)[i.val] (demand.raw i)
  have allocated := ar.table_allocated enough frameLow countFit arenaFit
  have bounds := ar.bank_bounds frame count w emit.pins countFit inputLow subLow arenaFit.le
  have pairLow : ar.pairBase ≤ ar.cellBank := (Nat.le_add_right ..).trans bounds.1
  have pairFit : g.banks+g.stride*g.groups^2 ≤ 2^w := by
    rw [gBanks,gStride,gGroups]
    exact bounds.1.trans ((Nat.le_add_right ..).trans bounds.2.1)
  have hw : 0 < w := by
    by_contra! zero
    have hz := Nat.eq_zero_of_le_zero zero
    have high := demand.ready.frame
    have tiny : 2^w = 1 := by simp [hz]
    omega
  constructor
  · exact RouteRecords.recordsMatch_of_writers (D.directory pp lp) owner blocks K h decl group table g emit pub H.dataInput (readings mt) shared symbols fr output sched
      prefixCount demand.count rfl (.inl sep) demand.raw recFit (fun i => (demand.cells i).1)
  · apply WrittenPlacement.of_disjoint_writers pub allocated.1 emit g shared fitted fr output sched prefixCount D pp lp
      (fun c => (owner c).val) ar.cellBank ar.cellStride demand.count rfl (.inl sep) demand.raw recFit demand.cells
      placement bound cellRoom hw procs literal (inputLow.trans pairLow) (subLow.trans pairLow) (allocated.2.trans pairLow)
    · exact Or.inr (by simpa only [gBanks,gStride,gGroups] using bounds.1)
    · exact bounds.2.1
    · exact gBanks.symm ▸ bounds.2.2
    · exact pairFit

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteCommonDemands.lean
section

/-! # The native compact directory depends only on the actually placed private and live words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The same injected private entries and live ports, with the same cell assignment
and widths, give one ordered directory on all physical processor memories. -/
theorem BankPlacement.directory_eq {d : Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {C : ℕ} {cell : A → Fin C} {id : A ↪ ℕ} {width : A → ℕ}
    (left : BankPlacement d pp lp A cell id width) (right : BankPlacement d pp' lp' A cell id width)
    (keys : ∀ k, left.key k=right.key k) (bound : d.DestinationBounds) : d.directory pp lp = d.directory pp' lp' := by
  apply d.directory_congr_keys pp lp pp' lp' bound
  intro k
  rw [left.entry,right.entry,keys]

end Packing.Directory

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission

/-- A physical data input may be indexed by the canonical common list of populated demands. -/
theorem DemandInput.congr_directory {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {R w : ℕ} {owner : ℕ → Fin (R+1)} {pub : Arg → Word w} {m : Memory w}
    (h : DemandInput a D pp lp owner pub m) (eq : D.directory pp lp = D.directory pp' lp') :
    DemandInput a D pp' lp' owner pub m := by
  refine ⟨h.ready,h.records,eq ▸ h.count,?_,?_⟩
  · exact transfer eq (fun i row => DataWriter.demandAt (readings m)
      ((DataWriter.layout (readings pub) (readings m)).input+i*7)=row) h.raw
  · let emit := DataWriter.layout (readings pub) (readings m)
    exact transfer eq (fun _ row => readings m (emit.owners+row.cell*2)=(owner row.cell).val ∧
      readings m (emit.owners+row.cell*2+1)=a.cellBank+row.cell*a.cellStride) h.cells
where
  transfer {l r : List Packing.Directory.Row} (same : l = r) (P : ℕ → Packing.Directory.Row → Prop)
      (rows : ∀ i : Fin l.length, P i.val l[i.val]) : ∀ i : Fin r.length, P i.val r[i.val] := by subst r; exact rows

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRoutePackedDemands.lean
section

/-! # One ordered compacted demand list from the actual private and live geometry on every team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open scoped Classical

/-- Genuine geometry images of the same packed network yield one common list of data demands.
The selected memories and the locations of their placement tables may vary by team. Only
positive-width records contribute to the physical list. -/
theorem packed_exterior_directory {K s m n C d k b W : ℕ} {T : Type*} (ref : T) {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : T → Fields s m n C d k b σ) (x : T → σ → Bool)
    (net : ∀ u, Represents N cell aux siteID edgeID portID (F u) (x u))
    (ids : ∀ u c, ((F u).cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin D.entries → N.Site) (live : (Fin D.teams × Fin D.sites) ↪ P)
    (width : ∀ t, bits (live t)=D.block) (bounds : D.DestinationBounds)
    (head origin : T → ℕ) (gap : ℕ) (before after : T → ℕ → ℕ)
    (geometry : ∀ u, Image (F u) (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) (origin u) (before u))
    (placed : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Image (before u) D.entries (after u))
    (room : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Fits W (before u)) :
    let pp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).privatePairs
    let lp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).livePairs
    ∀ u, D.directory (pp u) (lp u) = D.directory (pp ref) (lp ref) := by
  intro pp lp u
  let place (t : T) := (geometry t).networkPlacement N cell aux siteID edgeID portID
    (F t) (net t) (ids t) fit D original live width (head t) (origin t) gap (before t) (after t) (placed t) (room t)
  exact (place u).directory_eq (place ref) (fun _ => rfl) bounds

/-- Reading the canonical directory from team zero. -/
theorem packed_common_directory {R K s m n C d k b W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fin (R+1) → Fields s m n C d k b σ) (x : Fin (R+1) → σ → Bool)
    (net : ∀ u, Represents N cell aux siteID edgeID portID (F u) (x u))
    (ids : ∀ u c, ((F u).cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin D.entries → N.Site) (live : (Fin D.teams × Fin D.sites) ↪ P)
    (width : ∀ t, bits (live t)=D.block) (bounds : D.DestinationBounds)
    (head origin : Fin (R+1) → ℕ) (gap : ℕ) (before after : Fin (R+1) → ℕ → ℕ)
    (geometry : ∀ u, Image (F u) (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) (origin u) (before u))
    (placed : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Image (before u) D.entries (after u))
    (room : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Fits W (before u)) :
    let pp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).privatePairs
    let lp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).livePairs
    ∀ u, D.directory (pp u) (lp u) = D.directory (pp 0) (lp 0) :=
  packed_exterior_directory 0 D N cell aux siteID edgeID portID F x net ids fit original live width bounds
    head origin gap before after geometry placed room

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteDemandEntry.lean
section

/-! # Reading the raw packed demands and the assigned cell banks at the native data-writer entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission CubeArena Packing.Directory
open DiagonalResidueRAM (word_val)

variable {w R : ℕ} {pub : Arg → Word w} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}

private theorem populated_positive (i : Fin (D.directory pp lp).length) : 0 < (D.directory pp lp)[i.val].width := by
  obtain ⟨_,_,_,h⟩ := (D.mem_directory_iff pp lp _).mp (List.getElem_mem i.isLt)
  exact h

/-- The selected raw demand's receiving cell is in the physical allocation, including
when its position resulted from splitting a field at a processor boundary. -/
theorem BankPlacement.populated_cell_lt {I : Type*} [Fintype I] {C : ℕ} {cell : I → Fin C}
    {id : I ↪ ℕ} {width : I → ℕ} (place : Packing.Directory.BankPlacement D pp lp I cell id width)
    (bound : D.DestinationBounds) (i : Fin (D.directory pp lp).length) :
    (D.directory pp lp)[i.val].cell < C := by
  let b : D.PopulatedBit pp lp := ⟨i,⟨0,populated_positive i⟩⟩
  let x := D.rawBit pp lp b
  let k := D.destinationKey pp lp bound x
  have col := (D.destinationKey_placement pp lp bound x).1
  change (D.row pp lp x.1).cell = (D.keyPlacement pp lp k.1).1 at col
  rw [place.entry] at col
  rw [D.populatedRow pp lp i]
  exact col ▸ (cell (place.key k.1)).isLt

/-- The word-level data writer decodes a physical pin frame without changing any of its dimensions. -/
theorem dataWriter_pins {L : Pins.Layout} {pub : Arg → ℕ} {m : ℕ → ℕ} (h : Pins.Frame L pub m) :
    (DataWriter.layout pub m).pins = L := by
  rcases L with ⟨t,T,p,l,k,w,I,H,S⟩
  simp only [DataWriter.layout,h.team,h.teams,h.processors,h.literal,h.link,h.width,h.ibase,h.hbase,h.starbase]

private theorem demand_congr (m v : ℕ → ℕ) (a : ℕ) (h : ∀ j < 7, m (a+j)=v (a+j)) :
    DataWriter.demandAt m a = DataWriter.demandAt v a := by
  unfold DataWriter.demandAt
  congr 1 <;> first | exact h 0 (by decide) | exact h 1 (by decide) | exact h 2 (by decide) |
    exact h 3 (by decide) | exact h 4 (by decide) | exact h 5 (by decide) | exact h 6 (by decide)

/-- At the actual post-group memory, reading the previously published seven-word directory
and the two-word cell assignments gives all numeric conditions of the native data writer.
The common arena sentinel and the physical packed-cell bounds cover every generated address. -/
theorem DemandInput.of_publication (ar : CubeArena.Layout) (L : Pins.Layout)
    (slotted entry : Memory w) (base : ℕ) (owner : ℕ → Fin (R+1))
    (pinFrame : Pins.Frame L (readings pub) (readings slotted))
    (pointers : readings slotted ((pub 0).val+8) = base ∧ readings slotted ((pub 0).val+12) = ar.records ∧
      readings slotted ((pub 0).val+72) = ar.hostDirectory)
    (keep : ∀ x < ar.header.header, readings entry x =
      readings (Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)) x)
    (host : ∀ c < ar.cells, readings entry (ar.hostDirectory+c*2) = (owner c).val ∧
      readings entry (ar.hostDirectory+c*2+1) = ar.cellBank+c*ar.cellStride)
    (low : (pub 0).val+112 ≤ base) (endRaw : base+(D.directory pp lp).length*7 ≤ ar.header.header)
    (sameTeams : D.teams = L.teams) (fields : 0 < D.fields)
    (tails : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (rows : (D.directory pp lp).length ≤ ar.maxRows) (room : ar.stop < 2^w)
    (teams : 0 < L.teams) (processors : D.processors = L.processors) (literal : D.literal = L.literal)
    (input : L.processors*L.stride ≤ ar.pairBase) (substitute : L.ibase+L.count ≤ ar.pairBase)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (place : Packing.Directory.BankPlacement D pp lp I cell id width) (bound : D.DestinationBounds)
    (fitBank : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride) :
    DemandInput ar D pp lp owner pub entry ∧ (DataWriter.layout (readings pub) (readings entry)).pins=L := by
  let items := D.directory pp lp
  let d := DataWriter.layout (readings pub) (readings entry)
  let f := (pub 0).val
  let published := Packing.Directory.ISA.publish slotted f base items
  have frame (j : ℕ) (hj : j < 112) (ne : j ≠ 9) : readings entry (f+j) = readings slotted (f+j) := by
    rw [keep _ (by dsimp only [f]; omega)]
    exact congrArg Fin.val (show published (f+j) = slotted (f+j) by
      dsimp only [published]; rw [Packing.Directory.ISA.publish,Function.update_of_ne (by omega : f+j ≠ f+9),
        Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (by dsimp only [f]; omega))])
  have fld (j : ℕ) (hj : j < 112) (ne : j ≠ 9) : frameField (readings pub) (readings entry) j =
      frameField (readings pub) (readings slotted) j := frame j hj ne
  have pins : d.pins = L := by
    apply dataWriter_pins
    constructor <;> first | exact (fld _ (by decide) (by decide)).trans pinFrame.team |
      exact (fld _ (by decide) (by decide)).trans pinFrame.teams | exact (fld _ (by decide) (by decide)).trans pinFrame.processors |
      exact (fld _ (by decide) (by decide)).trans pinFrame.literal | exact (fld _ (by decide) (by decide)).trans pinFrame.link |
      exact (fld _ (by decide) (by decide)).trans pinFrame.ibase | exact (fld _ (by decide) (by decide)).trans pinFrame.hbase |
      exact (fld _ (by decide) (by decide)).trans pinFrame.width | exact (fld _ (by decide) (by decide)).trans pinFrame.starbase
  obtain ⟨head,lab,gw,own,pair,hostDir,rec,stop⟩ := ar.writer_order
  have len : items.length < 2^w := by change base+items.length*7 ≤ _ at endRaw; omega
  have ct : d.count = items.length := by
    change readings entry (f+9) = items.length
    rw [keep _ (by dsimp only [f]; omega)]
    exact (congrArg Fin.val (Packing.Directory.ISA.publish_read slotted f base items (by dsimp only [f]; omega)).1).trans
      (word_val _ _ len)
  have src : d.input = base := (frame 8 (by decide) (by decide)).trans pointers.1
  have dst : d.output = ar.records := (frame 12 (by decide) (by decide)).trans pointers.2.1
  have ownBase : d.owners = ar.hostDirectory := (frame 72 (by decide) (by decide)).trans pointers.2.2
  have fitted (i : Fin items.length) := D.populated_words_fit_of_slabs pp lp bound fields tails
    (W:=w) (by rw [sameTeams,← pinFrame.teams]; exact (slotted _).isLt.le)
    (by rw [processors,← pinFrame.processors]; exact (slotted _).isLt.le)
    (by have := bound.fields; omega)
    (by rw [literal,← pinFrame.literal]; exact (slotted _).isLt)
    (fun k => by rw [place.entry]; have := (cell (place.key k)).isLt; omega)
    (fun k => by
      rw [place.entry,← place.width_eq k]
      have h := (DataSlabs.base_end_le cell id width (place.key k)).trans (fitBank _)
      have pos := Nat.zero_lt_of_lt (cell (place.key k)).isLt
      have scale := Nat.le_mul_of_pos_left ar.cellStride pos
      change ar.cellBank+ar.cells*ar.cellStride < _ at room
      exact h.trans (by omega)) i
  have atRow (i : Fin items.length) : DataWriter.demandAt (readings entry) (d.input+i.val*7) = items[i.val] := by
    rw [src]
    apply (demand_congr (readings entry) (readings published) _ ?_).trans
      (DataWriter.demandAt_published slotted f base items (by dsimp only [f]; omega) i (fitted i))
    intro j hj
    apply keep
    change base+items.length*7 ≤ _ at endRaw
    have := i.isLt; omega
  have ownerRead (i : Fin items.length) := host items[i.val].cell (BankPlacement.populated_cell_lt place bound i)
  have cellFit (i : Fin items.length) : items[i.val].cell < ar.cells := BankPlacement.populated_cell_lt place bound i
  change base+items.length*7 ≤ ar.header.header at endRaw
  have prefit : 0 < L.processors := processors ▸ bound.processors
  have strideFit : L.stride < 2^w :=
    ((Nat.le_mul_of_pos_left _ prefit).trans (input.trans stop)).trans_lt room
  refine ⟨⟨?_,dst,ct.symm,atRow,fun i => ?_⟩,pins⟩
  · constructor
    · omega
    · change 0 < d.pins.teams; rwa [pins]
    · change d.pins.stride < _; rwa [pins]
    · change d.output+d.count*7 < _; rw [dst,ct]; change items.length ≤ _ at rows; omega
    · constructor
      · left; rw [src,ct,dst]; omega
      · intro i hi
        let j : Fin items.length := ⟨i,ct ▸ hi⟩
        change d.owners+(DataWriter.demandAt _ _).cell*2+2 ≤ d.output ∨ _
        rw [atRow j,ownBase,dst]; left; have := cellFit j; omega
    · change ∀ i < d.count, DataWriter.RowFits w d (readings entry) i
      intro i hi
      let j : Fin items.length := ⟨i,ct ▸ hi⟩
      have hr := atRow j
      have positive := populated_positive (D:=D) (pp:=pp) (lp:=lp) j
      have limit := place.deliveredAt_lt bound ar.cellBank ar.cellStride fitBank ⟨j,⟨0,positive⟩⟩
      change ar.cellBank+items[j.val].cell*ar.cellStride+items[j.val].slot+0 < ar.stop at limit
      constructor
      · rw [src]; have := j.isLt; change i < items.length at this; omega
      · rw [hr,ownBase]; have := cellFit j; omega
      · change readings entry (d.owners+(DataWriter.demandAt _ _).cell*2+1)+(DataWriter.demandAt _ _).slot < _
        rw [hr,ownBase,(ownerRead j).2]; omega
      · rw [hr,pins]
        exact (D.source_below pp lp (List.getElem_mem j.isLt) bound.processors positive L processors literal
          ar.pairBase input substitute).trans_le (stop.trans room.le)
  · change readings entry (d.owners+_*2) = _ ∧ readings entry (d.owners+_*2+1) = _
    rw [ownBase]; exact ownerRead i

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteWriterReadback.lean
section

/-! # True physical inputs and scheduler fields at the native writer return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA.Transmission PackedHistoryCircuit

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The secondary header and all earlier allocations are before the first emitted transmission record. -/
theorem secondary_le_records (ar : CubeArena.Layout) : ar.header.header ≤ ar.records := by
  obtain ⟨start,_,_,_,_,_,power,gap,groups,totals,owners,pairs,host⟩ := ar.group_order
  exact start.trans (power.trans ((Nat.le_add_right ..).trans (gap.trans (groups.trans (totals.trans
    (owners.trans (pairs.trans host)))))))

/-- The public writer return preserves the processor tape, substituted input, and seven transfer
parameters. Its final count comes from the shared appender, while the five scheduler pointers
come from the pinned ordinary boot frame. -/
theorem WriterHistory.routeSources (H : WriterHistory n bits pub mac r m es t mt) (ar : CubeArena.Layout)
    (frame axis num : ℕ) (ok : DataReady pub H.dataInput) (base : (pub 0).val = frame)
    (output : (DataWriter.layout (readings pub) (readings H.dataInput)).output = ar.records)
    (emit : (ar.sharedRows frame axis num).Emitted (readings H.sharedInput) (readings mt))
    (low : frame+112 ≤ ar.header.header) (prior : ∀ x < ar.header.header, H.dataInput x = m x)
    (pins : Pins.Layout) (f : BroadcastFrame) (F : Pins.ProcessorFields pins) (guess : ℕ → Bool)
    (teams : f.teams = ar.teams) (inputRoom : F.header.length ≤ frame)
    (pinRoom : frame+13 < pins.ibase ∧ pins.ibase+pins.count ≤ ar.header.header)
    (sources : ProfileRouteInputs F f pub guess m)
    (pointers : TablePointers (ar.table frame (num+ar.header.d.choose 2)) (readings m)) :
    (ar.table frame (num+ar.header.d.choose 2)).frameFields (readings mt) ∧ ProfileRouteInputs F f pub guess mt := by
  let g := ar.sharedRows frame axis num
  let tab := ar.table frame (num+ar.header.d.choose 2)
  have image := H.dataImage ok
  rw [image] at emit
  have keep (x : ℕ) (hx : x < ar.header.header) (field : x ≠ frame+13) : mt x = m x := by
    have h₁ := CubeArena.emitted_before_records _ pub H.dataInput emit base.symm output.symm x
      (output.symm ▸ hx.trans_le (secondary_le_records ar)) (base.symm ▸ field)
    exact (Fin.ext h₁).trans (prior x hx)
  have fixed (k : ℕ) (hk : k < 112) (hne : k ≠ 13) : mt (frame+k) = m (frame+k) :=
    keep _ ((Nat.add_lt_add_left hk _).trans_le low) (by omega)
  have final := sources.congr (fun x hx => keep x (by omega) (by omega))
    (fun j hj => keep _ (by omega) (by omega)) (fun j hj => by rw [base]; apply fixed <;> simp at hj <;> omega)
  have ptr := pointers.transfer (fun j hj => by
    change readings mt (frame+j) = readings m (frame+j)
    apply congrArg Fin.val
    apply fixed <;> simp at hj <;> omega)
  have teamAt : readings mt (frame+1) = ar.teams := base ▸ final.broadcast.2.1.trans teams
  have countAt : readings mt (frame+13) = num+ar.header.d.choose 2 := emit.count
  exact ⟨⟨teamAt,ptr.records,countAt,ptr.widths,ptr.offsets,ptr.used,ptr.ordinals⟩,final⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDemandFreeOwner.lean
section

/-! # A real free lane reads its own emitting directory's receiver -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Packing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission BorderVNP.Cube VPVNP.BurstRAM

variable {D R r K link V g m n C w entries desc : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    (hg : 0<g) (room : r*(2*K+R*link)≤V*g) (pp lp : ℕ → ℕ × ℕ)
local notation3 (prettyPrint := false) "dir" => freeDirectory R r K link V g entries desc

private theorem free_source_row (z : FreePort R r K) :
    let a := freeLane hg room z
    ∃ i : Fin ((dir).directory pp lp).length, ((dir).directory pp lp)[i.val].cell=
      (lp (a.1.1.val*V+a.1.2.val)).1 := by
  have row (u : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin K) :
      let a := freeLane hg room (fromField u p f j)
      ∃ i : Fin ((dir).directory pp lp).length, ((dir).directory pp lp)[i.val].cell=
        (lp (a.1.1.val*V+a.1.2.val)).1 := by
    obtain ⟨r,mem,_,_,_,_,_,_,same,_⟩ := freeLane_delivered hg room entries desc pp lp u p f j
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
    exact ⟨i,by simpa only [List.get_eq_getElem] using (congrArg Directory.Row.cell hi).trans same⟩
  rcases z with ⟨u,p,j|j⟩
  · exact row u p 0 j
  · exact row u p 1 j

/-- The physical descriptor writer's actual owner word agrees with its routing destination
at every live literal or private input lane, including cells that have just one such lane. -/
theorem free_owner_on_writer {ar : CubeArena.Layout} {pub : Arg → Word w} {mem : Memory w} {owner : ℕ → Fin (R+1)}
    (demand : DemandInput ar dir pp lp owner pub mem) (placement : LivePlacement N cell edgeID portID lp)
    (z : FreePort R r K) :
    let c := cell (N.attach (freeLane hg room z).1)
    readings mem ((DataWriter.layout (readings pub) (readings mem)).owners+2*c.val)=(owner c.val).val := by
  intro c
  obtain ⟨i,h⟩ := free_source_row hg room pp lp z (entries:=entries) (desc:=desc)
  have atCell : ((dir).directory pp lp)[i.val].cell=c.val :=
    h.trans (congrArg Prod.fst (placement (freeLane hg room z).1))
  simpa only [atCell,Nat.mul_comm 2] using (demand.cells i).1

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end
